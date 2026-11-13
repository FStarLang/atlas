module TLS.OutputStoreRenaming

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module Map = TLS.Mapping
module History = TLS.MappingHistory
module Sep = TLS.MappingSeparation
module Rename = TLS.OutputLogRenaming
module D = SSProve.Distribution
module E = SSProve.Stopped
module G = SSProve.Game
module R = SSProve.Relational
module Support = SSProve.Support
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let keys (#n:name) (m:Map.table) (left right:K.state n) : prop =
  forall (h:Log.named_handle n). match m h with
  | None -> left.keys h == None
  | Some target -> left.keys h == right.keys target

let covers (#n:name) (m:Map.table) (right:K.state n) : prop =
  forall (target:Log.named_handle n). Some? (right.keys target) ==>
    exists (h:Log.named_handle n). m h == Some target

let related (#n:name) (m:Map.table) (left right:K.state n) : prop =
  keys m left right /\ covers m right /\ Rename.related m left.log right.log

let congruent (#n:name) (before after:Map.table) (left right:K.state n)
  : Lemma
      (requires related before left right /\ (forall (h:Log.named_handle n). before h == after h))
      (ensures related after left right)
  = Rename.congruent before after left.log.entries right.log.entries

let frame (#n:name) (before after:Map.table) (left right:K.state n)
  : Lemma
      (requires related before left right /\ History.extends before after /\
        (forall (h:Log.named_handle n). before h == None ==>
          (match after h with | None -> True | Some target -> right.keys target == None)))
      (ensures related after left right)
  = let per_key (h:Log.named_handle n) : Lemma
      (match after h with | None -> left.keys h == None | Some target -> left.keys h == right.keys target)
      = match before h,after h with | None,None | None,Some _ | Some _,_ -> () in
    FStar.Classical.forall_intro per_key;
    Rename.frame before after left.log.entries right.log.entries

let extend (#n:name) (m:Map.table) (left right:K.state n) (h:H.handle)
  (target:H.handle{H.name_of target == H.name_of h})
  : Lemma
      (requires related m left right /\ (m h == None \/ m h == Some target) /\
        (H.name_of h == n /\ m h == None ==> right.keys target == None))
      (ensures related (Map.put m h target) left right)
  = History.put_extends m h target;
    let per_key (other:Log.named_handle n) : Lemma
      (m other == None ==>
        (match (Map.put m h target) other with | None -> True | Some next -> right.keys next == None))
      = if other <> h then Map.lookup_frame m h target other in
    FStar.Classical.forall_intro per_key;
    frame m (Map.put m h target) left right

let install (#n:name) (m:Map.table) (left right:K.state n) (h h':Log.named_handle n)
  (honest:bool) (value:secret) (log log':Log.log n)
  : Lemma
      (requires related m left right /\ Sep.injective m n /\ m h == Some h' /\ Rename.related m log log')
      (ensures related m (K.install left h h honest value log) (K.install right h' h' honest value log'))
  = let per_key (other:Log.named_handle n) : Lemma
      (match m other with
       | None -> (K.install left h h honest value log).keys other == None
       | Some target -> (K.install left h h honest value log).keys other ==
           (K.install right h' h' honest value log').keys target)
      = if other = h then ()
        else match m other with
          | None -> ()
          | Some target -> assert (target <> h') in
    FStar.Classical.forall_intro per_key;
    let per_target (target:Log.named_handle n) : Lemma
      (Some? ((K.install right h' h' honest value log').keys target) ==>
        exists (other:Log.named_handle n). m other == Some target)
      = if target = h' then () else () in
    FStar.Classical.forall_intro per_target

unfold let result (#n:name) (m:Map.table) (h h':Log.named_handle n)
  (left right:E.result (H.handle & K.state n)) : prop =
  match left,right with
  | E.Normal (target,next),E.Normal (target',next') -> target == h /\ target' == h' /\ related m next next'
  | _ -> False

let commit_joint (#n:name) (h h':Log.named_handle n) (honest:bool) (value:secret) (left right:K.state n)
  : D.dist (E.result (H.handle & K.state n) & E.result (H.handle & K.state n)) =
  match Log.unq Log.F Log.NoMap h honest value left.log,Log.unq Log.F Log.NoMap h' honest value right.log with
  | Log.Logged target log,Log.Logged target' log' ->
    D.Return (E.Normal (target,K.install left h target honest value log),
      E.Normal (target',K.install right h' target' honest value log'))
  | _ -> D.Abort

let commit (#n:name) (m:Map.table) (h h':Log.named_handle n) (honest:bool) (value:secret) (left right:K.state n)
  : Lemma
      (requires related m left right /\ Sep.injective m n /\ m h == Some h')
      (ensures G.joint_valid (K.commit Log.F Log.NoMap h honest value left)
        (K.commit Log.F Log.NoMap h' honest value right) (commit_joint h h' honest value left right) (result m h h'))
  = Rename.unq m left.log right.log h h' honest value;
    match Log.unq Log.F Log.NoMap h honest value left.log,Log.unq Log.F Log.NoMap h' honest value right.log with
    | Log.Logged target log,Log.Logged target' log' ->
      install m left right h h' honest value log log';
      R.return_rule
        (E.Normal (target,K.install left h target honest value log))
        (E.Normal (target',K.install right h' target' honest value log'))
        (result m h h')
    | _ -> ()

let set_joint (#n:name) (h h':Log.named_handle n) (honest:bool) (key:K.tagged) (left right:K.state n)
  : D.dist (E.result (H.handle & K.state n) & E.result (H.handle & K.state n)) =
  match Log.query h left.log with
  | Some _ -> D.Return (E.Normal (h,left),E.Normal (h',right))
  | None ->
    if honest then D.bind (uniform (L.length key.K.value)) (fun fresh -> commit_joint h h' true fresh left right)
    else commit_joint h h' false key.K.value left right

let set (#n:name) (m:Map.table) (h h':Log.named_handle n) (honest:bool) (key:K.tagged) (left right:K.state n)
  : Lemma
      (requires related m left right /\ Sep.injective m n /\ m h == Some h' /\ K.acceptable h key /\ K.acceptable h' key)
      (ensures G.joint_valid
        (K.set true Log.F Log.NoMap (Some (H.level h)) h honest key left)
        (K.set true Log.F Log.NoMap (Some (H.level h')) h' honest key right)
        (set_joint h h' honest key left right) (result m h h'))
  = Rename.queries m left.log right.log h h';
    match Log.query h left.log with
    | Some _ -> R.return_rule (E.Normal (h,left)) (E.Normal (h',right)) (result m h h')
    | None ->
      if honest then (
        K.set_fresh true Log.F Log.NoMap (Some (H.level h)) h true key left;
        K.set_fresh true Log.F Log.NoMap (Some (H.level h')) h' true key right;
        FStar.Classical.forall_intro (fun fresh -> commit m h h' true fresh left right);
        R.shared_bind (uniform (L.length key.K.value))
          (fun fresh -> K.commit Log.F Log.NoMap h true fresh left)
          (fun fresh -> K.commit Log.F Log.NoMap h' true fresh right)
          (fun fresh -> commit_joint h h' true fresh left right) (result m h h')
      ) else commit m h h' false key.K.value left right

let get (#n:name) (m:Map.table) (h h':Log.named_handle n) (left right:K.state n)
  : Lemma
      (requires related m left right /\ m h == Some h' /\ H.algorithm h == H.algorithm h')
      (ensures K.get h left == K.get h' right)
  = match left.keys h with | None | Some _ -> ()

let commit_support (#n:name) (h h':Log.named_handle n) (honest:bool) (value:secret) (left right:K.state n)
  (post:E.result (H.handle & K.state n) -> prop)
  : Lemma
      (requires D.supported (K.commit Log.F Log.NoMap h' honest value right) post)
      (ensures D.supported (commit_joint h h' honest value left right) (fun pair -> post (snd pair)))
  = match Log.unq Log.F Log.NoMap h honest value left.log,Log.unq Log.F Log.NoMap h' honest value right.log with
    | Log.Logged _ _,Log.Logged _ _ -> ()
    | _ -> ()

let set_support (#n:name) (m:Map.table) (h h':Log.named_handle n) (honest:bool) (key:K.tagged)
  (left right:K.state n) (post:E.result (H.handle & K.state n) -> prop)
  : Lemma
      (requires related m left right /\ Sep.injective m n /\ m h == Some h' /\
        K.acceptable h key /\ K.acceptable h' key /\
        D.supported (K.set true Log.F Log.NoMap (Some (H.level h')) h' honest key right) post)
      (ensures D.supported (set_joint h h' honest key left right) (fun pair -> post (snd pair)))
  = Rename.queries m left.log right.log h h';
    match Log.query h left.log with
    | Some _ -> ()
    | None ->
      if honest then (
        K.set_fresh true Log.F Log.NoMap (Some (H.level h')) h' true key right;
        Support.bind_iff (uniform (L.length key.K.value)) (fun fresh -> K.commit Log.F Log.NoMap h' true fresh right) post;
        let per_value (value:secret{D.supported (K.commit Log.F Log.NoMap h' true value right) post})
          : Lemma (D.supported (commit_joint h h' true value left right) (fun pair -> post (snd pair)))
          = commit_support h h' true value left right post in
        FStar.Classical.forall_intro per_value;
        D.supported_mono (uniform (L.length key.K.value))
          (fun fresh -> D.supported (K.commit Log.F Log.NoMap h' true fresh right) post)
          (fun fresh -> D.supported (commit_joint h h' true fresh left right) (fun pair -> post (snd pair)));
        D.supported_bind (uniform (L.length key.K.value)) (fun fresh -> commit_joint h h' true fresh left right)
          (fun pair -> post (snd pair))
      ) else commit_support h h' false key.K.value left right post
