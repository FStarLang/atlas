module TLS.OncePartition

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module I = TLS.StoreInvariant
module Once = TLS.OnceMapping
module Roots = TLS.OnceRoots
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold let partition (#n:name) (s:Log.log n) : prop =
  forall (left right:Log.entry n).
    L.mem left s.entries /\ L.mem right s.entries /\ left.target == right.target /\
    (H.level left.source == 0) == (H.level right.source == 0) ==> left.source == right.source

let put (#n:name) (s:Log.log n) (entry:Log.entry n)
  : Lemma
      (requires partition s /\
        (forall (old:Log.entry n). L.mem old s.entries /\ old.target == entry.target /\
          (H.level old.source == 0) == (H.level entry.source == 0) ==> old.source == entry.source))
      (ensures partition (Log.put entry s))
  = let per_pair (left right:Log.entry n) : Lemma
      (L.mem left (Log.put entry s).entries /\ L.mem right (Log.put entry s).entries /\
        left.target == right.target /\ (H.level left.source == 0) == (H.level right.source == 0) ==>
        left.source == right.source)
      = Log.put_membership entry left s;
        Log.put_membership entry right s in
    FStar.Classical.forall_intro (fun left -> FStar.Classical.forall_intro (per_pair left))

let unused_target (#n:name) (s:K.state n) (target:Log.entry n) (old:Log.entry n)
  : Lemma
      (requires I.consistent s /\ Once.aliases s.log /\ L.mem target s.log.entries /\
        L.mem old s.log.entries /\ old.target == target.target /\ not (L.mem target.value s.log.mapped))
      (ensures old.source == old.target)
  = assert (I.entry_consistent s old);
    assert (I.entry_consistent s target)

let unq (#n:name) (pattern:Log.pattern) (s:K.state n) (h:Log.named_handle n) (honest:bool) (value:secret)
  : Lemma
      (requires I.consistent s /\ Once.aliases s.log /\ partition s.log /\ Log.query h s.log == None)
      (ensures (match Log.unq pattern Log.Once h honest value s.log with
       | Log.Logged _ next -> partition next | Log.Rejected | Log.Won -> True))
  = Roots.eligible (H.level h) honest value (L.mem value s.log.mapped) s.log.entries;
    Log.mapping_witness Log.Once (H.level h) honest value (L.mem value s.log.mapped) s.log.entries;
    match Log.find_mapping Log.Once (H.level h) honest value (L.mem value s.log.mapped) s.log.entries with
    | Some target ->
      let per_old (old:Log.entry n) : Lemma
        (L.mem old s.log.entries /\ old.target == target.target /\
          (H.level old.source == 0) == (H.level h == 0) ==> old.source == h)
        = if L.mem old s.log.entries && old.target = target.target then unused_target s target old in
      FStar.Classical.forall_intro per_old;
      put s.log {Log.source=h; Log.target=target.target; Log.honest=honest; Log.value=value}
    | None ->
      let per_old (old:Log.entry n) : Lemma
        (L.mem old s.log.entries ==> old.target <> h)
        = if L.mem old s.log.entries then I.fresh_not_target s h old in
      FStar.Classical.forall_intro per_old;
      put s.log {Log.source=h; Log.target=h; Log.honest=honest; Log.value=value};
      (match Log.collision_action pattern (H.level h) honest value s.log.entries with
       | Log.Allow | Log.Abort | Log.Win -> ())

let commit (#n:name) (pattern:Log.pattern) (s:K.state n) (h:Log.named_handle n) (honest:bool) (value:secret)
  : Lemma
      (requires I.consistent s /\ Once.aliases s.log /\ partition s.log /\ Log.query h s.log == None)
      (ensures D.supported (K.commit pattern Log.Once h honest value s)
        (Hoare.outcome #H.handle (fun _ (next:K.state n) -> partition next.log)))
  = unq pattern s h honest value;
    match Log.unq pattern Log.Once h honest value s.log with
    | Log.Rejected | Log.Won | Log.Logged _ _ -> ()

let set (#n:name) (ideal:bool) (pattern:Log.pattern) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (requires I.consistent s /\ Once.aliases s.log /\ partition s.log)
      (ensures D.supported (K.set ideal pattern Log.Once level h honest key s)
        (Hoare.outcome #H.handle (fun _ (next:K.state n) -> partition next.log)))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l) then ()
    else match Log.query h s.log with
    | Some _ -> ()
    | None ->
      if ideal && honest then (
        K.set_fresh ideal pattern Log.Once level h honest key s;
        FStar.Classical.forall_intro (fun fresh -> commit pattern s h honest fresh);
        D.supported_all (uniform (L.length key.value)) (fun fresh ->
          D.supported (K.commit pattern Log.Once h honest fresh s)
            (Hoare.outcome #H.handle (fun _ (next:K.state n) -> partition next.log)));
        D.supported_bind (uniform (L.length key.value)) (fun fresh -> K.commit pattern Log.Once h honest fresh s)
          (Hoare.outcome #H.handle (fun _ (next:K.state n) -> partition next.log))
      ) else commit pattern s h honest key.value
