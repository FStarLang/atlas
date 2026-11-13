module TLS.MappingNormal

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module Core = TLS.Core
module Map = TLS.Mapping
module O = SSProve.Oracle
module E = SSProve.Stopped

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let register (limit:nat) (m:Map.table) (id:nat) (a:hash_algorithm) (honest:bool) (key:TLS.Secrets.secret)
  : Lemma
      (Map.implementation limit (Core.Register id a honest key) m ==
       O.Call #Core.request #Core.response #(E.result (H.handle & Map.table)) (Core.Register id a honest key)
         (fun target -> Map.remember m (H.ApplicationPSK id a) target))
  = assert (Map.implementation limit (Core.Register id a honest key) m ==
       O.Call #Core.request #Core.response #(E.result (H.handle & Map.table)) (Core.Register id a honest key)
         (fun target -> Map.remember m (H.ApplicationPSK id a) target)) by (FStar.Tactics.trefl ())

let generate (limit:nat) (m:Map.table) (group:nat)
  : Lemma
      (Map.implementation limit (Core.Generate group) m ==
       O.Call #Core.request #Core.response #(E.result (nat & Map.table)) (Core.Generate group)
         (fun value -> O.Ret (E.Normal (value,m))))
  = assert (Map.implementation limit (Core.Generate group) m ==
       O.Call #Core.request #Core.response #(E.result (nat & Map.table)) (Core.Generate group)
         (fun value -> O.Ret (E.Normal (value,m)))) by (FStar.Tactics.trefl ())

let combine (limit:nat) (m:Map.table) (x y:nat)
  : Lemma
      (Map.implementation limit (Core.Combine x y) m ==
       O.Call #Core.request #Core.response #(E.result (H.handle & Map.table)) (Core.Combine x y)
         (fun target -> match m (H.dh_handle x y) with
          | None -> Map.remember m (H.dh_handle x y) target
          | Some _ -> O.Ret (E.Normal (H.dh_handle x y,m))))
  = assert (Map.implementation limit (Core.Combine x y) m ==
       O.Call #Core.request #Core.response #(E.result (H.handle & Map.table)) (Core.Combine x y)
         (fun target -> match m (H.dh_handle x y) with
          | None -> Map.remember m (H.dh_handle x y) target
          | Some _ -> O.Ret (E.Normal (H.dh_handle x y,m)))) by (FStar.Tactics.trefl ())

let extract (limit:nat) (m:Map.table) (n:name) (left right:H.handle)
  (left':Log.named_handle (H.name_of left)) (right':Log.named_handle (H.name_of right))
  : Lemma
      (requires H.valid (H.Extract n left right) /\ H.level (H.Extract n left right) <= limit /\
        m left == Some left' /\ m right == Some right')
      (ensures Map.implementation limit (Core.Extract n left right) m ==
        O.Call #Core.request #Core.response #(E.result (H.handle & Map.table)) (Core.Extract n left' right')
          (fun target -> Map.remember m (H.Extract n left right) target))
  = assert (Map.implementation limit (Core.Extract n left right) m ==
        O.Call #Core.request #Core.response #(E.result (H.handle & Map.table)) (Core.Extract n left' right')
          (fun target -> Map.remember m (H.Extract n left right) target)) by (
      FStar.Tactics.norm [delta_only [`%Map.implementation]; iota; zeta];
      FStar.Tactics.smt ())

let extract_missing (limit:nat) (m:Map.table) (n:name) (left right:H.handle)
  : Lemma
      (requires m left == None \/ m right == None)
      (ensures Map.implementation limit (Core.Extract n left right) m == O.Fail)
  = match m left,m right with
    | Some _,Some _ -> ()
    | _ -> ()

let expand_program (limit:nat) (m:Map.table) (n:name) (parent:H.handle) (resuming:bool) (args:bytes)
  (label:option bytes) (mapped:option (Log.named_handle (H.name_of parent)))
  : O.code Core.request Core.response (E.result (H.handle & Map.table)) =
  match label with
  | None -> O.Fail
  | Some label ->
    let h = H.Expand n label parent args in
    if not (H.valid h) || H.level h > limit then O.Fail
    else match mapped with
    | None -> O.Fail
    | Some parent' ->
      O.Call (Core.Expand n parent' resuming args) (fun target -> Map.remember m h target)

let expand (limit:nat) (m:Map.table) (n:name) (parent:H.handle) (resuming:bool) (args label:bytes)
  (parent':Log.named_handle (H.name_of parent))
  : Lemma
      (requires Core.label n resuming == Some label /\ H.valid (H.Expand n label parent args) /\
        H.level (H.Expand n label parent args) <= limit /\ m parent == Some parent')
      (ensures Map.implementation limit (Core.Expand n parent resuming args) m ==
        O.Call #Core.request #Core.response #(E.result (H.handle & Map.table)) (Core.Expand n parent' resuming args)
          (fun target -> Map.remember m (H.Expand n label parent args) target))
  = assert (Map.implementation limit (Core.Expand n parent resuming args) m ==
      expand_program limit m n parent resuming args (Core.label n resuming) (m parent)) by (FStar.Tactics.trefl ());
    assert (expand_program limit m n parent resuming args (Core.label n resuming) (m parent) ==
      expand_program limit m n parent resuming args (Some label) (Some parent'));
    assert (expand_program limit m n parent resuming args (Some label) (Some parent') ==
      O.Call #Core.request #Core.response #(E.result (H.handle & Map.table)) (Core.Expand n parent' resuming args)
        (fun target -> Map.remember m (H.Expand n label parent args) target)) by (
      FStar.Tactics.norm [delta_only [`%expand_program]; iota; zeta];
      FStar.Tactics.smt ())

let get (limit:nat) (m:Map.table) (h:H.output_handle) (canonical:H.output_handle{H.name_of canonical == H.name_of h})
  : Lemma
      (requires m h == Some canonical)
      (ensures Map.implementation limit (Core.GetOutput h) m ==
        O.Call #Core.request #Core.response #(E.result ((K.tagged & bool) & Map.table)) (Core.GetOutput canonical)
          (fun value -> O.Ret (E.Normal (value,m))))
  = assert (Map.implementation limit (Core.GetOutput h) m ==
        O.Call #Core.request #Core.response #(E.result ((K.tagged & bool) & Map.table)) (Core.GetOutput canonical)
          (fun value -> O.Ret (E.Normal (value,m)))) by (
      FStar.Tactics.norm [delta_only [`%Map.implementation]; iota; zeta];
      FStar.Tactics.smt ())
