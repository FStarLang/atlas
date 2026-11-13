module TLS.DPatternCalls

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module P = TLS.Provenance
module T = TLS.DerivationTrace
module Roots = TLS.OnceRoots
module DP = TLS.DPattern
module State = TLS.DPatternState
module ME = TLS.MappingEvaluation
module GE = TLS.GuardedEvaluation
module DS = TLS.MappingDerivedStore
module MR = TLS.MappingRegistration
module MDH = TLS.MappingDH
module MS = TLS.MappingSimulation
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let root_commit (p:C.primitives) (limit:nat) (s:B.state) (h:Log.named_handle PSK) (honest:bool) (value:secret)
  : Lemma
      (requires State.invariant p limit s /\ H.level h == 0)
      (ensures K.commit Log.A Log.Once h honest value (s.stores PSK) ==
        K.commit Log.D Log.Once h honest value (s.stores PSK))
  = Roots.root_patterns (s.stores PSK).log h honest value

let root_set (p:C.primitives) (limit:nat) (s:B.state) (h:Log.named_handle PSK) (honest:bool) (key:K.tagged)
  : Lemma
      (requires State.invariant p limit s /\ H.level h == 0)
      (ensures B.step p State.left_policy (B.Set PSK (Some 0) h honest key) s ==
        B.step p State.right_policy (B.Set PSK (Some 0) h honest key) s)
  = B.set_step p State.left_policy PSK (Some 0) h honest key s;
    B.set_step p State.right_policy PSK (Some 0) h honest key s;
    if not (K.acceptable h key) then ()
    else match Log.query h (s.stores PSK).log with
    | Some _ -> ()
    | None ->
      if honest then (
        K.set_fresh true Log.A Log.Once (Some 0) h honest key (s.stores PSK);
        K.set_fresh true Log.D Log.Once (Some 0) h honest key (s.stores PSK);
        FStar.Classical.forall_intro (fun fresh -> root_commit p limit s h honest fresh);
        D.bind_ext (uniform (L.length key.value))
          (fun fresh -> K.commit Log.A Log.Once h honest fresh (s.stores PSK))
          (fun fresh -> K.commit Log.D Log.Once h honest fresh (s.stores PSK))
      ) else root_commit p limit s h honest key.value

let derived_not_dh (h:H.handle)
  : Lemma (requires P.derived h) (ensures H.name_of h <> DH)
  = if H.name_of h = DH then DP.root_name h (H.NoDH SHA256)

let derived_set (p:C.primitives) (limit:nat) (s:B.state) (h:H.handle) (key:K.stored)
  : Lemma
      (requires State.invariant p limit s /\ P.derived h /\ T.traced p s h /\
        P.value p s h key.honest key.value)
      (ensures DS.set p State.left_policy h key s == DS.set p State.right_policy h key s)
  = derived_not_dh h;
    State.local_invariant p limit s;
    DS.derived_shape h;
    if not (K.acceptable h {K.algorithm=H.algorithm h; K.value=key.value}) then ()
    else match Log.query h (s.stores (H.name_of h)).log with
    | Some _ -> ()
    | None -> DP.derived_patterns p s h key.honest key.value

let blocked (p:C.primitives) (s:B.state) (h:H.handle)
  : Lemma (GE.blocked p State.left_policy s h == GE.blocked p State.right_policy s h)
  = match h,H.algorithm h with
    | H.Extract _ left right,Some _ ->
      (match (s.stores (H.name_of left)).keys left,(s.stores (H.name_of right)).keys right with
       | Some _,Some _ -> () | _ -> ())
    | H.Expand _ _ parent _,Some _ ->
      (match (s.stores (H.name_of parent)).keys parent with | None | Some _ -> ())
    | _ -> ()

let derived (p:C.primitives) (limit:nat) (s:B.state) (h:H.handle)
  : Lemma
      (requires State.invariant p limit s /\ P.derived h)
      (ensures GE.result p State.left_policy s h == GE.result p State.right_policy s h)
  = blocked p s h;
    if not (GE.blocked p State.left_policy s h) then (
      match P.expected p s h with
      | None -> ()
      | Some key ->
        State.after p limit s h key;
        derived_set p limit (ME.after p s h) h key
    )

let core (p:C.primitives) (dh:Core.dh) (limit:nat) (q:Core.request) (s:B.state)
  (test:E.result (Core.response q & B.state) -> Tot FStar.Real.real)
  : Lemma
      (requires State.invariant p limit s)
      (ensures D.expect (MS.core_step p State.left_policy dh limit q s) test ==
        D.expect (MS.core_step p State.right_policy dh limit q s) test)
  = match q with
    | Core.Register id a honest value ->
      MR.core_register p State.left_policy dh limit id a honest value s;
      MR.core_register p State.right_policy dh limit id a honest value s;
      root_set p limit s (H.ApplicationPSK id a) honest {K.algorithm=Some a; K.value=value}
    | Core.Generate group ->
      MS.generate_expect p State.left_policy dh limit group s test;
      MS.generate_expect p State.right_policy dh limit group s test
    | Core.Combine x y ->
      MDH.core_result p State.left_policy dh limit x y s;
      MDH.core_result p State.right_policy dh limit x y s;
      if dh.group x = dh.group y then (match s.exponents x with | None | Some _ -> ())
    | Core.Extract n left right ->
      let h = H.Extract n left right in
      if not (H.valid h) || H.level h > limit then ()
      else (match H.algorithm h with
       | None -> ()
       | Some a ->
         GE.extract_body p State.left_policy n a left right h s;
         GE.extract_body p State.right_policy n a left right h s;
         derived p limit s h)
    | Core.Expand n parent resuming args ->
      (match Core.label n resuming with
       | None -> ()
       | Some label ->
         let h = H.Expand n label parent args in
         if not (H.valid h) || H.level h > limit then ()
         else match H.algorithm h with
         | None -> ()
         | Some a ->
           GE.expand_body p State.left_policy n a parent label args h s;
           GE.expand_body p State.right_policy n a parent label args h s;
           derived p limit s h)
    | Core.GetOutput h ->
      E.run_invoke (B.Get (H.name_of h) h) (B.step p State.left_policy) s;
      E.run_invoke (B.Get (H.name_of h) h) (B.step p State.right_policy) s
