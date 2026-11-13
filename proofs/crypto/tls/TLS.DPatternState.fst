module TLS.DPatternState

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Map = TLS.Mapping
module P = TLS.Provenance
module T = TLS.DerivationTrace
module CP = TLS.CoreProvenance
module CT = TLS.CoreTrace
module S = TLS.StateInvariant
module U = TLS.DishonestUnique
module History = TLS.CryptoHistory
module GD = TLS.GuardedDerivation
module DP = TLS.DPattern
module Once = TLS.OnceMapping
module Roots = TLS.OnceRoots
module ME = TLS.MappingEvaluation
module GE = TLS.GuardedEvaluation
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let left_policy : B.policy = {Map.canonical_policy with reject_collision=GD.all_guard}
let right_policy : B.policy = {left_policy with pattern=(fun n -> if n = DH then Log.Z else Log.D)}

let invariant (p:C.primitives) (limit:nat) (s:B.state) : prop =
  U.invariant limit s /\ P.invariant p s /\ T.invariant p s /\ History.invariant p GD.all_guard s /\
  Once.state_invariant s /\ Roots.state_invariant s

let laws () : Lemma
  (CP.root_ideal right_policy /\ U.safe_policy right_policy /\ right_policy.mapping PSK == Log.Once)
  = ()

#push-options "--fuel 0 --ifuel 0"
let local_invariant (p:C.primitives) (limit:nat) (s:B.state)
  : Lemma
      (requires invariant p limit s)
      (ensures DP.invariant p s)
  = let per_store (n:name) : Lemma
      (TLS.StoreInvariant.backed (s.stores n) /\ Log.dishonest_unique (s.stores n).log)
      = S.store limit s n in
    FStar.Classical.forall_intro per_store;
    assert (GD.unique_parents s) by (
      FStar.Tactics.norm [delta_only [`%GD.unique_parents; `%TLS.StoreInvariant.backed; `%Log.dishonest_unique]];
      FStar.Tactics.smt ());
    assert (P.invariant p s /\ T.invariant p s /\ History.invariant p GD.all_guard s);
    assert (Once.aliases (s.stores PSK).log);
    assert (Roots.invariant (s.stores PSK).log)
#pop-options

let join (#a:Type0) (d:D.dist (E.result (a & B.state))) (first second combined:B.state -> prop)
  : Lemma
      (requires D.supported d (Hoare.outcome #a (fun _ s -> first s)) /\
        D.supported d (Hoare.outcome #a (fun _ s -> second s)) /\
        (forall s. first s /\ second s ==> combined s))
      (ensures D.supported d (Hoare.outcome #a (fun _ s -> combined s)))
  = Hoare.join d (fun _ s -> first s) (fun _ s -> second s) (fun _ s -> combined s)

let core (p:C.primitives) (dh:Core.dh) (limit:nat) (q:Core.request) (s:B.state)
  : Lemma
      (requires invariant p limit s)
      (ensures D.supported (E.run (Core.implementation dh false limit q) (B.step p right_policy) s)
        (Hoare.outcome #(Core.response q) (fun _ next -> invariant p limit next)))
  = laws ();
    let program = Core.implementation dh false limit q in
    let d = E.run program (B.step p right_policy) s in
    CP.step p right_policy dh limit q s;
    D.supported_mono d (Hoare.outcome #(Core.response q) (fun _ next -> CP.invariant p limit next))
      (Hoare.outcome #(Core.response q) (fun _ next -> P.invariant p next));
    CT.step p right_policy dh limit q s;
    D.supported_mono d (Hoare.outcome #(Core.response q) (fun _ next -> CT.invariant p limit next))
      (Hoare.outcome #(Core.response q) (fun _ next -> T.invariant p next));
    History.run p right_policy program s;
    D.supported_mono d
      (Hoare.outcome #(Core.response q) (fun _ next -> History.invariant p right_policy.reject_collision next))
      (Hoare.outcome #(Core.response q) (fun _ next -> History.invariant p GD.all_guard next));
    U.core p right_policy dh false limit q s;
    Once.run p right_policy program s;
    Roots.core p right_policy dh false limit q s;
    let mapping = fun s -> Once.state_invariant s /\ Roots.state_invariant s in
    let history = fun s -> History.invariant p GD.all_guard s /\ mapping s in
    let trace = fun s -> T.invariant p s /\ history s in
    let provenance = fun s -> P.invariant p s /\ trace s in
    join d Once.state_invariant Roots.state_invariant mapping;
    join d (History.invariant p GD.all_guard) mapping history;
    join d (T.invariant p) history trace;
    join d (P.invariant p) trace provenance;
    join d (U.invariant limit) provenance (invariant p limit)

let initial (p:C.primitives) (limit:nat) : Lemma (invariant p limit B.initial) =
  S.initial limit;
  FStar.Classical.forall_intro U.initial_store;
  P.initial p;
  T.initial p;
  Once.initial ();
  assert (Roots.state_invariant B.initial)

let eval (p:C.primitives) (limit:nat) (s:B.state) (input:C.input)
  : Lemma
      (requires invariant p limit s /\ not (C.collision input (C.evaluate p input) s.crypto))
      (ensures invariant p limit (ME.eval_state p input s) /\
        C.seen input (ME.eval_state p input s).crypto /\ History.extends s.crypto (ME.eval_state p input s).crypto)
  = History.record_correct p input s.crypto;
    History.record_separated GD.all_guard input (C.evaluate p input) s.crypto;
    History.record_seen input (C.evaluate p input) s.crypto;
    History.record_extends input (C.evaluate p input) s.crypto;
    P.same_stores p s (ME.eval_state p input s);
    T.same_stores p s (ME.eval_state p input s);
    U.same_stores limit s (ME.eval_state p input s)

let after (p:C.primitives) (limit:nat) (s:B.state) (h:H.handle) (key:K.stored)
  : Lemma
      (requires invariant p limit s /\ P.derived h /\ P.expected p s h == Some key /\
        not (GE.blocked p left_policy s h))
      (ensures invariant p limit (ME.after p s h) /\ T.traced p (ME.after p s h) h /\
        P.value p (ME.after p s h) h key.honest key.value)
  = (match h,H.algorithm h with
    | H.Extract _ left right,Some a ->
      (match (s.stores (H.name_of left)).keys left,(s.stores (H.name_of right)).keys right with
       | Some k1,Some k2 -> eval p limit s (C.ExtractInput a k1.K.value k2.K.value)
       | _ -> ())
    | H.Expand n label parent args,Some a ->
      (match (s.stores (H.name_of parent)).keys parent with
       | Some stored ->
         let next:B.state = if n = PSK then s else ME.eval_state p (C.HashInput a args) s in
         if n <> PSK then eval p limit s (C.HashInput a args);
         let input = C.ExpandInput a stored.K.value label (P.context p n a args) in
         eval p limit next input;
         if n <> PSK then History.seen_extension next.crypto (ME.eval_state p input next).crypto (C.HashInput a args)
       | _ -> ())
    | _ -> ());
    ME.frame p s h;
    P.expected_same_stores p s (ME.after p s h) h
