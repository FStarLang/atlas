module TLS.MappingInvariant

module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module CP = TLS.CoreProvenance
module Shape = TLS.CoreShape
module Map = TLS.Mapping
module J = TLS.MappingCorrespondence
module S = TLS.StateInvariant
module P = TLS.Provenance
module Once = TLS.OnceMapping
module MS = TLS.MappingSimulation
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let canonical (p:C.primitives) (index:nat) (s:B.state) : prop =
  S.invariant index s /\ P.invariant p s /\ Once.state_invariant s

let invariant (p:C.primitives) (index:nat) (original:B.state) (mapped:Map.table & B.state) : prop =
  J.relation (fst mapped) original (snd mapped) /\ S.invariant index original /\ canonical p index (snd mapped)

let states (#a:Type0) (left right:B.state -> prop)
  (pair:E.result (a & B.state) & E.result (a & (Map.table & B.state))) : prop =
  Hoare.outcome (fun _ s -> left s) (fst pair) /\
  Hoare.outcome (fun _ s -> right (snd s)) (snd pair)

let core_shape (p:C.primitives) (policy:B.policy) (dh:Core.dh) (limit index:nat) (q:Core.request) (s:B.state)
  : Lemma
      (requires S.invariant index s)
      (ensures D.supported (MS.core_step p policy dh limit q s)
        (Hoare.outcome (fun _ next -> S.invariant (index+1) next)))
  = Shape.step p policy index dh false limit q s;
    let per_result (x:E.result (Core.response q & B.state){Hoare.outcome (Shape.post (index+1) q) x}) : Lemma
      (Hoare.outcome (fun _ next -> S.invariant (index+1) next) x)
      = match x with
        | E.Win -> ()
        | E.Normal (value,next) -> Shape.post_invariant (index+1) q value next in
    FStar.Classical.forall_intro per_result;
    D.supported_mono (MS.core_step p policy dh limit q s) (Hoare.outcome (Shape.post (index+1) q))
      (Hoare.outcome (fun _ next -> S.invariant (index+1) next))

let core_canonical (p:C.primitives) (dh:Core.dh) (limit index:nat) (q:Core.request) (s:B.state)
  : Lemma
      (requires canonical p index s /\ index <= limit)
      (ensures D.supported (MS.core_step p Map.canonical_policy dh limit q s)
        (Hoare.outcome (fun _ next -> canonical p (index+1) next)))
  = core_shape p Map.canonical_policy dh limit index q s;
    S.monotone index limit s;
    CP.step p Map.canonical_policy dh limit q s;
    Once.run p Map.canonical_policy (Core.implementation dh false limit q) s;
    let d = MS.core_step p Map.canonical_policy dh limit q s in
    D.supported_mono d (Hoare.outcome (fun _ next -> CP.invariant p limit next))
      (Hoare.outcome (fun _ next -> P.invariant p next));
    D.supported_conj d (Hoare.outcome (fun _ next -> S.invariant (index+1) next))
      (Hoare.outcome (fun _ next -> P.invariant p next));
    D.supported_conj d
      (fun x -> Hoare.outcome (fun _ next -> S.invariant (index+1) next) x /\
        Hoare.outcome (fun _ next -> P.invariant p next) x)
      (Hoare.outcome (fun _ next -> Once.state_invariant next));
    D.supported_mono d
      (fun x -> (Hoare.outcome (fun _ next -> S.invariant (index+1) next) x /\
        Hoare.outcome (fun _ next -> P.invariant p next) x) /\
        Hoare.outcome (fun _ next -> Once.state_invariant next) x)
      (Hoare.outcome (fun _ next -> canonical p (index+1) next))

let remember (m:Map.table) (h:H.handle) (d:D.dist (E.result (H.handle & B.state))) (inv:B.state -> prop)
  : Lemma
      (requires D.supported d (Hoare.outcome (fun _ s -> inv s)))
      (ensures D.supported (D.bind d (MS.remember_result m h))
        (Hoare.outcome (fun _ s -> inv (snd s))))
  = let per_result (x:E.result (H.handle & B.state){Hoare.outcome (fun _ s -> inv s) x}) : Lemma
      (D.supported (MS.remember_result m h x) (Hoare.outcome (fun _ s -> inv (snd s))))
      = match x with
        | E.Win -> ()
        | E.Normal (target,_) -> if H.name_of h = H.name_of target then () else () in
    FStar.Classical.forall_intro per_result;
    D.supported_mono d (Hoare.outcome (fun _ s -> inv s))
      (fun x -> D.supported (MS.remember_result m h x) (Hoare.outcome (fun _ s -> inv (snd s))));
    D.supported_bind d (MS.remember_result m h) (Hoare.outcome (fun _ s -> inv (snd s)))

let same_stores (p:C.primitives) (index:nat) (before after:B.state)
  : Lemma
      (requires canonical p index before /\ after.stores == before.stores)
      (ensures canonical p index after)
  = S.same_stores index before after;
    P.same_stores p before after

let initial (p:C.primitives) : Lemma (invariant p 0 B.initial (Map.initial,B.initial)) =
  J.initial ();
  S.initial 0;
  P.initial p;
  Once.initial ()
