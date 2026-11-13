module TLS.MappingCalls

module H = TLS.Handles
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Map = TLS.Mapping
module S = TLS.StateInvariant
module MS = TLS.MappingSimulation
module MI = TLS.MappingInvariant
module MR = TLS.MappingRegistration
module DH = TLS.MappingDH
module ME = TLS.MappingExtract
module MX = TLS.MappingExpand
module Support = TLS.MappingSupport
module D = SSProve.Distribution
module E = SSProve.Stopped
module G = SSProve.Game
module Simulation = SSProve.StoppedSimulation

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let joint (p:C.primitives) (dh:Core.dh) (original_limit:nat)
  (q:Core.request) (m:Map.table) (original canonical:B.state)
  : D.dist (E.result (Core.response q & B.state) & E.result (Core.response q & (Map.table & B.state))) =
  match q as q' returns
    D.dist (E.result (Core.response q' & B.state) & E.result (Core.response q' & (Map.table & B.state))) with
  | Core.Register id a honest value -> MR.joint id a honest value m original canonical
  | Core.Generate group -> MS.generate_joint dh group m original canonical
  | Core.Combine x y -> DH.joint dh x y m original canonical
  | Core.Extract n left right -> ME.joint p original_limit n left right m original canonical
  | Core.Expand n parent resuming args -> MX.joint p original_limit n parent resuming args m original canonical
  | Core.GetOutput h -> MS.get_joint m original canonical h

let base (p:C.primitives) (dh:Core.dh) (original_limit canonical_limit index:nat)
  (q:Core.request) (m:Map.table) (original canonical:B.state)
  : Lemma
      (requires MI.invariant p index original (m,canonical) /\ index+1 <= canonical_limit)
      (ensures G.joint_valid
        (MS.core_step p Core.real_policy dh original_limit q original)
        (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit q (m,canonical))
        (joint p dh original_limit q m original canonical) (Simulation.related MS.related))
  = (match q as q' returns
      (s:B.state{MI.invariant p index original (m,s)} ->
        Lemma (G.joint_valid
          (MS.core_step p Core.real_policy dh original_limit q' original)
          (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit q' (m,s))
          (joint p dh original_limit q' m original s) (Simulation.related MS.related))) with
    | Core.Register id a honest value -> fun s ->
      MR.call p dh original_limit canonical_limit index id a honest value m original s
    | Core.Generate group -> fun s ->
      MS.generate p Core.real_policy Map.canonical_policy dh original_limit canonical_limit group m original s
    | Core.Combine x y -> fun s ->
      DH.call p dh original_limit canonical_limit index x y m original s
    | Core.Extract n left right -> fun s ->
      ME.call p dh original_limit canonical_limit index n left right m original s
    | Core.Expand n parent resuming args -> fun s ->
      MX.call p dh original_limit canonical_limit index n parent resuming args m original s
    | Core.GetOutput h -> fun s ->
      MS.get p Core.real_policy Map.canonical_policy dh original_limit canonical_limit m original s h) canonical

let supported (p:C.primitives) (dh:Core.dh) (original_limit canonical_limit index:nat)
  (q:Core.request) (m:Map.table) (original canonical:B.state)
  : Lemma
      (requires MI.invariant p index original (m,canonical) /\ index+1 <= canonical_limit)
      (ensures D.supported (joint p dh original_limit q m original canonical)
        (MI.states (S.invariant (index+1)) (MI.canonical p (index+1))))
  = (match q as q' returns
      (s:B.state{MI.invariant p index original (m,s)} ->
        Lemma (D.supported (joint p dh original_limit q' m original s)
          (MI.states (S.invariant (index+1)) (MI.canonical p (index+1))))) with
    | Core.Register id a honest value -> fun s ->
      MI.core_shape p Core.real_policy dh original_limit index (Core.Register id a honest value) original;
      MI.core_canonical p dh canonical_limit index (Core.Register id a honest value) s;
      Support.register p dh original_limit canonical_limit index id a honest value m original s
        (S.invariant (index+1)) (MI.canonical p (index+1))
    | Core.Generate group -> fun s -> Support.generate p dh index group m original s
    | Core.Combine x y -> fun s ->
      MI.core_shape p Core.real_policy dh original_limit index (Core.Combine x y) original;
      MI.core_canonical p dh canonical_limit index (Core.Combine x y) s;
      Support.combine p dh original_limit canonical_limit index x y m original s
        (S.invariant (index+1)) (MI.canonical p (index+1))
    | Core.Extract n left right -> fun s ->
      Support.extract p dh original_limit canonical_limit index n left right m original s
    | Core.Expand n parent resuming args -> fun s ->
      Support.expand p dh original_limit canonical_limit index n parent resuming args m original s
    | Core.GetOutput h -> fun s -> Support.get p index h m original s) canonical

let step (p:C.primitives) (dh:Core.dh) (original_limit canonical_limit index:nat)
  (q:Core.request) (m:Map.table) (original canonical:B.state)
  : Lemma
      (requires MI.invariant p index original (m,canonical) /\ index+1 <= canonical_limit)
      (ensures G.joint_valid
        (MS.core_step p Core.real_policy dh original_limit q original)
        (MS.mapped_step p Map.canonical_policy dh original_limit canonical_limit q (m,canonical))
        (joint p dh original_limit q m original canonical) (Simulation.related (MI.invariant p (index+1))))
  = base p dh original_limit canonical_limit index q m original canonical;
    supported p dh original_limit canonical_limit index q m original canonical;
    let d = joint p dh original_limit q m original canonical in
    let rel = fun pair -> Simulation.related MS.related (fst pair) (snd pair) in
    let inv = MI.states (S.invariant (index+1)) (MI.canonical p (index+1)) in
    D.supported_conj d rel inv;
    let per_pair (pair:E.result (Core.response q & B.state) & E.result (Core.response q & (Map.table & B.state)){
        rel pair /\ inv pair}) : Lemma
      (Simulation.related (MI.invariant p (index+1)) (fst pair) (snd pair))
      = match fst pair,snd pair with | E.Normal _,E.Normal _ -> () | _ -> () in
    FStar.Classical.forall_intro per_pair;
    D.supported_mono d (fun pair -> rel pair /\ inv pair)
      (fun pair -> Simulation.related (MI.invariant p (index+1)) (fst pair) (snd pair))
