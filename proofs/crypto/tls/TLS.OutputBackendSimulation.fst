module TLS.OutputBackendSimulation

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Dep = TLS.Dependencies
module Map = TLS.Mapping
module Sep = TLS.MappingSeparation
module EP = TLS.EndpointPolicies
module Ideal = TLS.OutputFunctionality
module Simulator = TLS.OutputSimulator
module State = TLS.OutputSimulatorState
module Private = TLS.OutputPrivateSimulation
module Set = TLS.OutputSetSimulation
module Primitive = TLS.PrimitiveAccess
module Writes = TLS.CoreWrites
module D = SSProve.Distribution
module E = SSProve.Stopped
module G = SSProve.Game
module Access = SSProve.Access
module Context = SSProve.Context
module Simulation = SSProve.StoppedSimulation

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let separated (m:Map.table) : prop =
  forall (n:Dep.output_name). Sep.injective m n

let alignment (m:Map.table) (original canonical:option H.output_handle) : bool =
  match canonical with
  | None -> true
  | Some target ->
    match original with
    | None -> false
    | Some h -> H.name_of h = H.name_of target && H.algorithm h = H.algorithm target && m h = Some target

let aligned (m:Map.table) (original canonical:Core.request) : bool =
  alignment m (Simulator.source original) (Simulator.source canonical)

let alignment_known (m:Map.table) (h:H.output_handle) (target:H.output_handle{H.name_of target == H.name_of h})
  : Lemma
      (requires H.algorithm h == H.algorithm target /\ m h == Some target)
      (ensures alignment m (Some h) (Some target))
  = assert (alignment m (Some h) (Some target)) by (
      FStar.Tactics.norm [delta_only [`%alignment]; iota; zeta];
      FStar.Tactics.smt ())

let allowed (limit:nat) (original:Core.request) (m:Map.table) (q:B.request) : bool =
  if Private.allowed q then true
  else match q with
  | B.Set n at_level target _ _ ->
    if not (Dep.is_output n) || H.name_of target <> n || H.level target > limit ||
      (match at_level with | None -> false | Some l -> l <> H.level target)
    then false
    else (match Simulator.source original with
    | None -> false
    | Some h ->
      H.name_of h = n && H.algorithm h = H.algorithm target && m h = Some target)
  | _ -> false

let joint (p:C.primitives) (limit:nat) (original:Core.request) (q:B.request)
  (s:B.state) (simulated:B.state & Ideal.state)
  : D.dist (E.result (B.response q & B.state) & E.result (B.response q & (B.state & Ideal.state))) =
  if Private.allowed q then Private.joint p limit q s (snd simulated)
  else match q as request returns
    D.dist (E.result (B.response request & B.state) & E.result (B.response request & (B.state & Ideal.state))) with
  | B.Set n _ target honest key ->
    if not (Dep.is_output n) || H.name_of target <> n || not (K.acceptable target key) then D.Abort
    else (match Simulator.source original with
    | None -> D.Abort
    | Some h ->
      if H.name_of h <> n then D.Abort
      else Set.joint n h target honest key s (fst simulated) (snd simulated))
  | _ -> D.Abort

let invalid_set (p:C.primitives) (limit:nat) (original:Core.request) (n:name) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:B.state) (simulated:B.state & Ideal.state)
  : Lemma
      (requires Dep.is_output n /\ not (K.acceptable h key))
      (ensures B.step p (EP.endpoint limit) (B.Set n level h honest key) s == D.Abort /\
        Context.interpret (Simulator.backend p limit original) Ideal.simulator_step
          (B.Set n level h honest key) simulated == D.Abort)
  = B.set_step p (EP.endpoint limit) n level h honest key s;
    Set.program_normalized p limit original n level h honest key (fst simulated);
    assert (Set.set_program p limit n level h honest key (fst simulated) (Simulator.source original) ==
      SSProve.Oracle.Fail)

let call (p:C.primitives) (limit:nat) (original:Core.request) (m:Map.table) (q:B.request)
  (s:B.state) (simulated:B.state & Ideal.state)
  : Lemma
      (requires separated m /\ allowed limit original m q /\ State.backend m s simulated)
      (ensures G.joint_valid (B.step p (EP.endpoint limit) q s)
        (Context.interpret (Simulator.backend p limit original) Ideal.simulator_step q simulated)
        (joint p limit original q s simulated) (Simulation.related (State.backend m)))
  = if Private.allowed q then Private.call p limit original q m s (fst simulated) (snd simulated)
    else (match q as request returns
      (unit -> Lemma
        (requires separated m /\ allowed limit original m request /\ not (Private.allowed request) /\
          State.backend m s simulated)
        (ensures G.joint_valid (B.step p (EP.endpoint limit) request s)
          (Context.interpret (Simulator.backend p limit original) Ideal.simulator_step request simulated)
          (joint p limit original request s simulated) (Simulation.related (State.backend m)))) with
    | B.Set n level target honest key -> fun _ ->
      if not (K.acceptable target key) then invalid_set p limit original n level target honest key s simulated
      else (match Simulator.source original with
      | None -> ()
      | Some h ->
        Set.call p limit original n h target level honest key m s (fst simulated) (snd simulated);
        assert (joint p limit original (B.Set n level target honest key) s simulated ==
          Set.joint n h target honest key s (fst simulated) (snd simulated)) by (
          FStar.Tactics.norm [delta_only [`%joint; `%B.response]; iota; zeta];
          FStar.Tactics.smt ()))
    | _ -> fun _ -> ()) ()

let support (p:C.primitives) (limit:nat) (original:Core.request) (m:Map.table) (q:B.request)
  (s:B.state) (simulated:B.state & Ideal.state) (post:E.result (B.response q & B.state) -> prop)
  : Lemma
      (requires separated m /\ allowed limit original m q /\ State.backend m s simulated /\
        D.supported (B.step p (EP.endpoint limit) q s) post)
      (ensures D.supported (joint p limit original q s simulated) (fun pair -> post (fst pair)))
  = if Private.allowed q then Private.support p limit q s (snd simulated) post
    else (match q as request returns
      (post:(E.result (B.response request & B.state) -> prop) -> Lemma
        (requires separated m /\ allowed limit original m request /\ not (Private.allowed request) /\
          State.backend m s simulated /\ D.supported (B.step p (EP.endpoint limit) request s) post)
        (ensures D.supported (joint p limit original request s simulated) (fun pair -> post (fst pair)))) with
    | B.Set n level target honest key -> fun post ->
      if not (K.acceptable target key) then ()
      else (match Simulator.source original with
      | None -> ()
      | Some h ->
        Set.support p limit n h target level honest key m s (fst simulated) (snd simulated) post;
        assert (joint p limit original (B.Set n level target honest key) s simulated ==
          Set.joint n h target honest key s (fst simulated) (snd simulated)) by (
          FStar.Tactics.norm [delta_only [`%joint; `%B.response]; iota; zeta];
          FStar.Tactics.smt ()))
    | _ -> fun post -> ()) post

let access (dh:Core.dh) (limit:nat) (original:Core.request) (m:Map.table)
  (q:Core.request{not (Core.GetOutput? q)})
  : Lemma
      (requires aligned m original q)
      (ensures Access.uses (Core.implementation dh true limit q) (allowed limit original m))
  = match q with
    | Core.Register _ _ _ _ | Core.GetOutput _ -> ()
    | Core.Generate group -> Primitive.generate_access_generic (allowed limit original m) dh group
    | Core.Combine x y -> Primitive.combine_access_generic (allowed limit original m) dh x y
    | Core.Extract n left right ->
      let h = H.Extract n left right in
      if not (H.valid h) || H.level h > limit then ()
      else (match H.algorithm h with
      | None -> ()
      | Some a ->
        Writes.parents_private h;
        Primitive.extract_body_access_generic (allowed limit original m) true n a h left right)
    | Core.Expand n parent resuming args ->
      match Core.label n resuming with
      | None -> ()
      | Some label ->
        let h = H.Expand n label parent args in
        if not (H.valid h) || H.level h > limit then ()
        else match H.algorithm h with
        | None -> ()
        | Some a ->
          Writes.parents_private h;
          if Dep.is_output n then (
            assert (Simulator.source q == Some h);
            match Simulator.source original with | None | Some _ -> ()
          );
          Primitive.expand_body_access_generic (allowed limit original m) n a h parent label args
