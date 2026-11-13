module TLS.OutputReadSimulation

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module Map = TLS.Mapping
module MC = TLS.MappingCorrespondence
module Read = TLS.MappingRead
module Front = TLS.MappingFront
module Ideal = TLS.OutputFunctionality
module Simulator = TLS.OutputSimulator
module State = TLS.OutputSimulatorState
module Store = TLS.OutputStoreRenaming
module Mapped = TLS.OutputMappedSimulation
module Execution = TLS.OutputMappedExecution
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module G = SSProve.Game
module R = SSProve.Relational
module Context = SSProve.Context
module Simulation = SSProve.StoppedSimulation
module Support = SSProve.Support

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let remote_read (h:H.output_handle) (local:Map.table & B.state) (remote:Ideal.state) =
  D.map (fun value -> E.Normal (value,(local,remote))) (K.get h (remote (H.name_of h)))

let joint (h:H.output_handle) (m:Map.table) (s:B.state) (local:B.state) (remote:Ideal.state) =
  D.map (fun value -> E.Normal (value,(m,s)),E.Normal (value,((m,local),remote)))
    (K.get h (remote (H.name_of h)))

let canonical (p:C.primitives) (dh:Core.dh) (original_limit limit:nat)
  (h:H.output_handle) (m:Map.table) (s:B.state) (local:B.state) (remote:Ideal.state)
  : Lemma
      (requires MC.algorithms m /\ State.backend m s (local,remote))
      (ensures Front.handler p dh original_limit limit (Core.GetOutput h) (m,s) ==
        D.map (fun value -> E.Normal (value,(m,s))) (K.get h (remote (H.name_of h))))
  = Read.get p dh original_limit limit h m s;
    match m h with
    | None -> assert ((remote (H.name_of h)).keys h == None)
    | Some target ->
      Store.get m h target (remote (H.name_of h)) (s.stores (H.name_of h));
      match (s.stores (H.name_of h)).keys target with | None | Some _ -> ()

let public_read (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (h:H.output_handle) (local:Map.table & B.state) (remote:Ideal.state)
  : Lemma
      (Context.interpret (Ideal.implementation (Simulator.simulate p dh original_limit limit parse))
        Ideal.step (Core.GetOutput h) (local,remote) == remote_read h local remote)
  = match (remote (H.name_of h)).keys h with
    | None | Some _ ->
      assert (Context.interpret (Ideal.implementation (Simulator.simulate p dh original_limit limit parse))
        Ideal.step (Core.GetOutput h) (local,remote) == remote_read h local remote) by (
        FStar.Tactics.norm [delta_only [`%Context.interpret; `%Ideal.implementation; `%Context.forward;
          `%Ideal.step; `%E.run; `%E.finish; `%D.map; `%D.bind; `%Context.merge; `%K.get; `%remote_read]; iota; zeta];
        FStar.Tactics.smt ())

let binder_read (p:C.primitives) (dh:Core.dh) (original_limit limit:nat)
  (h:H.output_handle{H.name_of h == BINDER}) (m:Map.table) (s:B.state) (local:B.state) (remote:Ideal.state)
  : Lemma
      (requires State.backend m s (local,remote))
      (ensures Execution.step p dh original_limit limit (Core.GetOutput h) ((m,local),remote) ==
        remote_read h (m,local) remote)
  = match m h with
    | None -> assert ((remote BINDER).keys h == None)
    | Some _ ->
      (match (remote BINDER).keys h with
       | None | Some _ ->
         assert (Execution.step p dh original_limit limit (Core.GetOutput h) ((m,local),remote) ==
           remote_read h (m,local) remote) by (
           FStar.Tactics.norm [delta_only [`%Execution.step; `%Context.interpret; `%Simulator.mapped;
             `%Context.forward; `%Ideal.simulator_step; `%Ideal.step; `%E.run; `%E.finish; `%D.map;
             `%D.bind; `%Context.merge; `%K.get; `%remote_read]; iota; zeta];
           FStar.Tactics.smt ()))

let call (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (h:H.output_handle) (m:Map.table) (s:B.state) (local:B.state) (remote:Ideal.state)
  : Lemma
      (requires Mapped.relation parse limit (m,s) ((m,local),remote))
      (ensures G.joint_valid (Front.handler p dh original_limit limit (Core.GetOutput h) (m,s))
        (remote_read h (m,local) remote) (joint h m s local remote)
        (Simulation.related (Mapped.relation parse limit)))
  = canonical p dh original_limit limit h m s local remote;
    match (remote (H.name_of h)).keys h with
    | None -> ()
    | Some stored ->
      let value = ({K.algorithm=H.algorithm h; K.value=stored.value},stored.honest) in
      R.return_rule (E.Normal (value,(m,s))) (E.Normal (value,((m,local),remote)))
        (Simulation.related (Mapped.relation parse limit))

let support (p:C.primitives) (dh:Core.dh) (original_limit limit:nat)
  (h:H.output_handle) (m:Map.table) (s:B.state) (local:B.state) (remote:Ideal.state)
  (post:E.result ((K.tagged & bool) & (Map.table & B.state)) -> prop)
  : Lemma
      (requires MC.algorithms m /\ State.backend m s (local,remote) /\
        D.supported (Front.handler p dh original_limit limit (Core.GetOutput h) (m,s)) post)
      (ensures D.supported (joint h m s local remote) (fun pair -> post (fst pair)))
  = canonical p dh original_limit limit h m s local remote;
    match (remote (H.name_of h)).keys h with | None | Some _ -> ()
