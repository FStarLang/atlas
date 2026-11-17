module Atlas.KeySchedule.ServerHelloPrefix

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Server.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module Production = Atlas.KeySchedule.ServerHelloProduction
module Install = Atlas.KeySchedule.ServerKeyInstallation
module Wire = Atlas.KeySchedule.ClientServerHelloWire
module History = Common.TCP.History
module CPI = Common.ProtocolImplementation
module Q = TLS13.Impl.ConnectionState.Queries
module RT = TLS13.Crypto.RandomTrace
module CL = TLS13.ConnectionLog
module GSH = TLS13.Wire.Generated.ServerHello_body

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let refresh_status (reason:HT.refresh_stop) : Workflow.handshake_status =
  match reason with
  | HT.RefreshRandomFailed -> Workflow.HandshakeRandomFailed
  | HT.RefreshSelectionNotReady -> Workflow.HandshakeSelectionNotReady
  | HT.RefreshSentinelCollision -> Workflow.HandshakeSentinelCollision

let refresh_outcome (action:HT.action{HT.Flight? action \/ HT.StoppedRefresh? action})
  : GTot (option HT.refresh_stop) =
  match action with
  | HT.Flight _ _ _ -> None
  | HT.StoppedRefresh reason _ -> Some reason
  | _ -> false_elim ()

let collision (event:RT.event) : prop =
  match event.value with
  | Some payload -> CL.raw_slice payload 0 32 == GSH.serverHello_body_cst
  | None -> False

let selected_draw (identity secret:B.bytes)
  (first:HT.step{HT.valid identity secret first /\
    (HT.Flight? first.action \/ HT.StoppedRefresh? first.action)})
  : GTot (event:RT.event{
      event.width == 128 /\ HT.step_draws first.action == [event] /\
      (refresh_outcome first.action == Some HT.RefreshRandomFailed <==> event.value == None) /\
      (refresh_outcome first.action == Some HT.RefreshSelectionNotReady <==>
        Some? event.value /\ ~(Q.server_parameters_ready first.before)) /\
      (refresh_outcome first.action == Some HT.RefreshSentinelCollision <==>
        Some? event.value /\ Q.server_parameters_ready first.before /\ collision event) /\
      (refresh_outcome first.action == None <==>
        Some? event.value /\ Q.server_parameters_ready first.before /\ ~(collision event))})
  =
  match first.action with
  | HT.Flight _ material _ ->
    reveal_opaque (`%BH.server_hello_produced) BH.server_hello_produced;
    {RT.width=128; RT.value=Some material}
  | HT.StoppedRefresh reason event ->
    (match reason with
     | HT.RefreshRandomFailed -> ()
     | HT.RefreshSelectionNotReady -> ()
     | HT.RefreshSentinelCollision -> ());
    event
  | _ -> false_elim ()

let produced (step:HT.step) : GTot prop =
  match step.action with
  | HT.Flight result payload output ->
    if result = BH.ServerFlightOk || result = BH.ServerFlightTransportFailed then
      Wire.profile (Production.message step.before payload) /\ Install.pending step.after /\
      CPI.output_prefix output.network output.requested ==
        Wire.packet (Production.message step.before payload) /\
      History.bytes_exact_prefix (HT.step_sent step.before.cs_wire_log.raw_sent step.action)
        (B.append step.before.cs_wire_log.raw_sent (Wire.packet (Production.message step.before payload)))
    else output.requested == 0sz /\ output.written == 0sz /\
      HT.step_sent step.before.cs_wire_log.raw_sent step.action == step.before.cs_wire_log.raw_sent
  | HT.StoppedRefresh _ _ ->
    step.after == step.before /\
    HT.step_sent step.before.cs_wire_log.raw_sent step.action == step.before.cs_wire_log.raw_sent
  | _ -> False

let receipt (identity secret:B.bytes) (before after:CS.connection_state)
  (steps:list HT.step) (fuel:nat) (last:Workflow.handshake_status) : GTot prop =
  if fuel = 0 then steps == [] /\ after == before /\ last == Workflow.HandshakeExhausted
  else match steps with
  | [] -> False
  | first::tail ->
    first.before == before /\ HT.valid identity secret first /\ produced first /\
    (match first.action with
     | HT.Flight result _ _ ->
       if result = BH.ServerFlightOk then
         HT.follows identity secret first.after after tail /\
         (if fuel > 0 then Workflow.replay_status (fuel-1) after tail == Some last else False)
       else tail == [] /\ after == first.after /\
         last == (if result = BH.ServerFlightTransportFailed
                  then Workflow.HandshakeTransportFailed else Workflow.HandshakeStepFailed)
     | HT.StoppedRefresh reason _ ->
       tail == [] /\ after == before /\ last == refresh_status reason
     | _ -> False)

let extract (identity secret:B.bytes) (before:CS.connection_state{Production.profile before})
  (after:CS.connection_state) (steps:list HT.step) (fuel:nat) (last:Workflow.handshake_status)
  : Lemma
      (requires HT.follows identity secret before after steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures receipt identity secret before after steps fuel last)
  =
  if fuel = 0 then ()
  else match steps with
  | [] -> false_elim ()
  | first::tail ->
    assert (HT.follows identity secret first.after after tail);
    (match first.action with
     | HT.Flight result _ _ ->
       Production.actual identity secret first;
       if result = BH.ServerFlightOk then (
         assert (Workflow.replay_status (fuel-1) after tail == Some last)
       ) else (
         assert (tail == []);
         assert (after == first.after)
       )
     | HT.StoppedRefresh reason _ ->
       assert (tail == []);
       assert (after == first.after /\ first.after == before);
       (match reason with
        | HT.RefreshRandomFailed -> ()
        | HT.RefreshSelectionNotReady -> ()
        | HT.RefreshSentinelCollision -> ())
     | _ -> false_elim ());
    assert (receipt identity secret before after (first::tail) fuel last)
      by (FStar.Tactics.norm [delta_only [`%receipt]; iota; zeta]; FStar.Tactics.smt ())

let reads_unchanged (identity secret received:B.bytes) (before:CS.connection_state{Production.profile before})
  (after:CS.connection_state) (steps:list HT.step) (fuel:pos) (last:Workflow.handshake_status)
  : Lemma
      (requires HT.follows identity secret before after steps /\
        Workflow.replay_status fuel after steps == Some last /\ HT.reads_from received steps)
      (ensures
        (match steps with
         | first::tail ->
           HT.step_received received first.action == received /\
           HT.reads_from received tail /\ HT.received received steps == HT.received received tail
         | _ -> False))
  =
  extract identity secret before after steps fuel last;
  match steps with
  | first::_ ->
    (match first.action with
     | HT.Flight _ _ _ | HT.StoppedRefresh _ _ -> ()
     | _ -> false_elim ())
  | _ -> false_elim ()
