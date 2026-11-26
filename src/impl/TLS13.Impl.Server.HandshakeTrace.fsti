module TLS13.Impl.Server.HandshakeTrace

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CL = TLS13.ConnectionLog
module RT = TLS13.Crypto.RandomTrace
module LT = TLS13.Impl.Server.LocalTrace
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BS = Common.BufferedStream
module CPI = Common.ProtocolImplementation
module Sig = TLS13.Impl.Server.SignaturePreservation
module SZ = FStar.SizeT
module L = FStar.List.Tot
module Schedule = TLS13.Impl.Server.Schedule
module Q = TLS13.Impl.ConnectionState.Queries

type refresh_stop =
  | RefreshRandomFailed
  | RefreshSelectionNotReady
  | RefreshSentinelCollision

noeq type action =
  | StartServer
  | Local: status:BL.local_status -> steps:list LT.step -> action
  | Flight: status:BH.server_flight_result -> material:B.bytes_of_len 128 ->
      output:BH.flight_output -> action
  | Network: old_network:B.bytes -> network:B.bytes ->
      old_application:B.bytes -> application:B.bytes -> result:BN.completed_drive -> action
  | StoppedRefresh: reason:refresh_stop -> event:RT.event -> action

noeq type step = {
  before: CS.connection_state;
  after: CS.connection_state;
  action: action;
}

let selection_same (before after:CS.connection_state) : prop =
  after.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
    before.CS.cs_model.CS.model_handshake.CS.hs_server_selection

let valid (identity secret:B.bytes) (s:step) : prop =
  match s.action with
  | StartServer -> CM.can_start_server s.before /\ s.after == CM.started_server_state s.before
  | Local status steps ->
    s.before.cs_model.model_control <> CS.ControlHandshaking CS.HsClientHelloReceived /\
    BL.execution s.before s.after identity secret 1 status steps /\
    (status == BL.LocalNotReady ==> not (Schedule.local_available s.before)) /\
    (status == BL.LocalUnsupported ==> BL.unsupported s.before) /\
    selection_same s.before s.after
  | Flight status material output ->
    s.before.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\
    Q.server_parameters_ready s.before /\
    BH.flight_output_correct s.before s.after status output /\
    BH.server_hello_produced s.before s.after material status /\
    (if BH.uses_hybrid_flight s.before then BH.hybrid_flight_correct s.before s.after material status
     else BH.classical_flight_correct s.before s.after material status) /\
    BH.selection_payload_transition s.before s.after material /\ Sig.same s.before s.after
  | Network old_network network old_application application result ->
    not (Schedule.local_available s.before) /\
    BN.completed_drive_correct s.before s.after old_network network old_application application result /\
    selection_same s.before s.after /\ Sig.same s.before s.after
  | StoppedRefresh reason event ->
    s.before.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\
    s.before == s.after /\ event.RT.width == 128 /\
    (reason == RefreshRandomFailed <==> event.RT.value == None) /\
    (reason == RefreshSelectionNotReady ==> ~(Q.server_parameters_ready s.before)) /\
    (reason == RefreshSentinelCollision ==>
      Q.server_parameters_ready s.before /\
      (match event.RT.value with
       | Some payload ->
         CL.raw_slice payload 0 32 == TLS13.Wire.Generated.ServerHello_body.serverHello_body_cst
       | None -> False))

let step_draws (a:action) : RT.trace =
  match a with
  | StartServer -> []
  | Local _ steps -> LT.draws steps
  | Flight _ material _ -> [{ RT.width = 128; RT.value = Some material }]
  | Network _ _ _ _ _ -> []
  | StoppedRefresh _ event -> [event]

let write_complete (a:action) : prop =
  match a with
  | Local _ steps -> LT.complete steps
  | Flight _ _ output -> SZ.eq output.BH.written output.BH.requested
  | _ -> True

let continuing (a:action) : prop =
  match a with
  | StartServer -> True
  | Local status _ -> status == BL.LocalProcessed \/ status == BL.LocalNotReady
  | Flight status _ _ -> status == BH.ServerFlightOk
  | Network _ _ _ _ result -> BS.DriveYield? result.BN.completed_drive_outcome
  | StoppedRefresh _ _ -> False

let step_sent (initial:B.bytes) (a:action) : B.bytes =
  match a with
  | Local _ steps -> LT.sent initial steps
  | Flight _ _ output -> B.append initial (CPI.output_prefix output.BH.network output.BH.written)
  | _ -> initial

let step_reads_from (initial:B.bytes) (a:action) : GTot prop =
  match a with
  | Network _ _ _ _ result -> Ghost.reveal result.BN.completed_drive_read_start == initial
  | _ -> True

let step_received (initial:B.bytes) (a:action) : GTot B.bytes =
  match a with
  | Network _ _ _ _ result ->
    BS.received_after initial (Ghost.reveal result.BN.completed_drive_read_chunks)
  | _ -> initial

let rec follows (identity secret:B.bytes) (before after:CS.connection_state)
  (steps:list step) : Tot prop (decreases steps) =
  match steps with
  | [] -> before == after
  | s::rest ->
    s.before == before /\ valid identity secret s /\ follows identity secret s.after after rest

let rec draws (steps:list step) : RT.trace =
  match steps with
  | [] -> []
  | s::rest -> L.append (step_draws s.action) (draws rest)

let rec sent (initial:B.bytes) (steps:list step) : Tot B.bytes (decreases steps) =
  match steps with
  | [] -> initial
  | s::rest -> sent (step_sent initial s.action) rest

let rec received (initial:B.bytes) (steps:list step) : GTot B.bytes (decreases steps) =
  match steps with
  | [] -> initial
  | s::rest -> received (step_received initial s.action) rest

let rec reads_from (initial:B.bytes) (steps:list step) : GTot prop (decreases steps) =
  match steps with
  | [] -> True
  | s::rest -> step_reads_from initial s.action /\ reads_from (step_received initial s.action) rest

let rec complete (steps:list step) : prop =
  match steps with
  | [] -> True
  | s::rest -> write_complete s.action /\ complete rest

let rec successful (steps:list step) : prop =
  match steps with
  | [] -> True
  | s::rest -> continuing s.action /\ write_complete s.action /\ successful rest

let rec ordered (steps:list step) : prop =
  match steps with
  | [] -> True
  | s::rest ->
    ((continuing s.action /\ write_complete s.action) \/ rest == []) /\ ordered rest

val single (identity secret:B.bytes) (s:step)
  : Lemma
      (requires valid identity secret s)
      (ensures follows identity secret s.before s.after [s] /\ ordered [s] /\
        draws [s] == step_draws s.action /\
        (complete [s] <==> write_complete s.action) /\
        (continuing s.action /\ write_complete s.action ==> successful [s]))

val append (identity secret:B.bytes) (before middle after:CS.connection_state)
  (left right:list step)
  : Lemma
      (requires follows identity secret before middle left /\
        follows identity secret middle after right /\ ordered left /\ ordered right /\ successful left)
      (ensures follows identity secret before after (L.append left right) /\
        ordered (L.append left right) /\
        draws (L.append left right) == L.append (draws left) (draws right) /\
        L.length (L.append left right) == L.length left + L.length right /\
        (complete (L.append left right) <==> complete left /\ complete right) /\
        (successful right ==> successful (L.append left right)))
      (decreases left)

val network_sent (before after:CS.connection_state)
  (old_network network old_application application:B.bytes) (result:BN.completed_drive)
  : Lemma
      (requires BN.completed_drive_correct before after old_network network old_application application result)
      (ensures after.CS.cs_wire_log.CL.raw_sent == before.CS.cs_wire_log.CL.raw_sent)

val step_sent_complete (identity secret:B.bytes) (s:step)
  : Lemma
      (requires valid identity secret s /\ write_complete s.action)
      (ensures step_sent s.before.CS.cs_wire_log.CL.raw_sent s.action == s.after.CS.cs_wire_log.CL.raw_sent)

val sent_complete (identity secret:B.bytes) (before after:CS.connection_state) (steps:list step)
  : Lemma
      (requires follows identity secret before after steps /\ complete steps)
      (ensures sent before.CS.cs_wire_log.CL.raw_sent steps == after.CS.cs_wire_log.CL.raw_sent)
      (decreases steps)

val sent_append (initial:B.bytes) (left right:list step)
  : Lemma (sent initial (L.append left right) == sent (sent initial left) right)
      (decreases left)

val partial_is_last (prefix:list step) (s:step) (suffix:list step)
  : Lemma
      (requires ordered (L.append prefix (s::suffix)) /\ not (write_complete s.action))
      (ensures suffix == [])
      (decreases prefix)

val reads_single (initial:B.bytes) (s:step)
  : Lemma (
      received initial [s] == step_received initial s.action /\
      (reads_from initial [s] <==> step_reads_from initial s.action))

val reads_append (initial:B.bytes) (left right:list step)
  : Lemma (
      received initial (L.append left right) == received (received initial left) right /\
      (reads_from initial (L.append left right) <==>
        reads_from initial left /\ reads_from (received initial left) right))
      (decreases left)
