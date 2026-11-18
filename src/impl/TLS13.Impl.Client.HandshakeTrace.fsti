module TLS13.Impl.Client.HandshakeTrace

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module CT = TLS13.Impl.Client.Types
module C = TLS13.Impl.Client
module DS = TLS13.Impl.Client.Driver.State
module AT = TLS13.Impl.Client.ActionTrace
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module D = TLS13.Impl.Client.Drain
module DR = TLS13.Impl.Client.DrainReplay
module RT = TLS13.Crypto.RandomTrace
module BS = Common.BufferedStream
module CPI = Common.ProtocolImplementation
module L = FStar.List.Tot

noeq type action =
  | Local: result:DS.ready_local_action_result -> network:B.bytes -> application:B.bytes -> action
  | Drained
  | Network: old_network:B.bytes -> network:B.bytes ->
      old_application:B.bytes -> application:B.bytes -> result:BN.completed_drive -> action

noeq type step = {
  before: CS.connection_state;
  after: CS.connection_state;
  history: RT.trace;
  final_history: RT.trace;
  action: action;
}

let valid (s:step) : prop =
  match s.action with
  | Local result network application ->
    C.next_local_action_exact s.before (B.length network) 0 result.DS.ready_local_action /\
    AT.internal_processed result /\
    AT.signature_checked s.before result /\
    AT.functional s.before s.after result network application /\
    AT.trace s.history s.before s.after result s.final_history
  | Drained ->
    D.drained s.before s.after /\ DR.completed s.before s.after /\
    s.final_history == s.history
  | Network old_network network old_application application result ->
    BN.completed_drive_correct s.before s.after old_network network old_application application result /\
    s.final_history == s.history

let write_complete (a:action) : bool =
  match a with
  | Local result _ _ -> AT.write_complete result
  | _ -> true

let continuing (a:action) : bool =
  match a with
  | Local result _ _ ->
    if result.DS.ready_local_processed then result.DS.ready_local_resp.CT.status = CT.StepOk
    else not result.DS.ready_local_action.CT.next_local_ready
  | Drained -> true
  | Network _ _ _ _ result -> BS.DriveYield? result.BN.completed_drive_outcome

let step_sent (initial:B.bytes) (a:action) : B.bytes =
  match a with
  | Local result network _ ->
    if result.DS.ready_local_processed
    then B.append initial (CPI.output_prefix network result.DS.ready_local_written)
    else initial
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

let rec received (initial:B.bytes) (steps:list step) : GTot B.bytes (decreases steps) =
  match steps with
  | [] -> initial
  | s::rest -> received (step_received initial s.action) rest

let rec reads_from (initial:B.bytes) (steps:list step) : GTot prop (decreases steps) =
  match steps with
  | [] -> True
  | s::rest -> step_reads_from initial s.action /\ reads_from (step_received initial s.action) rest

let rec follows (before after:CS.connection_state) (history final_history:RT.trace)
  (steps:list step) : Tot prop (decreases steps) =
  match steps with
  | [] -> before == after /\ history == final_history
  | s::rest ->
    s.before == before /\ s.history == history /\ valid s /\
    follows s.after after s.final_history final_history rest

let rec sent (initial:B.bytes) (steps:list step) : Tot B.bytes (decreases steps) =
  match steps with
  | [] -> initial
  | s::rest -> sent (step_sent initial s.action) rest

let rec complete (steps:list step) : prop =
  match steps with
  | [] -> True
  | s::rest -> write_complete s.action /\ complete rest

let rec successful (steps:list step) : prop =
  match steps with
  | [] -> True
  | s::rest -> continuing s.action /\ write_complete s.action /\ successful rest

let rec output_capacity (capacity:nat) (steps:list step) : prop =
  match steps with
  | [] -> True
  | s::rest ->
    (match s.action with
     | Local _ network _ -> B.length network == capacity
     | _ -> True) /\ output_capacity capacity rest

val capacity_append (capacity:nat) (left right:list step)
  : Lemma
      (requires output_capacity capacity left /\ output_capacity capacity right)
      (ensures output_capacity capacity (L.append left right))
      (decreases left)

let rec certificate_checks (capacity:nat) (steps:list step) : prop =
  match steps with
  | [] -> True
  | s::rest ->
    (match s.action with
     | Local result _ _ -> AT.certificate_checked s.before result capacity
     | _ -> True) /\ certificate_checks capacity rest

val certificate_checks_append (capacity:nat) (left right:list step)
  : Lemma
      (requires certificate_checks capacity left /\ certificate_checks capacity right)
      (ensures certificate_checks capacity (L.append left right))
      (decreases left)

let rec ordered (steps:list step) : prop =
  match steps with
  | [] -> True
  | s::rest ->
    ((continuing s.action /\ write_complete s.action) \/ rest == []) /\ ordered rest

val single (s:step)
  : Lemma
      (requires valid s)
      (ensures follows s.before s.after s.history s.final_history [s] /\ ordered [s] /\
        (complete [s] <==> write_complete s.action) /\
        (continuing s.action /\ write_complete s.action ==> successful [s]))

val append (before middle after:CS.connection_state) (history midway final_history:RT.trace)
  (left right:list step)
  : Lemma
      (requires follows before middle history midway left /\
        follows middle after midway final_history right /\ ordered left /\ ordered right /\ successful left)
      (ensures follows before after history final_history (L.append left right) /\
        ordered (L.append left right) /\
        L.length (L.append left right) == L.length left + L.length right /\
        (complete (L.append left right) <==> complete left /\ complete right) /\
        (successful right ==> successful (L.append left right)))
      (decreases left)

val network_sent (before after:CS.connection_state)
  (old_network network old_application application:B.bytes) (result:BN.completed_drive)
  : Lemma
      (requires BN.completed_drive_correct before after old_network network old_application application result)
      (ensures after.CS.cs_wire_log.CL.raw_sent == before.CS.cs_wire_log.CL.raw_sent)

val step_sent_complete (s:step)
  : Lemma
      (requires valid s /\ write_complete s.action)
      (ensures step_sent s.before.CS.cs_wire_log.CL.raw_sent s.action == s.after.CS.cs_wire_log.CL.raw_sent)

val sent_complete (before after:CS.connection_state) (history final_history:RT.trace) (steps:list step)
  : Lemma
      (requires follows before after history final_history steps /\ complete steps)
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
