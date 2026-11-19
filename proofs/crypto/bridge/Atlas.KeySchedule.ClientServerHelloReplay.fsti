module Atlas.KeySchedule.ClientServerHelloReplay

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module HT = TLS13.Impl.Client.HandshakeTrace
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module DS = TLS13.Impl.Client.Driver.State
module RT = TLS13.Crypto.RandomTrace
module Derive = Atlas.KeySchedule.ClientDerivationPrefix
module T = TLS13.Types
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module SH = TLS13.Wire.Generated.ServerHello
module Bounds = TLS13.Impl.ConnectionState.Bounds
module E = Atlas.KeySchedule.Encoding
module Run = Atlas.KeySchedule.ClientReceiveController
module Round = Atlas.KeySchedule.ClientReceiveRound
module Receive = Atlas.KeySchedule.ClientReceive
module Input = Atlas.KeySchedule.ClientInput
module Auth = Atlas.KeySchedule.ClientAuthenticationInput
module Prefix = Atlas.KeySchedule.ClientServerHelloPrefix
module Wire = Atlas.KeySchedule.ClientServerHelloWire
module FlightTransport = Atlas.KeySchedule.ClientFlightTransport
module Read = Atlas.KeySchedule.ReadReplay
module Write = Atlas.KeySchedule.WriteReplay
module BT = Common.BufferedTCP
module BS = Common.BufferedStream
module History = Common.TCP.History
module L = FStar.List.Tot

let ready (before:Receive.state) (seen:bool) (suites:option (list T.cipher_suite))
  (fragment_len:nat) : bool =
  before.metadata.client && before.metadata.control = CS.ControlHandshaking CS.HsClientHelloSent &&
  not seen && fragment_len <= Bounds.max_server_hello_len &&
  L.length before.transcript <= Bounds.max_transcript_len - Bounds.max_server_hello_len &&
  (match suites with
   | Some (T.TLS_CHACHA20_POLY1305_SHA256::T.TLS_AES_128_GCM_SHA256::_) -> true
   | _ -> false)

let accepted (before:Receive.state) (fragment:TLS.Types.bytes) : Receive.state =
  {before with Receive.metadata={before.metadata with Input.control=CS.ControlHandshaking CS.HsServerHelloReceived};
    Receive.transcript=Write.extend before.transcript fragment}

let run (fuel:nat) (more:Read.classifier) (read:Read.reader)
  (packet fragment:TLS.Types.bytes) (seen:bool) (suites:option (list T.cipher_suite))
  (before:Run.state) : Run.round_result =
  let input = Read.run fuel more read before.read_index before.received before.pending in
  let next = {before with Run.received=input.received; Run.pending=input.pending;
    Run.read_index=before.read_index + L.length input.chunks} in
  if input.status = Read.ReadExhausted then {Run.next=next; Run.outcome=Run.InputExhausted}
  else if E.from_bytes (BT.take (E.to_bytes input.pending) (L.length packet)) <> packet then
    {Run.next={next with Run.public=Receive.failed before.public CM.tls_decode_error}; Run.outcome=Run.Rejected}
  else if ready before.public seen suites (L.length fragment) then
    {Run.next={next with Run.public=accepted before.public fragment;
       Run.pending=E.from_bytes (BT.drop (E.to_bytes input.pending) (L.length packet))};
     Run.outcome=Run.Proceed}
  else
    {Run.next={next with Run.public=Receive.failed before.public CM.tls_unexpected_message_error};
     Run.outcome=Run.Rejected}

val guard (origin:CS.connection_state) (fragment_len:nat)
  : Lemma (
      ready (Receive.project origin) (Some? origin.cs_model.model_handshake.hs_server_hello)
        (match origin.cs_model.model_handshake.hs_start with
         | None -> None | Some start -> Some start.start_cipher_suites) fragment_len
      <==> TLS13.Impl.ConnectionState.Queries.server_hello_ready origin fragment_len)

val actual (fuel:nat) (more:Read.classifier{Read.realizes more}) (read:Read.reader)
  (packet fragment:TLS.Types.bytes) (hello:SH.serverHello{Wire.profile hello})
  (seen:bool) (suites:option (list T.cipher_suite)) (before:Run.state)
  (step:HT.step) (tail:B.bytes)
  : Lemma
      (requires HT.valid step /\ HT.Network? step.action /\ Prefix.pending step.before /\
        Round.matches before step.before /\
        packet == E.from_bytes (Wire.packet hello) /\
        fragment == E.from_bytes (W.serialize_handshake (M.ServerHello hello)) /\
        seen == Some? step.before.cs_model.model_handshake.hs_server_hello /\
        suites == (match step.before.cs_model.model_handshake.hs_start with
          | None -> None | Some start -> Some start.start_cipher_suites) /\
        History.bytes_exact_prefix (FlightTransport.received step)
          (B.append step.before.cs_wire_log.raw_received (B.append (Wire.packet hello) tail)) /\
        (match step.action with
         | HT.Network _ _ _ _ result ->
           Ghost.reveal result.completed_drive_read_start == E.to_bytes before.received /\
           FStar.SizeT.v (Ghost.reveal result.completed_drive_read_fuel) == fuel /\
           Read.policy read before.read_index before.received before.pending
             (Ghost.reveal result.completed_drive_read_chunks)
         | _ -> False))
      (ensures (
        let result = run fuel more read packet fragment seen suites before in
        Round.matches result.next step.after /\ step.final_history == step.history /\
        HT.step_sent step.before.cs_wire_log.raw_sent step.action == step.before.cs_wire_log.raw_sent /\
        E.to_bytes result.next.received == FlightTransport.received step /\
        (match step.action with
         | HT.Network _ _ _ _ execution ->
           result.next.read_index == before.read_index +
             L.length (Ghost.reveal execution.completed_drive_read_chunks) /\
           result.outcome == (match execution.completed_drive_outcome with
             | BS.DriveYield _ _ _ _ -> Run.Proceed
             | BS.DriveReject _ _ _ -> Run.Rejected
             | BS.DriveExhausted -> Run.InputExhausted
             | _ -> Run.OutsideProfile)
         | _ -> False)))

val head (fuel:pos) (more:Read.classifier{Read.realizes more}) (read:Read.reader)
  (packet fragment:TLS.Types.bytes) (hello:SH.serverHello{Wire.profile hello})
  (seen:bool) (suites:option (list T.cipher_suite)) (before:Run.state)
  (origin:CS.connection_state{Prefix.pending origin}) (after:CS.connection_state)
  (history final_history:RT.trace) (first network:HT.step) (rest:list HT.step)
  (last:DS.driver_workflow_status) (tail:B.bytes)
  : Lemma
      (requires Round.matches before origin /\
        packet == E.from_bytes (Wire.packet hello) /\
        fragment == E.from_bytes (W.serialize_handshake (M.ServerHello hello)) /\
        seen == Some? origin.cs_model.model_handshake.hs_server_hello /\
        suites == (match origin.cs_model.model_handshake.hs_start with
          | None -> None | Some start -> Some start.start_cipher_suites) /\
        HT.follows origin after history final_history (first::network::rest) /\
        Workflow.replay_status fuel after (first::network::rest) == Some last /\
        HT.reads_from (E.to_bytes before.received) (first::network::rest) /\
        History.bytes_exact_prefix (HT.received (E.to_bytes before.received) (first::network::rest))
          (B.append origin.cs_wire_log.raw_received (B.append (Wire.packet hello) tail)) /\
        (match network.action with
         | HT.Network _ _ _ _ execution ->
           Read.policy read before.read_index before.received before.pending
             (Ghost.reveal execution.completed_drive_read_chunks)
         | _ -> True))
      (ensures (
        let result = run fuel more read packet fragment seen suites before in
        first.after == origin /\ network.before == origin /\
        HT.step_sent origin.cs_wire_log.raw_sent first.action == origin.cs_wire_log.raw_sent /\
        HT.step_sent origin.cs_wire_log.raw_sent network.action == origin.cs_wire_log.raw_sent /\
        network.final_history == history /\ Round.matches result.next network.after /\
        E.to_bytes result.next.received == FlightTransport.received network /\
        (match network.action with
         | HT.Network _ _ _ _ execution ->
           result.next.read_index == before.read_index +
             L.length (Ghost.reveal execution.completed_drive_read_chunks)
         | _ -> False) /\
        (if result.outcome = Run.Proceed then
           Derive.pending network.after /\
           HT.follows network.after after history final_history rest /\
           Workflow.replay_status (fuel-1) after rest == Some last
         else rest == [] /\ final_history == history /\
           ((result.outcome == Run.InputExhausted /\ last == DS.DriverWorkflowExhausted) \/
            (result.outcome == Run.Rejected /\ last == DS.DriverWorkflowStepFailed)))))
