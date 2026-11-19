module Atlas.KeySchedule.ClientServerHelloReplay

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module HT = TLS13.Impl.Client.HandshakeTrace
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module DS = TLS13.Impl.Client.Driver.State
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module SH = TLS13.Wire.Generated.ServerHello
module E = Atlas.KeySchedule.Encoding
module Run = Atlas.KeySchedule.ClientReceiveController
module Round = Atlas.KeySchedule.ClientReceiveRound
module Receive = Atlas.KeySchedule.ClientReceive
module Auth = Atlas.KeySchedule.ClientAuthenticationInput
module Prefix = Atlas.KeySchedule.ClientServerHelloPrefix
module Wire = Atlas.KeySchedule.ClientServerHelloWire
module FlightTransport = Atlas.KeySchedule.ClientFlightTransport
module Transport = Atlas.KeySchedule.ClientReceiveTransport
module ClientRead = Atlas.KeySchedule.ClientRead
module Read = Atlas.KeySchedule.ReadReplay
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module BT = Common.BufferedTCP
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let guard origin fragment_len =
  match origin.CS.cs_model.model_handshake.hs_start with
  | None -> ()
  | Some start ->
    (match start.start_cipher_suites with
     | TLS13.Types.TLS_CHACHA20_POLY1305_SHA256::TLS13.Types.TLS_AES_128_GCM_SHA256::_ -> ()
     | _ -> ())

private let accepted_projection (origin:CS.connection_state) (hello:SH.serverHello)
  : Lemma (
      let next = CM.received_server_hello_state origin hello (Wire.packet hello) in
      accepted (Receive.project origin) (E.from_bytes (W.serialize_handshake (M.ServerHello hello))) ==
        Receive.project next /\
      Auth.project origin == Auth.project next /\
      next.cs_wire_log.raw_received == B.append origin.cs_wire_log.raw_received (Wire.packet hello))
  =
  E.bytes_inverse origin.cs_model.model_handshake.hs_transcript;
  E.bytes_inverse (W.serialize_handshake (M.ServerHello hello))

private let rejected_projection (origin:CS.connection_state)
  : Lemma (
      let next = CM.local_fail_state origin CM.tls_unexpected_message_error in
      Receive.failed (Receive.project origin) CM.tls_unexpected_message_error == Receive.project next /\
      Auth.project origin == Auth.project next /\ next.cs_wire_log.raw_received == origin.cs_wire_log.raw_received)
  =
  Seq.lemma_eq_intro (B.append origin.cs_wire_log.raw_received B.empty) origin.cs_wire_log.raw_received;
  Seq.lemma_eq_elim (B.append origin.cs_wire_log.raw_received B.empty) origin.cs_wire_log.raw_received

let actual fuel more read packet fragment hello seen suites before step tail =
  Prefix.network hello step tail;
  FlightTransport.input_prefix step (B.append (Wire.packet hello) tail);
  match step.HT.action with
  | HT.Network old_network network old_app app execution ->
    Transport.input_matches step.before before.Run.received before.pending execution;
    ClientRead.actual fuel more read before.read_index before.received before.pending step.before step.after
      old_network network old_app app execution;
    let chunks = Ghost.reveal execution.BN.completed_drive_read_chunks in
    let input = BS.received_after (E.to_bytes before.pending) chunks in
    Read.received_append step.before.cs_wire_log.raw_received (E.to_bytes before.pending) chunks;
    Round.encoded_count chunks;
    E.bytes_inverse input;
    E.bytes_inverse (BS.received_after (E.to_bytes before.received) chunks);
    (match execution.completed_drive_outcome with
     | BS.DriveYield received _ _ _ | BS.DriveReject received _ _ ->
       Seq.lemma_eq_elim (BN.result_input received) input;
       Wire.complete_message_prefix hello step.before.cs_model.model_record.record_read input tail;
       guard step.before (B.length (W.serialize_handshake (M.ServerHello hello)));
       E.bytes_inverse (Wire.packet hello);
       accepted_projection step.before hello;
       rejected_projection step.before;
       E.bytes_inverse (BT.drop input (B.length (Wire.packet hello)));
       Transport.recombine step.before.cs_wire_log.raw_received input (B.length (Wire.packet hello))
     | BS.DriveExhausted -> ()
     | _ -> false_elim ())
  | _ -> false_elim ()

private let read_fuel (fuel:pos) (after:CS.connection_state) (first network:HT.step)
  (rest:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires Workflow.replay_status fuel after (first::network::rest) == Some last /\
        (match first.action with
         | HT.Local local _ _ -> not local.ready_local_processed /\ not local.ready_local_action.next_local_ready
         | _ -> False))
      (ensures (match network.action with
        | HT.Network _ _ _ _ execution ->
          FStar.SizeT.v (Ghost.reveal execution.completed_drive_read_fuel) == fuel
        | _ -> False))
  =
  match first.action, network.action with
  | HT.Local _ _ _, HT.Network _ _ _ _ _ -> ()
  | _ -> false_elim ()

let head fuel more read packet fragment hello seen suites before origin after
  history final_history first network rest last tail =
  Prefix.extract hello origin after history final_history (E.to_bytes before.Run.received)
    (first::network::rest) fuel last tail;
  Prefix.unavailable first;
  HT.step_sent_complete first;
  let received = HT.step_received (E.to_bytes before.received) network.action in
  FlightTransport.journal_extends received rest;
  FlightTransport.prefix_transitive received (HT.received received rest)
    (B.append origin.CS.cs_wire_log.raw_received (B.append (Wire.packet hello) tail));
  match first.HT.action, network.HT.action with
  | HT.Local local _ _, HT.Network _ _ _ _ execution ->
    assert (not local.ready_local_processed /\ not local.ready_local_action.next_local_ready);
    read_fuel fuel after first network rest last;
    actual fuel more read packet fragment hello seen suites before network tail;
    (match execution.completed_drive_outcome with
     | BS.DriveYield _ _ _ _ | BS.DriveReject _ _ _ | BS.DriveExhausted -> ()
     | _ -> false_elim ())
  | _ -> false_elim ()
