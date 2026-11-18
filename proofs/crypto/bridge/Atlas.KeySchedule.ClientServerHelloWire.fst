module Atlas.KeySchedule.ClientServerHelloWire

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module M = TLS13.Messages
module T = TLS13.Types
module W = TLS13.Wire.Spec
module R = TLS13.Record.Spec
module SH = TLS13.Wire.Generated.ServerHello
module CP = Atlas.KeySchedule.Checkpoints
module DW = TLS13.Impl.Parser.DecoderWF
module Clear = Atlas.KeySchedule.CleartextWire
module Receive = Atlas.KeySchedule.ClientServerHello
module Transport = Atlas.KeySchedule.ClientFlightTransport
module HT = TLS13.Impl.Client.HandshakeTrace
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module History = Common.TCP.History
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let decoded_prefix (hello:SH.serverHello{profile hello}) (state:R.direction_state)
  (tail:B.bytes) (count:nat{count <= B.length (B.append (packet hello) tail)})
  : Lemma
      (let bytes = Seq.slice (B.append (packet hello) tail) 0 count in
       DW.buffered_plaintext state bytes ==
         (if count < B.length (packet hello) then None
          else Some (B.length (packet hello), false,
            {M.content_type=T.Handshake; M.fragment=W.serialize_handshake (M.ServerHello hello)})) /\
       (count < B.length (packet hello) ==> W.record_prefix_incomplete bytes))
  = Clear.decoded_prefix (M.ServerHello hello) state tail count

let input (hello:SH.serverHello{profile hello}) (before:CS.connection_state) (bytes tail:B.bytes)
  : Lemma
      (requires History.bytes_exact_prefix bytes (B.append (packet hello) tail))
      (ensures Receive.input hello before bytes)
  =
  Clear.framing (M.ServerHello hello);
  Seq.lemma_eq_elim bytes (Seq.slice (B.append (packet hello) tail) 0 (B.length bytes));
  decoded_prefix hello before.cs_model.model_record.record_read tail (B.length bytes)

let complete_message_prefix hello state bytes tail =
  Clear.complete_message_prefix (M.ServerHello hello) state bytes tail

let network_from_stream (hello:SH.serverHello{profile hello}) (step:HT.step) (tail:B.bytes)
  : Lemma
      (requires HT.valid step /\ HT.Network? step.action /\
        TLS13.Impl.Client.Types.connection_control_not_failed step.before /\
        History.bytes_exact_prefix (Transport.received step)
          (B.append step.before.cs_wire_log.raw_received (B.append (packet hello) tail)))
      (ensures Receive.network_input hello step)
  =
  Transport.input_prefix step (B.append (packet hello) tail);
  match step.action with
  | HT.Network _ _ _ _ result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield received _ _ _ | BS.DriveReject received _ _ ->
       input hello step.before (BN.result_input received) tail
     | BS.DriveExhausted -> ()
     | _ -> false_elim ())
  | _ -> false_elim ()

let network_from_peer (hello:SH.serverHello{profile hello}) (step:HT.step) (tail peer_sent:B.bytes)
  : Lemma
      (requires HT.valid step /\ HT.Network? step.action /\
        TLS13.Impl.Client.Types.connection_control_not_failed step.before /\
        History.bytes_exact_prefix (Transport.received step) peer_sent /\
        History.bytes_exact_prefix peer_sent
          (B.append step.before.cs_wire_log.raw_received (B.append (packet hello) tail)))
      (ensures Receive.network_input hello step)
  =
  Transport.prefix_transitive (Transport.received step) peer_sent
    (B.append step.before.cs_wire_log.raw_received (B.append (packet hello) tail));
  network_from_stream hello step tail
