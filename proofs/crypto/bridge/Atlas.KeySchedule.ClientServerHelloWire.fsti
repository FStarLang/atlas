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
module Receive = Atlas.KeySchedule.ClientServerHello
module Transport = Atlas.KeySchedule.ClientFlightTransport
module HT = TLS13.Impl.Client.HandshakeTrace
module History = Common.TCP.History
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let profile (hello:SH.serverHello) : GTot prop =
  CP.parseback (M.ServerHello hello) /\
  B.length (W.serialize_handshake (M.ServerHello hello)) <= 16640

let packet (hello:SH.serverHello) : GTot B.bytes =
  W.serialize_record T.Handshake (W.serialize_handshake (M.ServerHello hello))

val decoded_prefix (hello:SH.serverHello{profile hello}) (state:R.direction_state)
  (tail:B.bytes) (count:nat{count <= B.length (B.append (packet hello) tail)})
  : Lemma
      (let bytes = Seq.slice (B.append (packet hello) tail) 0 count in
       DW.buffered_plaintext state bytes ==
         (if count < B.length (packet hello) then None
          else Some (B.length (packet hello), false,
            {M.content_type=T.Handshake; M.fragment=W.serialize_handshake (M.ServerHello hello)})) /\
       (count < B.length (packet hello) ==> W.record_prefix_incomplete bytes))

val input (hello:SH.serverHello{profile hello}) (before:CS.connection_state) (bytes tail:B.bytes)
  : Lemma
      (requires History.bytes_exact_prefix bytes (B.append (packet hello) tail))
      (ensures Receive.input hello before bytes)

val complete_message_prefix (hello:SH.serverHello{profile hello}) (state:R.direction_state)
  (bytes tail:B.bytes)
  : Lemma
      (requires not (W.record_prefix_incomplete bytes) /\
        History.bytes_exact_prefix bytes (B.append (packet hello) tail))
      (ensures B.length (packet hello) <= B.length bytes /\
        Seq.slice bytes 0 (B.length (packet hello)) == packet hello /\
        DW.buffered_plaintext state bytes ==
          Some (B.length (packet hello), false,
            {M.content_type=T.Handshake; M.fragment=W.serialize_handshake (M.ServerHello hello)}))

val network_from_stream (hello:SH.serverHello{profile hello}) (step:HT.step) (tail:B.bytes)
  : Lemma
      (requires HT.valid step /\ HT.Network? step.action /\
        TLS13.Impl.Client.Types.connection_control_not_failed step.before /\
        History.bytes_exact_prefix (Transport.received step)
          (B.append step.before.cs_wire_log.raw_received (B.append (packet hello) tail)))
      (ensures Receive.network_input hello step)

val network_from_peer (hello:SH.serverHello{profile hello}) (step:HT.step) (tail peer_sent:B.bytes)
  : Lemma
      (requires HT.valid step /\ HT.Network? step.action /\
        TLS13.Impl.Client.Types.connection_control_not_failed step.before /\
        History.bytes_exact_prefix (Transport.received step) peer_sent /\
        History.bytes_exact_prefix peer_sent
          (B.append step.before.cs_wire_log.raw_received (B.append (packet hello) tail)))
      (ensures Receive.network_input hello step)
