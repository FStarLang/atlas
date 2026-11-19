module Atlas.KeySchedule.ClientHelloTranscript

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module HT = TLS13.Impl.Client.HandshakeTrace
module RT = TLS13.Crypto.RandomTrace
module M = TLS13.Messages
module T = TLS13.Types
module W = TLS13.Wire.Spec
module Reveal = TLS13.Wire.Spec.Reveal.Record
module Hello = Atlas.KeySchedule.ClientHello
module Production = Atlas.KeySchedule.ClientHelloProduction
module Startup = Atlas.KeySchedule.ClientStartup
module Initial = Atlas.KeySchedule.ClientInitialPrefix
module Replay = Atlas.KeySchedule.ClientHandshakeReplay
module Round = Atlas.KeySchedule.ClientReceiveRound
module E = Atlas.KeySchedule.Encoding
module Seq = FStar.Seq
module Clear = Atlas.KeySchedule.CleartextWire

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let payload (wire:TLS.Types.bytes) : TLS.Types.bytes =
  let bytes = E.to_bytes wire in
  if B.length bytes < 5 then []
  else E.from_bytes (Seq.slice bytes 5 (B.length bytes))

let cleartext (msg:M.handshake_msg{B.length (W.serialize_handshake msg) <= 16640})
  : Lemma (payload (E.from_bytes (Clear.packet msg)) == E.from_bytes (W.serialize_handshake msg))
  =
  let fragment = W.serialize_handshake msg in
  let header = Reveal.serialize_record_header T.Handshake (B.length fragment) in
  Reveal.lemma_serialize_record_reveal T.Handshake fragment;
  Reveal.lemma_serialize_handshake_record_header_reveal (B.length fragment);
  assert (B.length header == 5);
  Seq.lemma_eq_elim (Clear.packet msg) (B.append header fragment);
  E.bytes_inverse (Clear.packet msg);
  Seq.lemma_eq_intro (Seq.slice (Clear.packet msg) 5 (B.length (Clear.packet msg))) fragment;
  Seq.lemma_eq_elim (Seq.slice (Clear.packet msg) 5 (B.length (Clear.packet msg))) fragment

let packet (start:CS.handshake_start{CM.valid_start start})
  : Lemma (payload (E.from_bytes (Production.packet start)) ==
      E.from_bytes (W.serialize_handshake (M.ClientHello (CM.client_hello_of_start start))))
  =
  Hello.actual start;
  Hello.constructed (Hello.of_start start) start.start_client_key_share_public;
  let msg = M.ClientHello (CM.client_hello_of_start start) in
  W.lemma_serialize_tls_message_handshake msg;
  cleartext msg

private let empty_append (bytes:B.bytes)
  : Lemma (B.append B.empty bytes == bytes)
  =
  Seq.lemma_eq_intro (B.append B.empty bytes) bytes;
  Seq.lemma_eq_elim (B.append B.empty bytes) bytes

let sent (config:CS.connection_config{config.config_role == CS.ClientEndpoint})
  (draws:RT.trace) (send:HT.step) (capacity:nat{1766 <= capacity})
  : Lemma
      (requires Startup.selected (CS.initial config) send.before draws /\
        HT.valid send /\ HT.output_capacity capacity [send] /\ HT.write_complete send.action /\
        (match send.action with
         | HT.Local result _ _ -> result.ready_local_resp.status == TLS13.Impl.Client.Types.StepOk
         | _ -> False))
      (ensures (
        let transcript = payload (E.from_bytes (HT.step_sent B.empty send.action)) in
        transcript == E.from_bytes send.after.cs_model.model_handshake.hs_transcript /\
        Round.matches (Replay.initial transcript) send.after))
  =
  Replay.sent_actual config draws send capacity;
  Initial.initial config;
  Initial.selected_pending (CS.initial config) send.before draws capacity;
  Startup.selected_frame (CS.initial config) send.before draws;
  Production.actual send capacity;
  let start = Some?.v send.before.cs_model.model_handshake.hs_start in
  Production.state send.before send.after start;
  packet start;
  empty_append (Production.packet start);
  empty_append (W.serialize_handshake (M.ClientHello (CM.client_hello_of_start start)))
