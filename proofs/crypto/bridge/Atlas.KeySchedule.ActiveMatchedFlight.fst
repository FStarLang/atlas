module Atlas.KeySchedule.ActiveMatchedFlight

module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module HT = TLS13.Impl.Server.HandshakeTrace
module CH = TLS13.Wire.Generated.ClientHello
module SH = TLS13.Wire.Generated.ServerHello
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CP = Atlas.KeySchedule.Checkpoints
module Client = Atlas.KeySchedule.ClientHelloProduction
module Server = Atlas.KeySchedule.ServerHelloProduction
module Tr = Atlas.KeySchedule.Transcript
module CL = TLS13.ConnectionLog
module Seq = FStar.Seq
module SP = FStar.Seq.Properties

// First identify just the ClientHello. Requiring the server's usual
// X25519 preference on arbitrary injected ClientHellos would be unsound.
let classify (start:CS.handshake_start{start.start_client_hybrid_private == None})
  (sh:SH.serverHello) (t:B.bytes{Tr.hellos t == Some (CM.client_hello_of_start start,sh)})
  (identity secret:B.bytes) (step:HT.step{HT.valid identity secret step})
  (result:BH.server_flight_result) (material:B.bytes_of_len 128) (output:BH.flight_output)
  (ch:CH.clientHello) (produced:SH.serverHello) (suffix:B.bytes)
  : Lemma (requires
      step.action == HT.Flight result material output /\
      (result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed) /\
      step.before.cs_model.model_config.config_role == CS.ServerEndpoint /\
      step.before.cs_model.model_handshake.hs_client_hello == Some ch /\
      step.after.cs_model.model_handshake.hs_server_hello == Some produced /\
      CP.parseback (M.ClientHello ch) /\
      t == B.append (B.append (W.serialize_handshake (M.ClientHello ch))
                             (W.serialize_handshake (M.ServerHello produced))) suffix)
    (ensures ch == CM.client_hello_of_start start /\ sh == produced /\
      CS.server_hello_kex sh == Some (| C.KexX25519,
        C.x25519_public_from_private (CL.raw_slice material 32 64) |) /\
      Tr.server_mode sh == Some (TLS.Check.WithoutPSK TLS.Types.SHA256)) =
  let first = W.serialize_handshake (M.ClientHello ch) in
  let second = W.serialize_handshake (M.ServerHello produced) in
  Seq.append_assoc first second suffix;
  SP.append_slices first (B.append second suffix);
  W.lemma_parse_handshake_strong_prefix first t (M.ClientHello ch) (B.length first);
  assert (ch == CM.client_hello_of_start start);
  Client.classical start;
  assert (Server.profile step.before);
  Server.classical step.before step.after material result;
  Server.state step.before step.after material result;
  CP.hello_prefix ch produced suffix;
  CM.lemma_server_selected_suite_supported step.before;
  Atlas.KeySchedule.ServerHello.constructed (CL.raw_slice material 0 32)
    (C.x25519_public_from_private (CL.raw_slice material 32 64))
    (CM.stored_client_hello_session_id step.before) (CM.server_selected_suite step.before)
