module Atlas.KeySchedule.PeerSampledHellos

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module CH = TLS13.Impl.Client.HandshakeTrace
module HT = TLS13.Impl.Server.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module RT = TLS13.Crypto.RandomTrace
module KEX = TLS13.KEX
module Startup = Atlas.KeySchedule.ClientStartup
module Draws = Atlas.KeySchedule.ClientStartupSampling
module Refresh = Atlas.KeySchedule.ServerHelloSampling
module Initial = Atlas.KeySchedule.ClientInitialPrefix
module Client = Atlas.KeySchedule.ClientHelloProduction
module Server = Atlas.KeySchedule.ServerHelloProduction
module Pair = Atlas.KeySchedule.PeerClientHello
module Public = Atlas.KeySchedule.PeerPublicClientHello
module Sample = Atlas.KeySchedule.HelloSampling
module ClientSample = Atlas.KeySchedule.ClientHelloSampling
module ClientHello = Atlas.KeySchedule.ClientHello
module Hellos = Atlas.KeySchedule.Hellos
module X = Atlas.KeySchedule.X25519
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module Seq = FStar.Seq
module SHB = TLS13.Wire.Generated.ServerHello_body
module K = TLS13.Keys
module Install = Atlas.KeySchedule.ServerKeyInstallation
module ServerHello = Atlas.KeySchedule.ServerHello
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

private let initial_transcript (config:CS.connection_config)
  : Lemma ((CS.initial config).cs_model.model_handshake.hs_transcript == B.empty)
  = ()

private let prepend_empty (raw:B.bytes)
  : Lemma (B.append B.empty raw == raw)
  =
  Seq.lemma_eq_intro (B.append B.empty raw) raw;
  Seq.lemma_eq_elim (B.append B.empty raw) raw

let produced (x:X.functions{X.realizes x}) (identity secret:B.bytes)
  (r:Public.execution) (draws:RT.trace)
  (client_start client_started send:CH.step) (client_tail:list CH.step)
  (server_start probe receive first:HT.step) (server_tail:list HT.step)
  (result:BH.server_flight_result) (material:B.bytes_of_len 128) (output:BH.flight_output)
  : Lemma
      (requires Public.valid identity secret r /\ Public.causal r /\ not KEX.client_offers_hybrid /\
        Public.receipt identity secret r (Public.ClientHelloAccepted draws) /\
        r.client_steps == client_start::client_started::send::client_tail /\
        r.server_steps == server_start::probe::receive::first::server_tail /\
        first.action == HT.Flight result material output)
      (ensures result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed)
  =
  Pair.accepted r.client_config r.server_config identity secret draws send receive 20000;
  let own = ID.indefinite_description_ghost C.x25519_private
    (fun own ->
      match receive.after.cs_model.model_handshake.hs_client_hello with
      | Some ch -> CS.client_hello_kex ch C.KexX25519 == Some (C.x25519_public_from_private own)
      | None -> False) in
  assert (x.public own == C.x25519_public_from_private own);
  Server.honest x identity secret first own material output result

let accepted (x:X.functions{X.realizes x})
  (p256:ClientSample.p256_public_function{ClientSample.realizes_p256 p256})
  (identity secret:B.bytes) (r:Public.execution) (draws:RT.trace)
  (client_start client_started send client_sent:CH.step) (client_tail:list CH.step)
  (server_start probe receive first:HT.step) (server_tail:list HT.step)
  (result:BH.server_flight_result{result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed})
  (material:B.bytes_of_len 128) (output:BH.flight_output)
  : Ghost (Hellos.public_inputs & C.x25519_public & C.x25519_public)
      (requires Public.valid identity secret r /\ Public.causal r /\ not KEX.client_offers_hybrid /\
        Public.receipt identity secret r (Public.ClientHelloAccepted draws) /\
        r.client_steps == client_start::client_started::send::client_sent::client_tail /\
        r.server_steps == server_start::probe::receive::first::server_tail /\
        first.action == HT.Flight result material output)
      (ensures (fun (input,client_key,server_key) ->
        ClientSample.metadata_ready r.client_config /\ CLH.successful_draws draws /\
        CL.raw_slice material 0 32 <> SHB.serverHello_body_cst /\
        Install.pending first.after /\
        first.after.cs_model.model_handshake.hs_transcript == Hellos.raw input client_key server_key /\
        first.after.cs_model.model_handshake.hs_server_hello ==
          Some (ServerHello.message input.server_random server_key input.client.random input.suite) /\
        (exists (shared:C.x25519_shared_secret).
          first.after.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared /\
          x.shared (CL.raw_slice material 32 64) client_key == Some shared /\
          first.after.cs_model.model_handshake.hs_keys.ks_handshake_secret ==
            Some (K.handshake_secret (K.early_secret B.empty) shared)) /\
        (exists (startup:Draws.outcome).
          startup.draws == draws /\
          Sample.project x p256 r.client_config startup (Refresh.observed true (Some material)) ==
            Some (input,client_key,server_key)) /\
        server_key == x.public (CL.raw_slice material 32 64) /\
        (exists random own auxiliary.
          draws == [{RT.width=32; RT.value=Some random};
                    {RT.width=32; RT.value=Some own};
                    {RT.width=32; RT.value=Some auxiliary}] /\
          client_key == x.public own /\
          input.client == ClientSample.public_inputs r.client_config random (p256 auxiliary) /\
          input == Sample.public_inputs input.client client_key material)))
  =
  let before = CS.initial r.client_config in
  initial_transcript r.client_config;
  Draws.selected_widths before send.before draws;
  Startup.selected_frame before send.before draws;
  Initial.initial r.client_config;
  Initial.selected_pending before send.before draws 20000;
  Client.actual send 20000;
  let start = Some?.v send.before.cs_model.model_handshake.hs_start in
  Pair.accepted r.client_config r.server_config identity secret draws send receive 20000;
  Client.state send.before send.after start;
  Initial.selected_message before send.before send.after draws start;
  assert (first.before == receive.after);
  Server.classical first.before first.after material result;
  Server.state first.before first.after material result;
  Sample.actual x p256 before send.before first.before draws start material;
  let client,key = ClientSample.sampled_start x p256 r.client_config draws in
  ClientHello.constructed client key;
  ClientSample.actual before send.before draws start;
  ClientSample.sampled_start_realizes x p256 r.client_config draws;
  assert (first.before.cs_model.model_handshake.hs_client_hello == Some (ClientHello.message client key));
  Sample.server_actual x client key first.before material;
  assert (x.shared (CL.raw_slice material 32 64) key ==
    C.x25519_shared (CL.raw_slice material 32 64) key);
  let input = Sample.public_inputs client key material in
  let server_key = Sample.server_share x material in
  Sample.project_success x p256 r.client_config draws material;
  assert (exists (startup:Draws.outcome).
    startup.draws == draws /\
    Sample.project x p256 r.client_config startup (Refresh.observed true (Some material)) ==
      Some (input,key,server_key));
  let random,own,auxiliary = ClientSample.seeds draws in
  let raw = W.serialize_handshake (M.ClientHello (CM.client_hello_of_start start)) in
  prepend_empty raw;
  assert (send.after.cs_model.model_handshake.hs_transcript == raw);
  assert (first.before.cs_model.model_handshake.hs_transcript == raw);
  assert (first.after.cs_model.model_handshake.hs_transcript == Hellos.raw input key server_key);
  input,key,server_key
