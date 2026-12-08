module Atlas.KeySchedule.HelloSampling

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CL = TLS13.ConnectionLog
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module KEX = TLS13.KEX
module Client = Atlas.KeySchedule.ClientHello
module ClientSampling = Atlas.KeySchedule.ClientHelloSampling
module Startup = Atlas.KeySchedule.ClientStartup
module Sampling = Atlas.KeySchedule.ClientStartupSampling
module Refresh = Atlas.KeySchedule.ServerHelloSampling
module Server = Atlas.KeySchedule.ServerHello
module Production = Atlas.KeySchedule.ServerHelloProduction
module Hellos = Atlas.KeySchedule.Hellos
module X = Atlas.KeySchedule.X25519
module Suite = TLS13.Wire.Generated.CipherSuite
module SHB = TLS13.Wire.Generated.ServerHello_body
module Sem = TLS13.Wire.Semantics
module M = TLS13.Messages
module W = TLS13.Wire.Spec

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let selected_suite (client:Client.public_inputs) (key:C.x25519_public)
  : suite:Suite.cipherSuite{suite == Suite.TLS_CHACHA20_POLY1305_SHA256 \/ suite == Suite.TLS_AES_128_GCM_SHA256} =
  if CM.cipher_suite_offered_b (Sem.clientHello_cipher_suites (Client.message client key))
      Suite.TLS_CHACHA20_POLY1305_SHA256
  then Suite.TLS_CHACHA20_POLY1305_SHA256
  else Suite.TLS_AES_128_GCM_SHA256

let public_inputs (client:Client.public_inputs) (key:C.x25519_public)
  (material:B.bytes_of_len 128{CL.raw_slice material 0 32 <> SHB.serverHello_body_cst})
  : Hellos.public_inputs = {
  Hellos.client=client;
  Hellos.server_random=CL.raw_slice material 0 32;
  Hellos.suite=selected_suite client key
}

let server_share (x:X.functions) (material:B.bytes_of_len 128) : C.x25519_public =
  x.public (CL.raw_slice material 32 64)

type public_view = Hellos.public_inputs & C.x25519_public & C.x25519_public

let project (x:X.functions) (p256:ClientSampling.p256_public_function)
  (config:CS.connection_config{not KEX.client_offers_hybrid})
  (startup:Sampling.outcome) (refresh:Refresh.outcome) : option public_view =
  if not startup.successful || not (ClientSampling.metadata_ready config) ||
      Some? refresh.decision then None
  else
    let material = Refresh.successful_material refresh in
    let client,key = ClientSampling.sampled_start x p256 config startup.draws in
    Some (public_inputs client key material, key, server_share x material)

let flight_callback (#a:Type0) (x:X.functions) (p256:ClientSampling.p256_public_function)
  (config:CS.connection_config{not KEX.client_offers_hybrid})
  (next:public_view -> option a) (startup:Sampling.outcome) (refresh:Refresh.outcome)
  : option a =
  match project x p256 config startup refresh with
  | None -> None
  | Some view -> next view

let project_success (x:X.functions) (p256:ClientSampling.p256_public_function)
  (config:CS.connection_config{not KEX.client_offers_hybrid /\ ClientSampling.metadata_ready config})
  (draws:Sampling.samples Sampling.widths{CLH.successful_draws draws})
  (material:B.bytes_of_len 128{CL.raw_slice material 0 32 <> SHB.serverHello_body_cst})
  : Lemma (
      let client,key = ClientSampling.sampled_start x p256 config draws in
      project x p256 config (Sampling.observed draws) (Refresh.observed true (Some material)) ==
        Some (public_inputs client key material, key, server_share x material))
  = ()

let server_actual (x:X.functions{X.realizes x})
  (client:Client.public_inputs) (key:C.x25519_public)
  (before:CS.connection_state)
  (material:B.bytes_of_len 128{CL.raw_slice material 0 32 <> SHB.serverHello_body_cst})
  : Lemma
      (requires before.cs_model.model_handshake.hs_client_hello == Some (Client.message client key))
      (ensures (
        let input = public_inputs client key material in
        Server.message input.server_random (server_share x material) input.client.random input.suite ==
          Production.message before material))
  =
  Client.constructed client key;
  assert (CM.stored_client_hello_session_id before == client.random);
  assert (CM.server_selected_suite before == selected_suite client key);
  assert (server_share x material == C.x25519_public_from_private (CL.raw_slice material 32 64))

let actual (x:X.functions{X.realizes x})
  (p256:ClientSampling.p256_public_function{ClientSampling.realizes_p256 p256})
  (before initialized server:CS.connection_state) (draws:Sampling.samples Sampling.widths)
  (start:CS.handshake_start{CM.valid_start start})
  (material:B.bytes_of_len 128{CL.raw_slice material 0 32 <> SHB.serverHello_body_cst})
  : Lemma
      (requires not KEX.client_offers_hybrid /\ Startup.selected before initialized draws /\
        initialized.cs_model.model_handshake.hs_start == Some start /\
        server.cs_model.model_handshake.hs_client_hello == Some (CM.client_hello_of_start start))
      (ensures ClientSampling.metadata_ready before.cs_model.model_config /\ CLH.successful_draws draws /\
        (let client,key = ClientSampling.sampled_start x p256 before.cs_model.model_config draws in
         Hellos.raw (public_inputs client key material) key (server_share x material) ==
           B.append (W.serialize_handshake (M.ClientHello (CM.client_hello_of_start start)))
             (W.serialize_handshake (M.ServerHello (Production.message server material)))))
  =
  ClientSampling.actual before initialized draws start;
  ClientSampling.sampled_start_realizes x p256 before.cs_model.model_config draws;
  let client,key = ClientSampling.sampled_start x p256 before.cs_model.model_config draws in
  server_actual x client key server material

(* ---- Both builds: the client offer of [ClientSampling.offer_start] ----
   (the server reply is still the X25519 [Refresh] material). *)

let offer_project (x:X.functions) (p256:ClientSampling.p256_public_function)
  (config:CS.connection_config)
  (startup:Sampling.outcome) (refresh:Refresh.outcome) : option public_view =
  if not startup.successful || not (ClientSampling.metadata_ready config) ||
      Some? refresh.decision then None
  else
    let material = Refresh.successful_material refresh in
    let client,key = ClientSampling.offer_start x p256 config startup.draws in
    Some (public_inputs client key material, key, server_share x material)

let offer_flight_callback (#a:Type0) (x:X.functions) (p256:ClientSampling.p256_public_function)
  (config:CS.connection_config)
  (next:public_view -> option a) (startup:Sampling.outcome) (refresh:Refresh.outcome)
  : option a =
  match offer_project x p256 config startup refresh with
  | None -> None
  | Some view -> next view

let offer_project_classical (x:X.functions) (p256:ClientSampling.p256_public_function)
  (config:CS.connection_config{not KEX.client_offers_hybrid})
  (startup:Sampling.outcome) (refresh:Refresh.outcome)
  : Lemma (offer_project x p256 config startup refresh == project x p256 config startup refresh)
  =
  if not startup.successful || not (ClientSampling.metadata_ready config) ||
      Some? refresh.decision then ()
  else ClientSampling.offer_start_classical x p256 config startup.draws

let offer_flight_callback_classical (#a:Type0) (x:X.functions) (p256:ClientSampling.p256_public_function)
  (config:CS.connection_config{not KEX.client_offers_hybrid})
  (next:public_view -> option a) (startup:Sampling.outcome) (refresh:Refresh.outcome)
  : Lemma (offer_flight_callback x p256 config next startup refresh ==
      flight_callback x p256 config next startup refresh)
  = offer_project_classical x p256 config startup refresh

let offer_project_success (x:X.functions) (p256:ClientSampling.p256_public_function)
  (config:CS.connection_config{ClientSampling.metadata_ready config})
  (draws:Sampling.samples Sampling.widths{CLH.successful_draws draws})
  (material:B.bytes_of_len 128{CL.raw_slice material 0 32 <> SHB.serverHello_body_cst})
  : Lemma (
      let client,key = ClientSampling.offer_start x p256 config draws in
      offer_project x p256 config (Sampling.observed draws) (Refresh.observed true (Some material)) ==
        Some (public_inputs client key material, key, server_share x material))
  = ()

let offer_actual (x:X.functions{X.realizes x})
  (p256:ClientSampling.p256_public_function{ClientSampling.realizes_p256 p256})
  (before initialized server:CS.connection_state) (draws:Sampling.samples Sampling.widths)
  (start:CS.handshake_start{CM.valid_start start})
  (material:B.bytes_of_len 128{CL.raw_slice material 0 32 <> SHB.serverHello_body_cst})
  : Lemma
      (requires Startup.selected before initialized draws /\
        initialized.cs_model.model_handshake.hs_start == Some start /\
        server.cs_model.model_handshake.hs_client_hello == Some (CM.client_hello_of_start start))
      (ensures ClientSampling.metadata_ready before.cs_model.model_config /\ CLH.successful_draws draws /\
        (let client,key = ClientSampling.offer_start x p256 before.cs_model.model_config draws in
         client == ClientSampling.start_inputs start /\
         Hellos.raw (public_inputs client key material) key (server_share x material) ==
           B.append (W.serialize_handshake (M.ClientHello (CM.client_hello_of_start start)))
             (W.serialize_handshake (M.ServerHello (Production.message server material)))))
  =
  ClientSampling.offer_actual x p256 before initialized draws start;
  let client,key = ClientSampling.offer_start x p256 before.cs_model.model_config draws in
  server_actual x client key server material
