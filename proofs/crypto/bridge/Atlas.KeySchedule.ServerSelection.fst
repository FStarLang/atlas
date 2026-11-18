module Atlas.KeySchedule.ServerSelection

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CR = TLS13.Impl.ConnectionState.Repr
module Q = TLS13.Impl.ConnectionState.Queries
module T = TLS13.Types
module Sem = TLS13.Wire.Semantics
module Client = Atlas.KeySchedule.ClientHello
module ClientSampling = Atlas.KeySchedule.ClientHelloSampling
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

private let rec schemes_match (schemes:list T.signature_scheme) (scheme:T.signature_scheme)
  : Lemma (ensures L.mem scheme schemes <==> CS.signature_scheme_offered schemes scheme)
      (decreases schemes)
  =
  match schemes with
  | [] -> ()
  | _::rest -> schemes_match rest scheme

let ready (scheme:T.signature_scheme) (input:Client.public_inputs) (key:C.x25519_public) : bool =
  let hello = Client.message input key in
  let suites = Sem.clientHello_cipher_suites hello in
  (CM.cipher_suite_offered_b suites T.TLS_CHACHA20_POLY1305_SHA256 ||
   CM.cipher_suite_offered_b suites T.TLS_AES_128_GCM_SHA256) &&
  (match Sem.clientHello_sig_algs hello with
   | None -> false
   | Some schemes -> L.mem scheme schemes)

let receive (scheme:T.signature_scheme)
  (reached:Client.public_inputs -> C.x25519_public -> bool) : ClientSampling.receive =
  fun input key -> if reached input key then Some (ready scheme input key) else None

let actual (config:CS.server_config)
  (scheme:T.signature_scheme{scheme == C.credential_signature_scheme config.server_credential_identity})
  (input:Client.public_inputs) (key:C.x25519_public) (before:CS.connection_state)
  : Lemma
      (requires before.cs_model.model_config.config_role == CS.ServerEndpoint /\
        before.cs_model.model_config.config_server == Some config /\
        before.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\
        CR.server_selection_absent before.cs_model.model_handshake /\
        before.cs_model.model_handshake.hs_keys.ks_shared_secret == None /\
        before.cs_model.model_handshake.hs_client_hello == Some (Client.message input key))
      (ensures ready scheme input key <==> Q.server_parameters_ready before)
  =
  let hello = Client.message input key in
  let suites = Sem.clientHello_cipher_suites hello in
  CM.lemma_cipher_suite_offered_b suites T.TLS_CHACHA20_POLY1305_SHA256;
  CM.lemma_cipher_suite_offered_b suites T.TLS_AES_128_GCM_SHA256;
  match Sem.clientHello_sig_algs hello with
  | None -> ()
  | Some schemes -> schemes_match schemes scheme

private let received_frame (config:CS.connection_config{config.config_role == CS.ServerEndpoint})
  (input:Client.public_inputs) (key:C.x25519_public) (raw:B.bytes)
  : Lemma (
      let before = CM.received_client_hello_state (CM.started_server_state (CS.initial config))
        (Client.message input key) raw in
      before.cs_model.model_config == config /\
      before.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\
      CR.server_selection_absent before.cs_model.model_handshake /\
      before.cs_model.model_handshake.hs_keys.ks_shared_secret == None /\
      before.cs_model.model_handshake.hs_client_hello == Some (Client.message input key))
  = ()

let received (config:CS.connection_config{
    config.config_role == CS.ServerEndpoint /\ Some? config.config_server})
  (scheme:T.signature_scheme{
    scheme == C.credential_signature_scheme (Some?.v config.config_server).server_credential_identity})
  (input:Client.public_inputs) (key:C.x25519_public) (raw:B.bytes)
  : Lemma (
      ready scheme input key <==> Q.server_parameters_ready
        (CM.received_client_hello_state (CM.started_server_state (CS.initial config))
          (Client.message input key) raw))
  =
  received_frame config input key raw;
  actual (Some?.v config.config_server) scheme input key
    (CM.received_client_hello_state (CM.started_server_state (CS.initial config))
      (Client.message input key) raw)
