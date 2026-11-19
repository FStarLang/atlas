module Atlas.KeySchedule.ClientFlightAuthentication

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module HT = TLS13.Impl.Client.HandshakeTrace
module RT = TLS13.Crypto.RandomTrace
module X = TLS13.X509.Spec
module T = TLS13.Types
module Flight = Atlas.KeySchedule.ClientFlight
module Server = Atlas.KeySchedule.ServerFlight
module Send = TLS13.Impl.Server.Send
module Stream = Atlas.KeySchedule.ClientFlightStream
module Finished = Atlas.KeySchedule.ClientFinished
module Auth = Atlas.KeySchedule.ClientAuthenticationInput
module Signature = Atlas.KeySchedule.ClientSignature
module Input = Atlas.KeySchedule.ClientInput
module ReceiveBounds = Atlas.KeySchedule.ClientReceiveBounds

let matches (flight:Flight.server_flight) (st:CS.connection_state) : GTot prop =
  let hs = st.cs_model.model_handshake in
  (match hs.hs_certificate with
   | None -> True | Some cert -> cert == Send.mk_cert_witness flight.certificate_chain) /\
  (match hs.hs_buffers.hb_certificate_leaf_der with
   | None -> True | Some leaf -> leaf == flight.certificate_chain) /\
  (match hs.hs_validated_peer with
   | None -> True | Some peer -> peer.X.leaf_public_key == flight.certificate_chain) /\
  (match hs.hs_certificate_verify with
   | None -> True | Some cv -> cv == Server.certificate_verify flight.signature) /\
  (match hs.hs_buffers.hb_certificate_verify_input with
   | None -> True | Some input -> input == Server.signing_input flight.certificate_chain flight.hello)

val fresh (flight:Flight.server_flight) (st:CS.connection_state)
  : Lemma
      (requires st.cs_model.model_handshake.hs_certificate == None /\
        st.cs_model.model_handshake.hs_buffers.hb_certificate_leaf_der == None /\
        st.cs_model.model_handshake.hs_validated_peer == None /\
        st.cs_model.model_handshake.hs_certificate_verify == None /\
        st.cs_model.model_handshake.hs_buffers.hb_certificate_verify_input == None)
      (ensures matches flight st)

val scope (flight:Flight.server_flight) (st:CS.connection_state)
  (key_limit input_limit signature_limit:nat)
  : Lemma
      (requires matches flight st /\
        B.length flight.certificate_chain <= key_limit /\ 130 <= input_limit /\ 72 <= signature_limit /\
        C.credential_signature_scheme flight.certificate_chain == T.Ecdsa_secp256r1_sha256 /\
        Signature.ready (Input.structural st) st.cs_model.model_handshake.hs_certificate_verify_verified)
      (ensures Auth.signature_scope key_limit input_limit signature_limit (Auth.project st))

val step (flight:Flight.server_flight) (s:HT.step)
  : Lemma
      (requires HT.valid s /\ Finished.receiving_step s /\
        CS.protected_handshake_buffer_empty s.before.cs_model /\
        Flight.transcript flight s.before /\ Flight.flight_network flight s /\ matches flight s.before)
      (ensures matches flight s.after)

val journal (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret) (initial:B.bytes)
  (before after:CS.connection_state) (history final_history:RT.trace) (steps:list HT.step)
  (key_limit input_limit signature_limit:nat)
  : Lemma
      (requires Stream.receiving_state flight alg traffic initial before /\ matches flight before /\
        B.length flight.certificate_chain <= key_limit /\ 130 <= input_limit /\ 72 <= signature_limit /\
        C.credential_signature_scheme flight.certificate_chain == T.Ecdsa_secp256r1_sha256 /\
        Stream.causal_reads flight alg traffic initial steps /\ HT.follows before after history final_history steps)
      (ensures ReceiveBounds.signatures key_limit input_limit signature_limit steps)
      (decreases steps)

val completion (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret) (initial:B.bytes)
  (before after:CS.connection_state) (history final_history:RT.trace) (steps:list HT.step)
  (fuel:nat) (last:TLS13.Impl.Client.Driver.State.driver_workflow_status)
  (key_limit input_limit signature_limit:nat)
  : Ghost CS.connection_state
      (requires Stream.receiving_state flight alg traffic initial before /\ matches flight before /\
        Finished.receiving_control before /\ before.cs_model.model_config.config_role == CS.ClientEndpoint /\
        before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        Finished.network_room steps /\
        B.length flight.certificate_chain <= key_limit /\ 130 <= input_limit /\ 72 <= signature_limit /\
        C.credential_signature_scheme flight.certificate_chain == T.Ecdsa_secp256r1_sha256 /\
        Stream.causal_reads flight alg traffic initial steps /\ HT.follows before after history final_history steps /\
        TLS13.Impl.Client.HandshakeTrace.Workflow.replay_status fuel after steps == Some last)
      (ensures (fun middle ->
        Atlas.KeySchedule.ClientReceiveJournal.scope ReceiveBounds.input_limit ReceiveBounds.transcript_limit
          key_limit input_limit signature_limit steps /\
        Finished.receiving_prefix_receipt before after history final_history steps middle /\
        (middle.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified ==>
          B.length middle.cs_model.model_handshake.hs_transcript <= ReceiveBounds.transcript_limit /\
          B.length middle.cs_model.model_handshake.hs_transcript + 36 <= TLS13.Impl.ConnectionState.Bounds.max_transcript_len)))
