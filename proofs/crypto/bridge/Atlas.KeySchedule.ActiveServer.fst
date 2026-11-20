module Atlas.KeySchedule.ActiveServer

module G = Atlas.KeySchedule.ActiveAgreement
module A = Atlas.KeySchedule.ActivePrefix
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module S = Atlas.KeySchedule.Signing
module X = Atlas.KeySchedule.SelectedX25519
module Keys = Atlas.KeySchedule.Reachable
module Reach = TLS13.Spec.StateMachine.Reachability
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module RT = TLS13.Crypto.RandomTrace
module Trace = TLS13.Impl.Server.SignatureTrace
module CV = TLS13.Wire.Generated.CertificateVerify
module Fin = TLS13.Wire.Generated.Finished
module T = TLS13.Types
module M = TLS13.Messages
module K = TLS13.Keys

let local_receipt (s:G.local) (st:CS.connection_state) (sel:CS.server_handshake_selection) : prop =
  Reach.connection_state_consistent st /\ G.local_hellos s.messages /\
  X.server_snapshot st sel s.messages.ch s.messages.sh s.seed s.shared

let legitimate (s:G.local) (st:CS.connection_state) (sel:CS.server_handshake_selection)
  : Lemma (requires local_receipt s st sel) (ensures G.server s) =
  X.server st sel s.messages.ch s.messages.sh s.seed s.messages.server_public s.messages.client_public s.shared

let signed (leaf secret:B.bytes) (f:S.functions) (s:G.local)
  (before after:CS.connection_state) (sel:CS.server_handshake_selection)
  (cv:CV.certificateVerify) (draws:RT.trace)
  : Lemma (requires local_receipt s before sel /\ S.realizes leaf secret f /\
      C.credential_signature_scheme leaf == T.Ecdsa_secp256r1_sha256 /\
      before.cs_model.model_control == CS.ControlHandshaking CS.HsServerEncryptedFlightSent /\
      before.cs_model.model_handshake.hs_transcript == G.prefix s.messages /\
      before.cs_model.model_handshake.hs_certificate_verify == None /\
      CS.step_local_event before.cs_model (CS.LocalSignCertificateVerify cv) == Some after.cs_model /\
      Trace.source leaf secret before after draws)
    (ensures G.server s /\ cv.CV.algorithm == T.Ecdsa_secp256r1_sha256 /\
      (exists (nonce:S.nonce) (pre post:RT.trace).
        draws == FStar.List.Tot.append pre ({RT.width=32; RT.value=Some nonce}::post) /\
        f.sign (A.input_spec (G.prefix s.messages)) nonce == Some (cv.CV.signature <: B.bytes))) =
  legitimate s before sel;
  S.stored_refines leaf secret f before after cv draws;
  assert (after.cs_model.model_handshake.hs_buffers.hb_certificate_verify_input ==
    Some (A.input_spec (G.prefix s.messages) <: B.bytes))

let produced (s:G.local) (before after:CS.connection_state) (sel:CS.server_handshake_selection)
  (delta:CS.connection_delta) (fin:Fin.finished)
  : Lemma (requires local_receipt s before sel /\
      before.cs_model.model_control == CS.ControlHandshaking CS.HsServerEncryptedFlightSent /\
      before.cs_model.model_handshake.hs_transcript == G.pre_finished s.messages /\
      Corr.transcript_checkpoint_bytes Id.TH_SH before.cs_model.model_handshake == Some (G.hellos s.messages) /\
      delta.delta_event == CS.ConnNetworkEvent {CL.message_direction=CL.Sent; CL.message_value=M.TlsHandshake (M.Finished fin)} /\
      CS.legal_connection_delta before delta after)
    (ensures G.server s /\ fin == G.tag s /\
      after.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent /\
      after.cs_model.model_handshake.hs_transcript == G.finished s.messages fin) =
  legitimate s before sel;
  match before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic with
  | None -> false_elim ()
  | Some traffic ->
    Keys.server_handshake_material before s.shared (G.hellos s.messages) traffic;
    FStar.Seq.lemma_eq_elim fin (G.tag s)
