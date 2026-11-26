module Atlas.KeySchedule.ActiveTranscriptBounds

friend TLS13.Wire.Spec
module W = TLS13.Wire.Spec
module G = TLS13.Wire.Generated.Handshake
module Cert = TLS13.Wire.Generated.Certificate
module LP = LowParse.Spec
module M = TLS13.Messages
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module J = Atlas.KeySchedule.ActiveClientJournal
module N = Atlas.KeySchedule.ActiveHandshake
module SJ = Atlas.KeySchedule.ActiveServerJournal
module S = Atlas.KeySchedule.Signing
module H = TLS13.Impl.Server.HandshakeTrace
module L = FStar.List.Tot

private let generated (x:G.handshake) : Lemma (B.length (LP.serialize G.handshake_serializer x) <= frame) =
  LP.parse_serialize G.handshake_serializer x

let message (m:M.handshake_msg) : Lemma (B.length (W.serialize_handshake m) <= frame) =
  match m with
  | M.ClientHello ch -> generated (G.Body_client_hello ch)
  | M.ServerHello sh -> generated (G.Body_server_hello sh)
  | M.EncryptedExtensions ee -> generated (G.Body_encrypted_extensions ee)
  | M.Certificate c -> if Cert.certificate_bytesize c <= 16777215 then generated (G.Body_certificate c)
  | M.CertificateVerify cv -> generated (G.Body_certificate_verify cv)
  | M.Finished tag -> generated (G.Body_finished tag)
  | M.HelloRetryRequest -> ()

let checkpoint (hs:CS.handshake_state) (cp:Id.transcript_checkpoint{
    cp == Id.TH_before_CV \/ cp == Id.TH_before_SF \/ cp == Id.TH_SF})
  : Lemma (match Corr.transcript_checkpoint_bytes cp hs with
    | None -> True | Some t -> B.length t <= limit) =
  match hs.hs_client_hello,hs.hs_server_hello,hs.hs_encrypted_extensions,hs.hs_certificate with
  | Some ch,Some sh,Some ee,Some c ->
    message (M.ClientHello ch); message (M.ServerHello sh); message (M.EncryptedExtensions ee); message (M.Certificate c);
    (match hs.hs_certificate_verify with | None -> () | Some cv -> message (M.CertificateVerify cv);
      match hs.hs_server_finished with | None -> () | Some tag -> message (M.Finished tag))
  | _ -> ()

let client (st:CS.connection_state{J.exact st}) (idx:nat) (m:CS.connection_model)
  : Lemma (requires J.journal st == Some (st.cs_model,Some (idx,m)))
    (ensures B.length m.model_handshake.hs_transcript <= limit) =
  assert (J.witness st (idx,m));
  eliminate exists (past:CS.connection_state) suffix. TLS13.Spec.StateMachine.Reachability.connection_state_consistent past /\
    past.CS.cs_model == m /\ idx == L.length past.CS.cs_event_log /\ st.cs_event_log == L.append past.CS.cs_event_log suffix
  with (TLS13.ConnectionState.Lemmas.lemma_accepted_client_checkpoint past; checkpoint m.model_handshake Id.TH_SF)

let signing (c:N.credential{SJ.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (step:H.step{H.valid c.identity c.scalar step}) (a:N.signing_attempt)
  : Lemma (requires L.memP a (SJ.signing_attempts (SJ.quantum c f step)))
    (ensures B.length a.transcript <= limit) =
  SJ.attempts_exact a (SJ.quantum c f step);
  eliminate exists ds. L.memP (SJ.Attempt a.transcript a.result ds) (SJ.quantum c f step)
  with (Atlas.KeySchedule.ActiveSigningOrigin.signer c f step a.transcript a.result ds;
    checkpoint step.before.cs_model.model_handshake Id.TH_before_CV)
