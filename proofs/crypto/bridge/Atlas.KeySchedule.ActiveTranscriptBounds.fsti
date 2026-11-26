module Atlas.KeySchedule.ActiveTranscriptBounds

module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module J = Atlas.KeySchedule.ActiveClientJournal
module SJ = Atlas.KeySchedule.ActiveServerJournal
module N = Atlas.KeySchedule.ActiveHandshake
module S = Atlas.KeySchedule.Signing
module H = TLS13.Impl.Server.HandshakeTrace

let frame = 16777219
let limit = 6 * frame

val checkpoint (hs:CS.handshake_state) (cp:Id.transcript_checkpoint{
    cp == Id.TH_before_CV \/ cp == Id.TH_before_SF \/ cp == Id.TH_SF})
  : Lemma (match TLS13.Spec.StateMachine.Correspondence.transcript_checkpoint_bytes cp hs with
    | None -> True | Some t -> B.length t <= limit)

val client (st:CS.connection_state{J.exact st}) (idx:nat) (m:CS.connection_model)
  : Lemma (requires J.journal st == Some (st.cs_model,Some (idx,m)))
    (ensures B.length m.model_handshake.hs_transcript <= limit)

val signing (c:N.credential{SJ.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (step:H.step{H.valid c.identity c.scalar step}) (a:N.signing_attempt)
  : Lemma (requires FStar.List.Tot.memP a (SJ.signing_attempts (SJ.quantum c f step)))
    (ensures B.length a.transcript <= limit)
