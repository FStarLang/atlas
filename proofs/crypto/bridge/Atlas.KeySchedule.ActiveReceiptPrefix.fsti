module Atlas.KeySchedule.ActiveReceiptPrefix

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module J = Atlas.KeySchedule.ActiveClientJournal
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Corr = TLS13.Spec.StateMachine.Correspondence

let prefix (x y:B.bytes) = exists tail. y == B.append x tail

val accepted (st:CS.connection_state) (i:nat) (m:CS.connection_model)
  (cp:Id.transcript_checkpoint{cp == Id.TH_before_CV \/ cp == Id.TH_before_SF}) (t:B.bytes)
  : Lemma (requires J.exact st /\ J.journal st == Some (st.cs_model,Some (i,m)) /\
      Corr.transcript_checkpoint_bytes cp m.model_handshake == Some t)
    (ensures prefix t st.cs_model.model_handshake.hs_transcript)
