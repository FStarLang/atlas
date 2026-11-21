module Atlas.KeySchedule.ActiveFlightEncoding

module CS = TLS13.Spec.StateMachine
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Corr = TLS13.Spec.StateMachine.Correspondence
module Cert = TLS13.Wire.Generated.Certificate

val agrees (x y:CS.handshake_state) : Lemma (requires
  Some? (Corr.transcript_checkpoint_bytes Id.TH_before_SF x) /\
  Corr.transcript_checkpoint_bytes Id.TH_before_SF x == Corr.transcript_checkpoint_bytes Id.TH_before_SF y /\
  (match y.hs_certificate with | Some c -> Cert.certificate_bytesize c <= 16777215 | None -> False))
  (ensures x.hs_client_hello == y.hs_client_hello /\ x.hs_server_hello == y.hs_server_hello /\
    x.hs_encrypted_extensions == y.hs_encrypted_extensions /\ x.hs_certificate == y.hs_certificate /\
    x.hs_certificate_verify == y.hs_certificate_verify)
