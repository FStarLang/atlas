module Atlas.KeySchedule.ActiveFlightEncoding

module CS = TLS13.Spec.StateMachine
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Corr = TLS13.Spec.StateMachine.Correspondence
module Cert = TLS13.Wire.Generated.Certificate
module B = TLS13.Bytes
module G = TLS13.Wire.Generated.Handshake

val raw (m:G.handshake) : GTot B.bytes
val wire (ms:list G.handshake) : GTot B.bytes
val wire_nil : unit -> Lemma (wire [] == B.empty)
val wire_cons (h:G.handshake) (tl:list G.handshake) : Lemma (wire (h::tl) == B.append (raw h) (wire tl))
val parse_head (h:G.handshake) (tail:B.bytes) : Lemma
  (LowParse.Spec.parse G.handshake_parser (B.append (raw h) tail) == Some (h,B.length (raw h)))

val hello_agreement (x y:CS.handshake_state) : Lemma
  (requires Some? (Corr.transcript_checkpoint_bytes Id.TH_SH x) /\
    Corr.transcript_checkpoint_bytes Id.TH_SH x == Corr.transcript_checkpoint_bytes Id.TH_SH y)
  (ensures x.hs_client_hello == y.hs_client_hello /\ x.hs_server_hello == y.hs_server_hello /\
    CS.negotiated_aead_alg x == CS.negotiated_aead_alg y)

val cv_frames (h:CS.handshake_state) (t sf:B.bytes)
  (cv:TLS13.Wire.Generated.CertificateVerify.certificateVerify)
  : Lemma (requires Corr.transcript_checkpoint_bytes Id.TH_before_CV h == Some t /\
    Corr.transcript_checkpoint_bytes Id.TH_before_SF h == Some sf /\ h.hs_certificate_verify == Some cv)
    (ensures exists frames. FStar.List.Tot.length frames <= 4 /\
      (forall m. FStar.List.Tot.memP m frames ==> not (G.Body_certificate_verify? m)) /\
      t == wire frames /\ sf == B.append t (raw (G.Body_certificate_verify cv)))

val agrees (x y:CS.handshake_state) : Lemma (requires
  Some? (Corr.transcript_checkpoint_bytes Id.TH_before_SF x) /\
  Corr.transcript_checkpoint_bytes Id.TH_before_SF x == Corr.transcript_checkpoint_bytes Id.TH_before_SF y /\
  (match y.hs_certificate with | Some c -> Cert.certificate_bytesize c <= 16777215 | None -> False))
  (ensures x.hs_client_hello == y.hs_client_hello /\ x.hs_server_hello == y.hs_server_hello /\
    x.hs_encrypted_extensions == y.hs_encrypted_extensions /\ x.hs_certificate == y.hs_certificate /\
    x.hs_certificate_verify == y.hs_certificate_verify)
