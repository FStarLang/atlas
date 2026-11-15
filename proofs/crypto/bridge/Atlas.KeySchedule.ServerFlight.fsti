module Atlas.KeySchedule.ServerFlight

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module Bounds = TLS13.Impl.ConnectionState.Bounds
module Send = TLS13.Impl.Server.Send
module Auth = TLS13.Impl.Server.Auth
module Handshake = TLS13.Handshake.Spec
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module T = TLS13.Types
module CV = TLS13.Wire.Generated.CertificateVerify
module R = TLS13.Wire.Spec.Reveal.CertificateVerify
module S = Atlas.KeySchedule.Signing
module RT = TLS13.Crypto.RandomTrace
module E = Atlas.KeySchedule.Encoding
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type chain = bytes:B.bytes{
  1 <= B.length bytes /\ B.length bytes <= Bounds.max_server_certificate_chain_len}
type signature = bytes:B.bytes{8 <= B.length bytes /\ B.length bytes <= 72}

let unsigned (certificate_chain:chain) : GTot B.bytes =
  B.append (W.serialize_handshake (M.EncryptedExtensions []))
    (W.serialize_handshake (M.Certificate (Send.mk_cert_witness certificate_chain)))

let signing_input (certificate_chain:chain) (hello:B.bytes) : GTot S.message =
  let digest = C.sha256 (B.append hello (unsigned certificate_chain)) in
  R.lemma_serialize_server_certificate_verify_input_bytes digest;
  W.lemma_serialize_server_certificate_verify_input_len32 digest;
  Handshake.certificate_verify_input digest

let certificate_verify (bytes:signature) : CV.certificateVerify = {
  CV.algorithm = T.Ecdsa_secp256r1_sha256;
  CV.signature = bytes
}

let suffix (certificate_chain:chain) (bytes:signature) : GTot B.bytes =
  B.append (unsigned certificate_chain)
    (W.serialize_handshake (M.CertificateVerify (certificate_verify bytes)))

let evaluate (certificate_chain:chain) (signer:S.functions) (capacity:nat)
  (sample:option S.nonce) (hello:B.bytes) : GTot (option B.bytes) =
  match S.evaluate signer (signing_input certificate_chain hello) capacity sample with
  | None -> None
  | Some bytes ->
    if 8 <= B.length bytes && B.length bytes <= 72
    then Some (suffix certificate_chain bytes)
    else None

let suffix_bound : nat = 27 + Bounds.max_server_certificate_chain_len + 72

type builder = TLS.Types.bytes -> option (bytes:TLS.Types.bytes{L.length bytes <= suffix_bound})

let output (f:builder) (hello:TLS.Types.bytes) : option B.bytes =
  match f hello with | None -> None | Some bytes -> Some (E.to_bytes bytes)

let realizes (certificate_chain:chain) (signer:S.functions) (capacity:nat)
  (sample:option S.nonce) (f:builder) : prop =
  forall hello. L.length hello <= 16762 ==>
    output f hello == evaluate certificate_chain signer capacity sample (E.to_bytes hello)

val length (certificate_chain:chain) (bytes:signature)
  : Lemma (B.length (suffix certificate_chain bytes) ==
    27 + B.length certificate_chain + B.length bytes)

val concrete (certificate_chain:chain) (signer:S.functions) (capacity:nat)
  (sample:option S.nonce)
  : GTot (f:builder{realizes certificate_chain signer capacity sample f})

val unsigned_state (certificate_chain:chain) (hello:B.bytes)
  (before after_extensions after_certificate:CS.connection_state)
  (extensions_wire certificate_wire:B.bytes)
  : Lemma
      (requires before.cs_model.model_handshake.hs_transcript == hello /\
        after_extensions == CM.sent_encrypted_extensions_state before [] extensions_wire /\
        after_certificate == CM.sent_certificate_state after_extensions
          (Send.mk_cert_witness certificate_chain) certificate_wire)
      (ensures
        after_certificate.cs_model.model_handshake.hs_transcript ==
          B.append hello (unsigned certificate_chain) /\
        Auth.signing_input after_certificate == signing_input certificate_chain hello)

val signed_state (certificate_chain:chain) (identity secret:B.bytes)
  (signer:S.functions{S.realizes identity secret signer}) (capacity:nat{72 <= capacity})
  (hello:B.bytes) (nonce:S.nonce) (input:S.message)
  (before signed sent:CS.connection_state) (cv:CV.certificateVerify) (wire:B.bytes)
  : Lemma
      (requires
        before.cs_model.model_handshake.hs_transcript ==
          B.append hello (unsigned certificate_chain) /\
        signed == CM.signed_certificate_verify_state before cv /\
        signed.cs_model.model_handshake.hs_buffers.hb_certificate_verify_input == Some input /\
        cv.CV.algorithm == T.Ecdsa_secp256r1_sha256 /\
        signer.S.sign input nonce == Some cv.CV.signature /\
        sent == CM.sent_certificate_verify_state signed cv wire)
      (ensures exists (bytes:signature).
        cv == certificate_verify bytes /\
        evaluate certificate_chain signer capacity (Some nonce) hello ==
          Some (suffix certificate_chain bytes) /\
        sent.cs_model.model_handshake.hs_transcript ==
          B.append hello (suffix certificate_chain bytes))

val recorded (certificate_chain:chain) (identity secret:B.bytes)
  (signer:S.functions{S.realizes identity secret signer}) (capacity:nat{72 <= capacity})
  (hello:B.bytes) (before signed sent:CS.connection_state)
  (cv:CV.certificateVerify) (wire:B.bytes) (draws:RT.trace)
  : Lemma
      (requires
        before.cs_model.model_handshake.hs_transcript ==
          B.append hello (unsigned certificate_chain) /\
        signed == CM.signed_certificate_verify_state before cv /\
        S.stored_execution signer signed cv draws /\
        sent == CM.sent_certificate_verify_state signed cv wire)
      (ensures exists (bytes:signature) (nonce:S.nonce) (prefix rest:RT.trace).
        cv == certificate_verify bytes /\
        draws == L.append prefix ({RT.width=32; RT.value=Some nonce} :: rest) /\
        evaluate certificate_chain signer capacity (Some nonce) hello ==
          Some (suffix certificate_chain bytes) /\
        sent.cs_model.model_handshake.hs_transcript ==
          B.append hello (suffix certificate_chain bytes))
