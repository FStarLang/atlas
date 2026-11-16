module Atlas.KeySchedule.ServerFlight

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module Send = TLS13.Impl.Server.Send
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module CV = TLS13.Wire.Generated.CertificateVerify
module G = TLS13.Wire.Generated.Handshake
module EE = TLS13.Wire.Generated.EncryptedExtensions
module R = TLS13.Wire.Spec.Reveal.Handshake
module P = TLS13.Crypto.P256Signing
module S = Atlas.KeySchedule.Signing
module RT = TLS13.Crypto.RandomTrace
module T = TLS13.Types
module L = FStar.List.Tot
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module Seq = FStar.Seq
module Random = Atlas.KeySchedule.RandomTrace
module Entropy = Atlas.KeySchedule.Entropy
module D = SSProve.Distribution

open FStar.Real

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let unsigned_length certificate_chain =
  R.lemma_serialize_handshake_encrypted_extensions [];
  G.handshake_bytesize_eq (G.Body_encrypted_extensions []);
  EE.encryptedExtensions_bytesize_eqn [];
  EE.encryptedExtensions_list_bytesize_nil;
  Send.lemma_mk_cert_witness_bytesize certificate_chain

let length certificate_chain bytes =
  unsigned_length certificate_chain;
  Send.lemma_serialize_handshake_certificate_verify_len (certificate_verify bytes)

let concrete certificate_chain signer capacity sample =
  let body (hello:TLS.Types.bytes) : GTot (option (bytes:TLS.Types.bytes{
      FStar.List.Tot.length bytes <= suffix_bound})) =
    let input = signing_input certificate_chain (E.to_bytes hello) in
    match S.evaluate signer input capacity sample with
    | None -> None
    | Some bytes ->
      if 8 <= B.length bytes && B.length bytes <= 72 then (
        length certificate_chain bytes;
        Some (E.from_bytes (suffix certificate_chain bytes))
      ) else None in
  let f = F.tabulate 16762 body None in
  let law (hello:TLS.Types.bytes)
    : Lemma (FStar.List.Tot.length hello <= 16762 ==>
        output f hello == evaluate certificate_chain signer capacity sample (E.to_bytes hello)) =
    if FStar.List.Tot.length hello <= 16762 then
      match S.evaluate signer (signing_input certificate_chain (E.to_bytes hello)) capacity sample with
      | None -> ()
      | Some bytes ->
        if 8 <= B.length bytes && B.length bytes <= 72 then
          E.bytes_inverse (suffix certificate_chain bytes) in
  FStar.Classical.forall_intro law;
  f

let concrete_samples certificate_chain signer capacity =
  let failed = concrete certificate_chain signer capacity None in
  let table = F.tabulate 32
    (fun nonce ->
      if L.length nonce = 32 then
        concrete certificate_chain signer capacity (Some (E.to_bytes nonce))
      else (fun _ -> None))
    (fun _ -> None) in
  let f (sample:option S.nonce) : builder =
    match sample with
    | None -> failed
    | Some nonce -> table (E.from_bytes nonce) in
  let law (sample:option S.nonce)
    : Lemma (realizes certificate_chain signer capacity sample (f sample)) =
    match sample with
    | None -> ()
    | Some nonce -> E.bytes_inverse nonce in
  FStar.Classical.forall_intro law;
  f

let run_refines rng policy history capacity f hello =
  if capacity < 72 then ()
  else (
    assert (D.equivalent (rng history 32) (Random.ideal_source policy history 32));
    let law (test:outcome -> Tot real)
      : Lemma (D.expect (run rng history capacity f hello) test ==
          D.expect (run (Random.ideal_source policy) history capacity f hello) test) =
      let observe (sample:option S.nonce) : Tot real = test (f sample hello) in
      D.expect_map_as (rng history 32) (sample_result f hello) test observe;
      D.expect_map_as (Random.ideal_source policy history 32)
        (sample_result f hello) test observe;
      assert (D.expect (rng history 32) observe ==
        D.expect (Random.ideal_source policy history 32) observe) in
    FStar.Classical.forall_intro law)

let run_normalized rng policy history capacity f hello =
  run_refines rng policy history capacity f hello;
  if capacity < 72 then ()
  else (
    D.expect_map (Random.ideal_source policy history 32)
      (sample_result f hello) (fun _ -> 1.0R);
    Entropy.attempt_normalized 32 (policy (RT.public_history history) 32))

let unsigned_state certificate_chain hello before after_extensions after_certificate
    extensions_wire certificate_wire =
  Seq.append_assoc hello (W.serialize_handshake (M.EncryptedExtensions []))
    (W.serialize_handshake (M.Certificate (Send.mk_cert_witness certificate_chain)))

let signed_state certificate_chain identity secret signer capacity hello nonce input
    before signed sent cv wire =
  P.successful identity secret input nonce cv.CV.signature;
  let bytes : signature = cv.CV.signature in
  assert (cv == certificate_verify bytes);
  Seq.append_assoc hello (unsigned certificate_chain)
    (W.serialize_handshake (M.CertificateVerify cv));
  ()

let recorded certificate_chain identity secret signer capacity hello before signed sent cv wire draws =
  assert (cv.CV.algorithm == T.Ecdsa_secp256r1_sha256);
  eliminate exists (input:S.message) (nonce:S.nonce) (prefix rest:RT.trace).
    signed.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input ==
      Some input /\
    signer.S.sign input nonce == Some cv.CV.signature /\
    draws == L.append prefix ({RT.width=32; RT.value=Some nonce} :: rest)
  with (signed_state certificate_chain identity secret signer capacity hello nonce input
    before signed sent cv wire)
