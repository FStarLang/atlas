module Atlas.KeySchedule.Signing

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo
open FStar.Real

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module P = TLS13.Crypto.P256Signing
module T = TLS13.Types
module O = TLS13.Impl.ServerCredentials
module RT = TLS13.Crypto.RandomTrace
module R = Atlas.KeySchedule.RandomTrace
module D = SSProve.Distribution
module GR = Pulse.Lib.GhostReference
module L = FStar.List.Tot
module SZ = FStar.SizeT
module U8 = FStar.UInt8
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module Entropy = Atlas.KeySchedule.Entropy
module Seq = FStar.Seq
module CL = TLS13.ConnectionLog
module CS = TLS13.Spec.StateMachine
module GCV = TLS13.Wire.Generated.CertificateVerify
module SigTrace = TLS13.Impl.Server.SignatureTrace
module LT = TLS13.Impl.Server.LocalTrace
module S = TLS13.Impl.Server
module SA = TLS13.Impl.Server.Auth
module Tr = TLS13.Transcript
module CVR = TLS13.Wire.Spec.Reveal.CertificateVerify
module ID = FStar.IndefiniteDescription

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

let concrete chain secret =
  let table = F.tabulate2 130 32
    (fun message nonce -> P.sign chain secret (E.to_bytes message) (E.to_bytes nonce))
    None in
  let f = { sign=(fun message nonce -> table (E.from_bytes message) (E.from_bytes nonce)) } in
  let law (message:message) (nonce:nonce)
    : Lemma (f.sign message nonce == P.sign chain secret message nonce) =
    E.bytes_inverse message;
    E.bytes_inverse nonce in
  FStar.Classical.forall_intro (fun message -> FStar.Classical.forall_intro (law message));
  f

let execution_refines chain secret f message capacity result draws =
  if capacity < 72 then ()
  else match draws with
    | [event] -> (match event.RT.value with | None -> () | Some _ -> ())
    | _ -> ()

private let input_length (before:CS.connection_state)
  : Lemma (B.length (SA.signing_input before) == 130) =
  let hash = Tr.hash before.CS.cs_model.CS.model_handshake.CS.hs_transcript in
  CVR.lemma_serialize_server_certificate_verify_input_bytes hash;
  CVR.lemma_serialize_server_certificate_verify_input_reveal hash

private let successful_nonce (identity secret input signature:B.bytes) (draws:RT.trace)
  : Lemma
      (requires P.execution identity secret input 4096 (Some signature) draws)
      (ensures exists (randomness:nonce).
        draws == [{ RT.width=32; RT.value=Some randomness }] /\
        P.sign identity secret input randomness == Some signature)
=
  match draws with
  | [event] -> (match event.RT.value with | None -> () | Some _ -> ())
  | _ -> ()

private let origin_refines (identity secret:B.bytes) (f:functions)
  (after:CS.connection_state) (cv:GCV.certificateVerify) (draws:RT.trace)
  (origin:SigTrace.origin)
  : Lemma
      (requires C.credential_signature_scheme identity == T.Ecdsa_secp256r1_sha256 /\
        realizes identity secret f /\ SigTrace.establishes identity secret after draws origin /\
        after.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify == Some cv)
      (ensures stored_execution f after cv draws)
=
  let step = origin.SigTrace.operation in
  let input = SA.signing_input step.LT.before in
  assert (S.local_transition_draws step.LT.before step.LT.after identity secret
    step.LT.kind step.LT.response step.LT.entropy);
  assert (exists (len:SZ.t) (output:B.bytes).
    O.signing_execution identity secret input 4096 output (Some len) step.LT.entropy /\
    SA.signing_state step.LT.before step.LT.after identity output (Some len));
  let len = ID.indefinite_description_ghost SZ.t
    (fun len -> exists (output:B.bytes).
      O.signing_execution identity secret input 4096 output (Some len) step.LT.entropy /\
      SA.signing_state step.LT.before step.LT.after identity output (Some len)) in
  let output = ID.indefinite_description_ghost B.bytes
    (fun output ->
      O.signing_execution identity secret input 4096 output (Some len) step.LT.entropy /\
      SA.signing_state step.LT.before step.LT.after identity output (Some len)) in
  assert (step.LT.after.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify == Some cv);
  assert (cv.GCV.algorithm == C.credential_signature_scheme identity /\
    cv.GCV.signature == CL.raw_slice output 0 (SZ.v len) /\
    step.LT.after.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input ==
      Some input);
  input_length step.LT.before;
  successful_nonce identity secret input cv.GCV.signature step.LT.entropy;
  let randomness = ID.indefinite_description_ghost nonce
    (fun randomness ->
      step.LT.entropy == [{ RT.width=32; RT.value=Some randomness }] /\
      P.sign identity secret input randomness == Some cv.GCV.signature) in
  assert (f.sign input randomness == Some cv.GCV.signature);
  assert (draws == L.append origin.SigTrace.prefix
    ({ RT.width=32; RT.value=Some randomness } :: origin.SigTrace.suffix))

let stored_refines identity secret f before after cv draws =
  assert (SigTrace.recorded identity secret after draws);
  let origin = ID.indefinite_description_ghost SigTrace.origin
    (SigTrace.establishes identity secret after draws) in
  origin_refines identity secret f after cv draws origin

private let run_unfold (rng:R.source) (history:RT.trace) (f:functions)
  (message:message) (capacity:nat) (test:option B.bytes -> Tot real)
  : Lemma (D.expect (run rng history f message capacity) test ==
      D.expect (if capacity < 72 then D.Return None
        else D.map #(option (B.bytes_of_len 32)) #(option B.bytes)
          (evaluate f message capacity) (rng history 32)) test)
=
  assert (D.expect (run rng history f message capacity) test ==
      D.expect (if capacity < 72 then D.Return None
        else D.map #(option (B.bytes_of_len 32)) #(option B.bytes)
          (evaluate f message capacity) (rng history 32)) test)
    by (FStar.Tactics.trefl ())

let run_refines rng policy history f message capacity =
  if capacity < 72 then ()
  else (
    assert (D.equivalent (rng history 32) (R.ideal_source policy history 32));
    let law (test:option B.bytes -> Tot real)
      : Lemma (D.expect (run rng history f message capacity) test ==
        D.expect (run (R.ideal_source policy) history f message capacity) test) =
      let observe (sample:option nonce) : Tot real =
        test (evaluate f message capacity sample) in
      run_unfold rng history f message capacity test;
      run_unfold (R.ideal_source policy) history f message capacity test;
      D.expect_map_as #(option (B.bytes_of_len 32)) #(option B.bytes)
        (rng history 32) (evaluate f message capacity) test observe;
      D.expect_map_as #(option (B.bytes_of_len 32)) #(option B.bytes)
        (R.ideal_source policy history 32) (evaluate f message capacity) test observe;
      assert (D.expect (rng history 32) observe ==
        D.expect (R.ideal_source policy history 32) observe)
    in
    FStar.Classical.forall_intro law)

let run_normalized rng policy history f message capacity =
  run_refines rng policy history f message capacity;
  run_unfold (R.ideal_source policy) history f message capacity (fun _ -> 1.0R);
  if capacity < 72 then ()
  else (
    D.expect_map #(option (B.bytes_of_len 32)) #(option B.bytes) (R.ideal_source policy history 32)
      (evaluate f message capacity) (fun _ -> 1.0R);
    Entropy.attempt_normalized 32 (policy (RT.public_history history) 32))

noextract
fn sign
  (#log:GR.ref RT.trace)
  (#f:erased functions)
  (creds:O.server_credentials)
  (input:array U8.t)
  (signature:array U8.t)
  (capacity:SZ.t)
  requires O.is_server_credentials creds 'chain 'identity **
    GR.pts_to log 'history ** pts_to input 'message ** pts_to signature 'old **
    pure (B.length 'message == 130 /\ B.length 'old == SZ.v capacity /\
      C.credential_signature_scheme 'identity == T.Ecdsa_secp256r1_sha256 /\
      realizes 'identity (O.private_material creds) f)
  returns result:option SZ.t
  ensures exists* output draws.
    O.is_server_credentials creds 'chain 'identity **
    GR.pts_to log (L.append 'history draws) **
    pts_to input 'message ** pts_to signature output **
    pure (B.length 'message == 130 /\ B.length output == SZ.v capacity /\
      (forall len. result == Some len ==> SZ.v len <= SZ.v capacity) /\
      O.signing_draws result draws /\
      execution f 'message (SZ.v capacity) (O.observed_signature output result) draws)
{
  let result = O.sign_certificate_verify_traced #log creds input 130sz signature capacity;
  with output. assert (pts_to signature output);
  unfold (O.traced_signature log 'history 'identity (O.private_material creds)
    (CL.raw_slice 'message 0 130) (SZ.v capacity) output result);
  with draws. _;
  Seq.lemma_eq_intro (Seq.slice 'message 0 130) 'message;
  execution_refines 'identity (O.private_material creds) f 'message (SZ.v capacity)
    (O.observed_signature output result) draws;
  result
}
