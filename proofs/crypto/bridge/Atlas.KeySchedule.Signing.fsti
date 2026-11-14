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
module CS = TLS13.Spec.StateMachine
module GCV = TLS13.Wire.Generated.CertificateVerify
module SigTrace = TLS13.Impl.Server.SignatureTrace

type message = B.bytes_of_len 130
type nonce = B.bytes_of_len 32

noeq type functions = {
  sign: message -> nonce -> option B.bytes
}

let realizes (chain secret:B.bytes) (f:functions) : prop =
  forall message nonce. f.sign message nonce == P.sign chain secret message nonce

val concrete (chain secret:B.bytes) : GTot (f:functions{realizes chain secret f})

let evaluate (f:functions) (message:message) (capacity:nat) (sample:option nonce)
  : option B.bytes =
  if capacity < 72 then None
  else match sample with
    | None -> None
    | Some nonce -> f.sign message nonce

let execution (f:functions) (message:message) (capacity:nat)
  (result:option B.bytes) (draws:RT.trace) : prop =
  if capacity < 72 then draws == [] /\ result == None
  else match draws with
    | [event] ->
      event.RT.width == 32 /\
      (match event.RT.value with
       | None -> result == None
       | Some nonce -> result == f.sign message nonce)
    | _ -> False

val execution_refines (chain secret:B.bytes) (f:functions)
  (message:message) (capacity:nat) (result:option B.bytes) (draws:RT.trace)
  : Lemma
      (requires realizes chain secret f /\
        P.execution chain secret message capacity result draws)
      (ensures execution f message capacity result draws)

let stored_execution (f:functions) (after:CS.connection_state)
  (cv:GCV.certificateVerify) (draws:RT.trace) : prop =
  cv.GCV.algorithm == T.Ecdsa_secp256r1_sha256 /\
  exists (input:message) (randomness:nonce) (prefix suffix:RT.trace).
    after.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input ==
      Some input /\
    f.sign input randomness == Some cv.GCV.signature /\
    draws == L.append prefix ({ RT.width=32; RT.value=Some randomness } :: suffix)

val stored_refines (identity secret:B.bytes) (f:functions)
  (before after:CS.connection_state) (cv:GCV.certificateVerify) (draws:RT.trace)
  : Lemma
      (requires C.credential_signature_scheme identity == T.Ecdsa_secp256r1_sha256 /\
        realizes identity secret f /\ SigTrace.source identity secret before after draws /\
        before.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify == None /\
        after.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify == Some cv)
      (ensures stored_execution f after cv draws)

let run (rng:R.source) (history:RT.trace) (f:functions)
  (message:message) (capacity:nat) : D.dist (option B.bytes) =
  if capacity < 72 then D.Return None
  else D.map #(option (B.bytes_of_len 32)) #(option B.bytes)
    (evaluate f message capacity) (rng history 32)

val run_refines (rng:R.source) (policy:R.failure_policy)
  (history:RT.trace) (f:functions) (message:message) (capacity:nat)
  : Lemma
      (requires R.per_call rng policy)
      (ensures D.equivalent (run rng history f message capacity)
        (run (R.ideal_source policy) history f message capacity))

val run_normalized (rng:R.source) (policy:R.failure_policy)
  (history:RT.trace) (f:functions) (message:message) (capacity:nat)
  : Lemma
      (requires R.per_call rng policy)
      (ensures D.mass (run rng history f message capacity) == 1.0R)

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
