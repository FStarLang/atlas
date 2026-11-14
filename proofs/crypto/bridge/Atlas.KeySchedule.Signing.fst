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
