module Atlas.KeySchedule.ClientSignature

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CL = TLS13.ConnectionLog
module CV = TLS13.Impl.Client.CertificateVerify
module IM = TLS13.Impl.Messages
module T = TLS13.Types
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module SZ = FStar.SizeT
module U8 = FStar.UInt8
module U16 = FStar.UInt16

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let guard st = ()

let concrete key_limit input_limit signature_limit =
  F.tabulate3 key_limit input_limit signature_limit
    (fun key input signature ->
      C.verify_signature T.Ecdsa_secp256r1_sha256 (E.to_bytes key) (E.to_bytes input) (E.to_bytes signature))
    false

let correspondence key_limit input_limit signature_limit verify key input signature =
  E.bytes_inverse key;
  E.bytes_inverse input;
  E.bytes_inverse signature

noextract
fn verify
  (#key_limit:nat) (#input_limit:nat) (#signature_limit:nat)
  (#f:erased verifier)
  (certificate:array U8.t) (certificate_len:SZ.t) (scheme:U16.t)
  (input:array U8.t) (input_len:SZ.t)
  (signature:array U8.t) (signature_len:SZ.t)
  requires pts_to certificate 'certificate_bytes ** pts_to input 'input_bytes **
    pts_to signature 'signature_bytes **
    pure (realizes key_limit input_limit signature_limit f /\
      SZ.v certificate_len <= B.length 'certificate_bytes /\ SZ.v certificate_len <= key_limit /\
      SZ.v input_len <= B.length 'input_bytes /\ SZ.v input_len <= input_limit /\
      SZ.v signature_len <= B.length 'signature_bytes /\ SZ.v signature_len <= signature_limit /\
      IM.signature_scheme_matches scheme T.Ecdsa_secp256r1_sha256 /\
      C.credential_signature_scheme (CL.raw_slice 'certificate_bytes 0 (SZ.v certificate_len)) ==
        T.Ecdsa_secp256r1_sha256)
  returns ok:bool
  ensures pts_to certificate 'certificate_bytes ** pts_to input 'input_bytes **
    pts_to signature 'signature_bytes **
    pure (ok == (Ghost.reveal f)
      (E.from_bytes (CL.raw_slice 'certificate_bytes 0 (SZ.v certificate_len)))
      (E.from_bytes (CL.raw_slice 'input_bytes 0 (SZ.v input_len)))
      (E.from_bytes (CL.raw_slice 'signature_bytes 0 (SZ.v signature_len))))
{
  let ok = CV.verify_peer_signature certificate certificate_len scheme
    (Ghost.hide T.Ecdsa_secp256r1_sha256) input input_len signature signature_len;
  correspondence key_limit input_limit signature_limit (Ghost.reveal f)
    (CL.raw_slice 'certificate_bytes 0 (SZ.v certificate_len))
    (CL.raw_slice 'input_bytes 0 (SZ.v input_len))
    (CL.raw_slice 'signature_bytes 0 (SZ.v signature_len));
  ok
}
