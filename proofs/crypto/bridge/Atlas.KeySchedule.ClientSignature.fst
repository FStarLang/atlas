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
module HT = TLS13.Impl.Client.HandshakeTrace
module AT = TLS13.Impl.Client.ActionTrace
module HL = TLS13.Impl.Handle.Local
module Client = TLS13.Impl.Client
module CT = TLS13.Impl.Client.Types
module Seq = FStar.Seq
module CPI = Common.ProtocolImplementation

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

private let empty_output (network:B.bytes) (written requested:SZ.t)
  : Lemma
      (requires requested == 0sz /\ SZ.v written <= SZ.v requested)
      (ensures CPI.output_prefix network written == B.empty)
  =
  assert_norm (SZ.v 0sz == 0);
  Seq.lemma_len_slice network 0 0;
  Seq.lemma_eq_intro (CPI.output_prefix network written) B.empty

let selected key_limit input_limit signature_limit f key input signature step =
  reveal_opaque (`%AT.signature_checked) AT.signature_checked;
  correspondence key_limit input_limit signature_limit f key input signature;
  match step.HT.action with
  | HT.Local result network _ ->
    assert (result.ready_local_action.next_local_ready);
    assert (Client.local_action_enabled step.before (B.length network) 0 CT.LocalVerifyCertificateSignature);
    if result.ready_local_processed then (
      assert (HL.signature_ready step.before);
      assert (result.ready_local_resp.status == CT.StepOk);
      empty_output network result.ready_local_written result.ready_local_resp.network_out_len;
      Seq.append_empty_r step.before.cs_wire_log.raw_sent
    )
  | _ -> false_elim ()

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
