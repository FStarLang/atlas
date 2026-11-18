module Atlas.KeySchedule.ClientSignature

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module Client = TLS13.Impl.Client
module CL = TLS13.ConnectionLog
module IM = TLS13.Impl.Messages
module T = TLS13.Types
module Input = Atlas.KeySchedule.ClientInput
module E = Atlas.KeySchedule.Encoding
module L = FStar.List.Tot
module SZ = FStar.SizeT
module U8 = FStar.UInt8
module U16 = FStar.UInt16
module HT = TLS13.Impl.Client.HandshakeTrace
module Sem = TLS13.Wire.Semantics
module X = TLS13.X509.Spec
module Receive = Atlas.KeySchedule.ClientReceive

let ready (state:Input.metadata) (already_verified:bool) : bool =
  state.Input.client &&
  state.Input.control = CS.ControlHandshaking CS.HsCertificateVerifyReceived &&
  state.Input.peer_validated && state.Input.certificate_verify_seen &&
  state.Input.verify_input_present && not already_verified

val guard (st:CS.connection_state)
  : Lemma
      (Client.local_action_enabled st 0 0 CT.LocalVerifyCertificateSignature <==>
        ready (Input.structural st) st.cs_model.model_handshake.hs_certificate_verify_verified)

type verifier = TLS.Types.bytes -> TLS.Types.bytes -> TLS.Types.bytes -> Tot bool

let realizes (key_limit input_limit signature_limit:nat) (verify:verifier) : prop =
  forall (key input signature:TLS.Types.bytes).
    L.length key <= key_limit /\ L.length input <= input_limit /\ L.length signature <= signature_limit ==>
      verify key input signature ==
        C.verify_signature T.Ecdsa_secp256r1_sha256 (E.to_bytes key) (E.to_bytes input) (E.to_bytes signature)

val concrete (key_limit input_limit signature_limit:nat)
  : GTot (verify:verifier{realizes key_limit input_limit signature_limit verify})

val correspondence (key_limit input_limit signature_limit:nat)
  (verify:verifier{realizes key_limit input_limit signature_limit verify})
  (key:B.bytes{B.length key <= key_limit}) (input:B.bytes{B.length input <= input_limit})
  (signature:B.bytes{B.length signature <= signature_limit})
  : Lemma
      (verify (E.from_bytes key) (E.from_bytes input) (E.from_bytes signature) ==
        C.verify_signature T.Ecdsa_secp256r1_sha256 key input signature)

let advance (before:Receive.state) (accepted:bool) : Receive.state =
  if accepted then
    {before with Receive.metadata={before.Receive.metadata with
      Input.control=CS.ControlHandshaking CS.HsCertificateVerifyVerified}}
  else before

val selected (key_limit input_limit signature_limit:nat)
  (f:verifier{realizes key_limit input_limit signature_limit f})
  (key:B.bytes{B.length key <= key_limit}) (input:B.bytes{B.length input <= input_limit})
  (signature:B.bytes{B.length signature <= signature_limit}) (step:HT.step)
  : Lemma
      (requires HT.valid step /\
        (match step.action with
         | HT.Local result _ _ ->
           result.ready_local_action.next_local_kind == CT.LocalVerifyCertificateSignature
         | _ -> False) /\
        (match step.before.cs_model.model_handshake.hs_validated_peer,
          step.before.cs_model.model_handshake.hs_certificate_verify,
          step.before.cs_model.model_handshake.hs_buffers.hb_certificate_verify_input with
         | Some peer, Some cv, Some bytes ->
           peer.X.leaf_public_key == key /\ bytes == input /\
           Sem.certificateVerify_signature_bytes cv == signature /\
           Sem.certificateVerify_scheme cv == T.Ecdsa_secp256r1_sha256 /\
           C.credential_signature_scheme key == T.Ecdsa_secp256r1_sha256
         | _ -> False))
      (ensures step.final_history == step.history /\
        HT.continuing step.action ==
          f (E.from_bytes key) (E.from_bytes input) (E.from_bytes signature) /\
        Receive.project step.after == advance (Receive.project step.before)
          (f (E.from_bytes key) (E.from_bytes input) (E.from_bytes signature)) /\
        HT.step_sent step.before.cs_wire_log.raw_sent step.action == step.before.cs_wire_log.raw_sent /\
        (match step.action with
         | HT.Local result _ _ ->
           result.ready_local_processed ==
             f (E.from_bytes key) (E.from_bytes input) (E.from_bytes signature) /\
           (not result.ready_local_processed ==>
             step.after == step.before /\ not (HT.continuing step.action))
         | _ -> False))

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
