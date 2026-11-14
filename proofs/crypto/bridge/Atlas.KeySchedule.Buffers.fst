module Atlas.KeySchedule.Buffers

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module KS = TLS13.KeySchedule
module U8 = FStar.UInt8
module P = TLS.Crypto
module R = Atlas.KeySchedule.Primitives
module D = Atlas.KeySchedule.Derivations
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finished
module V = Pulse.Lib.Vec
module IM = TLS13.Impl.Messages
module Ser = TLS13.Impl.Serializer.Handshake
module K = TLS13.Keys
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module Sem = TLS13.Wire.Semantics
module Seq = FStar.Seq

// Verification harness: calls the actual implementation through its contracts.
noextract
fn no_psk
  (limit:nat)
  (#p:erased P.primitives)
  (#m:erased D.material)
  (#shared_bytes:erased C.secret)
  (#hello:erased B.bytes)
  (#finished:erased B.bytes)
  (shared:array U8.t)
  (hello_hash:array U8.t)
  (finished_hash:array U8.t)
  (early:array U8.t)
  (handshake:array U8.t)
  (master:array U8.t)
  (client_handshake:array U8.t)
  (server_handshake:array U8.t)
  (client_application:array U8.t)
  (server_application:array U8.t)
  requires
    pts_to shared shared_bytes **
    pts_to hello_hash (C.sha256 (Ghost.reveal hello)) **
    pts_to finished_hash (C.sha256 (Ghost.reveal finished)) **
    pts_to early 'e ** pts_to handshake 'h ** pts_to master 'a **
    pts_to client_handshake 'ch ** pts_to server_handshake 'sh **
    pts_to client_application 'ca ** pts_to server_application 'sa **
    pure (
      R.agrees limit (Ghost.reveal p) /\
      B.length (Ghost.reveal hello) <= limit /\ B.length (Ghost.reveal finished) <= limit /\
      Ghost.reveal m == D.no_psk (Ghost.reveal p) (E.encode (Ghost.reveal shared_bytes))
        (E.from_bytes (Ghost.reveal hello)) (E.from_bytes (Ghost.reveal finished)) /\
      B.length 'e == 32 /\ B.length 'h == 32 /\ B.length 'a == 32 /\
      B.length 'ch == 32 /\ B.length 'sh == 32 /\ B.length 'ca == 32 /\ B.length 'sa == 32)
  ensures
    pts_to shared shared_bytes **
    pts_to hello_hash (C.sha256 (Ghost.reveal hello)) **
    pts_to finished_hash (C.sha256 (Ghost.reveal finished)) **
    pts_to early (E.decode (Ghost.reveal m).early) **
    pts_to handshake (E.decode (Ghost.reveal m).handshake) **
    pts_to master (E.decode (Ghost.reveal m).master) **
    pts_to client_handshake (E.decode (Ghost.reveal m).client_handshake) **
    pts_to server_handshake (E.decode (Ghost.reveal m).server_handshake) **
    pts_to client_application (E.decode (Ghost.reveal m).client_application) **
    pts_to server_application (E.decode (Ghost.reveal m).server_application)
{
  D.decoded_correspondence limit (Ghost.reveal p) (Ghost.reveal shared_bytes)
    (Ghost.reveal hello) (Ghost.reveal finished) (Ghost.reveal m);
  KS.early_secret_empty early;
  KS.handshake_secret early shared 32sz handshake;
  KS.master_secret handshake master;
  KS.client_handshake_traffic_secret handshake hello_hash client_handshake;
  KS.server_handshake_traffic_secret handshake hello_hash server_handshake;
  KS.client_application_traffic_secret master finished_hash client_application;
  KS.server_application_traffic_secret master finished_hash server_application;
}

noextract
fn finished
  (limit:nat)
  (#f:erased F.builder)
  (#before:erased B.bytes)
  (#key:erased (SSProve.Word.word 256))
  (base:array U8.t)
  (hash:array U8.t)
  (verify:V.vec U8.t)
  (wire:array U8.t)
  requires
    pts_to base (E.decode (Ghost.reveal key)) **
    pts_to hash (C.sha256 (Ghost.reveal before)) **
    V.pts_to verify 'old_verify **
    pts_to wire 'old_wire **
    pure (F.realizes limit (Ghost.reveal f) /\
      B.length (Ghost.reveal before) <= limit /\
      V.is_full_vec verify /\ V.length verify == 32 /\
      B.length 'old_verify == 32 /\ B.length 'old_wire == 36)
  ensures exists* wire_bytes.
    pts_to base (E.decode (Ghost.reveal key)) **
    pts_to hash (C.sha256 (Ghost.reveal before)) **
    V.pts_to verify
      (K.finished_verify_data (E.decode (Ghost.reveal key)) (C.sha256 (Ghost.reveal before))) **
    pts_to wire wire_bytes **
    pure (B.length wire_bytes == 36 /\
      B.append (Ghost.reveal before) wire_bytes ==
        F.result (Ghost.reveal f) (Ghost.reveal before) (Ghost.reveal key))
{
  V.to_array_pts_to verify;
  KS.finished_verify_data base hash (V.vec_to_array verify);
  V.to_vec_pts_to verify;
  let lfin : IM.finished = { IM.finished_verify_data = verify };
  let fin : erased TLS13.Wire.Generated.Finished.finished = Ghost.hide
    (K.finished_verify_data (E.decode (Ghost.reveal key)) (C.sha256 (Ghost.reveal before)));
  rewrite (V.pts_to verify (Ghost.reveal fin))
    as (V.pts_to lfin.IM.finished_verify_data (Ghost.reveal fin));
  fold (IM.is_valid_finished lfin (Ghost.reveal fin));
  let _written = Ser.serialize_finished_handshake_poc #fin lfin wire 36sz;
  with wire_bytes. assert (pts_to wire wire_bytes);
  unfold (IM.is_valid_finished lfin (Ghost.reveal fin));
  with verify_bytes. assert (V.pts_to lfin.IM.finished_verify_data verify_bytes);
  rewrite (V.pts_to lfin.IM.finished_verify_data verify_bytes)
    as (V.pts_to verify verify_bytes);
  Seq.lemma_eq_elim verify_bytes (Sem.finished_verify_data (Ghost.reveal fin));
  Seq.lemma_eq_elim wire_bytes (W.serialize_handshake (M.Finished (Ghost.reveal fin)));
  F.serialized_correspondence limit (Ghost.reveal f) (Ghost.reveal before) (Ghost.reveal key) wire_bytes;
  assert (pure (B.append (Ghost.reveal before) wire_bytes ==
    F.result (Ghost.reveal f) (Ghost.reveal before) (Ghost.reveal key)));
}
