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
