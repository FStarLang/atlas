module TLS13.Crypto.RandomTrace

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module U8 = FStar.UInt8
module SZ = FStar.SizeT
module G = Pulse.Lib.GhostReference
module L = FStar.List.Tot
module C = TLS13.Crypto

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

fn random_bytes
  (#log:G.ref trace)
  (out:array U8.t)
  (out_len:SZ.t)
  requires G.pts_to log 'history ** pts_to out 'old **
    pure (B.length 'old == SZ.v out_len)
  returns ok:bool
  ensures exists* (bytes:B.bytes_of_len (SZ.v out_len)).
    pts_to out bytes **
    G.pts_to log (L.append (Ghost.reveal 'history) [recorded (SZ.v out_len) ok bytes])
{
  let ok = C.random_bytes out out_len;
  with bytes. assert (pts_to out bytes);
  G.write log (Ghost.hide (L.append (Ghost.reveal 'history) [recorded (SZ.v out_len) ok bytes]));
  ok
}
