module TLS13.Crypto.RandomTrace

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module U8 = FStar.UInt8
module SZ = FStar.SizeT
module G = Pulse.Lib.GhostReference
module L = FStar.List.Tot

type event = {
  width:nat;
  value:option (B.bytes_of_len width)
}

type trace = list event

let public_history (history:trace) : list (nat & bool) =
  L.map (fun event -> event.width, Some? event.value) history

let recorded (width:nat) (ok:bool) (bytes:B.bytes_of_len width) : event =
  {width; value=if ok then Some bytes else None}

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
