module TLS13.Impl.X509.Validate

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module CL = TLS13.ConnectionLog
module IM = TLS13.Impl.Messages
module L = FStar.List.Tot
module PK = TLS13.Impl.X509.PublicKey
module SZ = FStar.SizeT
module U8 = FStar.UInt8
module XS = TLS13.X509.Spec

let accepted (hostname:B.bytes) (t:nat) (anchors:B.bytes) (chain:list B.bytes) : prop =
  Cons? chain /\
  XS.validate_chain hostname ({ XS.seconds_since_epoch = t }) ({ XS.anchors = anchors }) chain ==
  Some ({ XS.validated_hostname = hostname;
          XS.leaf_public_key = L.hd chain;
          XS.permitted_signature_schemes = [] })

val validate_into_checked (hostname:B.bytes) (t:nat) (anchors:B.bytes)
  (chain:list B.bytes) (output_length:nat)
  : GTot (ok:bool{ok ==> accepted hostname t anchors chain /\ B.length (L.hd chain) == output_length})

fn validate_into
  (st:array U8.t) (st_len:SZ.t) (offsets lens:array SZ.t) (count:SZ.t)
  (a:array U8.t) (alen:SZ.t)
  (h:array U8.t) (hlen:SZ.t)
  (t:SZ.t)
  (out:array U8.t) (out_len:SZ.t)
  (#chain:erased (list B.bytes))
  requires pts_to st 'sb ** pts_to offsets 'ofs ** pts_to lens 'ls ** pts_to a 'ab **
           pts_to h 'hb ** pts_to out 'old **
           pure (IM.certificate_chain_matches 'sb (SZ.v st_len) 'ofs 'ls (SZ.v count) chain /\
                 SZ.v st_len <= SZ.v PK.max_certificate_len /\
                 SZ.v alen <= B.length 'ab /\
                 SZ.v hlen <= B.length 'hb /\ SZ.v hlen <= SZ.v PK.max_certificate_len /\
                 B.length 'old == SZ.v out_len)
  returns ok:bool
  ensures exists* ob.
          pts_to st 'sb ** pts_to offsets 'ofs ** pts_to lens 'ls ** pts_to a 'ab **
          pts_to h 'hb ** pts_to out ob **
          pure (B.length ob == SZ.v out_len /\
                ok == validate_into_checked (CL.raw_slice 'hb 0 (SZ.v hlen))
                  (SZ.v t) (CL.raw_slice 'ab 0 (SZ.v alen)) chain (SZ.v out_len) /\
                (ok ==> Cons? chain /\ ob == L.hd chain /\
                  accepted (CL.raw_slice 'hb 0 (SZ.v hlen)) (SZ.v t)
                    (CL.raw_slice 'ab 0 (SZ.v alen)) chain))
