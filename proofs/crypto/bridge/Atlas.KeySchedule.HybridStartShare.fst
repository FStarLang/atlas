module Atlas.KeySchedule.HybridStartShare

(* Driver-side correspondence for the X25519MLKEM768 offer, independent of
   how the bridge threads the offer: the implementation's hybrid key shares
   and secrets ([TLS13.Crypto.Kex.Spec] at [KexX25519MLKEM768]) are the
   public shares and Combine results of the Core record [DH.pq_completion f]
   (equally [DH.completion f]), and the 96-byte startup draw is Core's
   [sample_exponent 28], i.e. independent ML-KEM (64) and X25519 (32) seeds. *)

open FStar.Real
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module KX = TLS13.Crypto.Kex.Spec
module H = TLS13.Crypto.Hybrid.Spec
module Core = TLS.Core
module S = TLS.Secrets
module D = SSProve.Distribution
module E = Atlas.KeySchedule.Encoding
module Entropy = Atlas.KeySchedule.Entropy
module Split = Atlas.KeySchedule.EntropySplit
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module DH = Atlas.KeySchedule.DH
module MDH = Atlas.KeySchedule.MultiDH
module L = FStar.List.Tot

#set-options "--fuel 0 --ifuel 0 --z3rlimit 10"

let record (f:X.functions) (pq:bool) : Core.dh = DH.record f f.X.kem pq

(* Core public share of the hybrid initiator = the ClientHello share. *)
let client_share (f:X.functions{X.realizes f}) (pq:bool) (s:B.bytes_of_len 96)
  : Lemma (let d = record f pq in
           let share = d.Core.public_share DH.hybrid_client_group (DH.encode_bytes s) in
           share == DH.encode_bytes (KX.kex_client_public C.KexX25519MLKEM768 s) /\
           d.Core.origin share == DH.hybrid_client_group)
  = MDH.client_generate f f.X.kem pq s

(* Core public share of the responder group 30+client = client ++ the
   ServerHello share, or 0 when the implementation rejects the client share. *)
let server_share (f:X.functions{X.realizes f}) (pq:bool) (s:B.bytes_of_len 64)
  (client:K.client_share)
  : Lemma (requires DH.initiator_ok f (DH.encode_bytes client))
          (ensures (let d = record f pq in
            let g = DH.hybrid_base + DH.encode_bytes client in
            let share = d.Core.public_share g (DH.encode_bytes s) in
            match KX.kex_server_share C.KexX25519MLKEM768 s client with
            | Some server -> share == DH.response_encode client server /\
                d.Core.origin share == g /\ d.Core.group share == g
            | None -> share == 0 /\ d.Core.origin share <> g))
  = MDH.server_generate f f.X.kem pq s client

(* Honest initiators are in their own Core group (the X25519 half of an
   honestly generated share is normalised). *)
let honest_initiator_ok (f:X.functions{X.realizes f}) (s:B.bytes_of_len 96)
  : Lemma (DH.initiator_ok f (DH.encode_bytes (KX.kex_client_public C.KexX25519MLKEM768 s)))
  = let d = record f true in
    MDH.client_generate f f.X.kem true s;
    assert (d.Core.origin (DH.encode_bytes (KX.kex_client_public C.KexX25519MLKEM768 s)) ==
      DH.hybrid_client_group)

let halves (w:B.bytes) : S.secret =
  if B.length w = 64 then L.append (E.encode (Seq.slice w 0 32)) (E.encode (Seq.slice w 32 64))
  else S.zeros 512

(* Client Combine on the ServerHello share = the implementation's secret,
   split K || X and encoded half by half (D2). *)
let client_combine (f:X.functions{X.realizes f}) (pq:bool) (s:B.bytes_of_len 96)
  (client:K.client_share) (server:K.server_share)
  : Lemma (match KX.kex_client_shared C.KexX25519MLKEM768 s server with
           | Some w -> (record f pq).Core.shared (DH.encode_bytes s) (DH.response_encode client server)
                         == halves w
           | None -> True)
  = MDH.client_combine f f.X.kem pq s client server;
    MDH.client_halves f f.X.kem s server

let server_combine (f:X.functions{X.realizes f}) (pq:bool) (s:B.bytes_of_len 64)
  (client:K.client_share)
  : Lemma (match KX.kex_server_shared C.KexX25519MLKEM768 s client with
           | Some w -> (record f pq).Core.shared (DH.encode_bytes s) (DH.encode_bytes client)
                         == halves w
           | None -> True)
  = MDH.server_combine f f.X.kem pq s client;
    MDH.server_halves f f.X.kem s client

(* The 96-byte startup draw is Core's hybrid initiator exponent, and it is
   an independent ML-KEM seed (d||z) and X25519 scalar. *)
let initiator_exponent (f:X.functions) (pq:bool) (test:nat -> Tot real)
  : Lemma (D.expect ((record f pq).Core.sample_exponent DH.hybrid_client_group) test ==
           D.expect (Entropy.independent 64 32)
             (fun pair -> test (DH.encode_bytes (Split.join #64 #32 pair))))
  = D.expect_map (Entropy.sample 96) (fun (b:B.bytes_of_len 96) -> DH.encode_bytes b) test;
    Split.hybrid_initiator_seed (fun b -> test (DH.encode_bytes b))
