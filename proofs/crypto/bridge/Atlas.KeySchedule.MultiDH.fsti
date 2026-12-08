module Atlas.KeySchedule.MultiDH

(* Facts about the multi-group Core record [DH.record] (X25519 and
   X25519MLKEM768); see [Atlas.KeySchedule.DH] for its design. *)

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module Core = TLS.Core
module S = TLS.Secrets
module D = SSProve.Distribution
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module Entropy = Atlas.KeySchedule.Entropy
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module DH = Atlas.KeySchedule.DH
module L = FStar.List.Tot

let hybrid_client_group : nat = DH.hybrid_client_group
let hybrid_base : nat = DH.hybrid_base
let width = DH.width
let encode = DH.encode_bytes
let decode_n = DH.decode_n
let response_encode = DH.response_encode
let initiator_of = DH.initiator_of
let responder_part = DH.responder_part
let normalized = DH.normalized
let initiator_ok = DH.initiator_ok
let responder_ok = DH.responder_ok
let group = DH.group
let origin = DH.origin
let hybrid_group = DH.hybrid_group
let responder_group = DH.responder_group
let sample_exponent = DH.sample_exponent
let public_share = DH.public_share
let client_secret = DH.client_secret
let server_secret = DH.server_secret
let shared = DH.multi_shared
let paired = DH.paired
let trusted = DH.trusted
let record = DH.record

(* Both component functions realize the specification. *)
let realized (f:X.functions) (k:K.functions) : prop = X.realizes f /\ K.realizes k

val encode_roundtrip (bytes:B.bytes)
  : Lemma (width (encode bytes) == B.length bytes /\ decode_n (B.length bytes) (encode bytes) == bytes)

val response_roundtrip (client:K.client_share) (server:K.server_share)
  : Lemma (width (response_encode client server) == 2336 /\
      initiator_of (response_encode client server) == encode client /\
      responder_part (response_encode client server) == server)

(* X25519 behaves exactly as in the X25519-only record [DH.classical]. *)
val x25519_unchanged (f:X.functions) (k:K.functions) (pq:bool) (public seed peer:nat)
  : Lemma
      ((width public == 32 ==>
         (record f k pq).group public == (DH.classical f).group public /\
         (record f k pq).origin public == (DH.classical f).origin public) /\
       (record f k pq).sample_exponent DH.group_id == (DH.classical f).sample_exponent DH.group_id /\
       (record f k pq).public_share DH.group_id seed == (DH.classical f).public_share DH.group_id seed /\
       (width seed == 32 ==> (record f k pq).shared seed peer == (DH.classical f).shared seed peer))

(* D1: honest X25519 halves are in normal form. *)
val honest_normalized (f:X.functions{X.realizes f}) (sk:C.x25519_private)
  : Lemma (normalized f (f.public sk))

val client_generate (f:X.functions) (k:K.functions) (pq:bool) (sk:K.client_private)
  : Lemma
      (requires realized f k)
      (ensures
       (let d = record f k pq in
       let share = d.public_share hybrid_client_group (encode sk) in
       share == encode (k.client_public sk) /\
       d.origin share == hybrid_client_group /\
       d.group share == hybrid_base + share))

val server_generate (f:X.functions) (k:K.functions) (pq:bool) (sk:K.server_private) (client:K.client_share)
  : Lemma
      (requires realized f k /\ initiator_ok f (encode client))
      (ensures
       (let d = record f k pq in
       let g = hybrid_base + encode client in
       let share = d.public_share g (encode sk) in
       match k.respond sk client with
       | Some server ->
         share == response_encode client server /\ d.origin share == g /\ d.group share == g
       | None -> share == 0 /\ d.origin share <> g))

(* D1: a hybrid share with a non-normalised X25519 half is in group 0. *)
val unnormalized_rejected (f:X.functions) (k:K.functions) (pq:bool) (public:nat)
  : Lemma
      (requires width public <> 32 /\ not (initiator_ok f public) /\ not (responder_ok f public))
      (ensures (record f k pq).group public == 0 /\ (record f k pq).origin public == 0)

val client_combine (f:X.functions) (k:K.functions) (pq:bool) (sk:K.client_private)
  (client:K.client_share) (server:K.server_share)
  : Lemma ((record f k pq).shared (encode sk) (response_encode client server) ==
      client_secret f k sk server)

val server_combine (f:X.functions) (k:K.functions) (pq:bool) (sk:K.server_private) (client:K.client_share)
  : Lemma ((record f k pq).shared (encode sk) (encode client) == server_secret f k sk client)

(* D2: each half of the combined secret is the corresponding half of the
   specification's secret whenever the latter is defined; the KEM half does
   not depend on the X25519 outcome. *)
val client_halves (f:X.functions) (k:K.functions) (sk:K.client_private) (server:K.server_share)
  : Lemma
      (requires realized f k)
      (ensures
        DH.client_key f k sk server ==
          E.encode (TLS13.Crypto.Hybrid.Spec.mlkem768_decaps
            (TLS13.Crypto.Hybrid.Spec.mlkem768_keygen_dk
              (TLS13.Crypto.Hybrid.Spec.client_d sk) (TLS13.Crypto.Hybrid.Spec.client_z sk))
            (Seq.slice server 0 1088)) /\
        (match k.client_shared sk server with
         | None -> True
         | Some ss -> client_secret f k sk server ==
             L.append (E.encode (Seq.slice ss 0 32)) (E.encode (Seq.slice ss 32 64))))

val server_halves (f:X.functions) (k:K.functions) (sk:K.server_private) (client:K.client_share)
  : Lemma
      (requires realized f k)
      (ensures
        (match k.server_shared sk client with
         | None -> True
         | Some ss -> server_secret f k sk client ==
             L.append (E.encode (Seq.slice ss 0 32)) (E.encode (Seq.slice ss 32 64))))

val honest_agreement (f:X.functions) (k:K.functions) (pq:bool)
  (client:K.client_private) (server:K.server_private)
  : Lemma
      (requires realized f k /\ TLS13.Crypto.Hybrid.Spec.mlkem768_correct_coins
        (TLS13.Crypto.Hybrid.Spec.client_d client) (TLS13.Crypto.Hybrid.Spec.client_z client)
        (TLS13.Crypto.Hybrid.Spec.server_m server))
      (ensures
        (match k.respond server (k.client_public client) with
         | None -> False
         | Some response ->
           (record f k pq).shared (encode client) (response_encode (k.client_public client) response) ==
           (record f k pq).shared (encode server) (encode (k.client_public client))))

(* An honest generated KEM pair is trusted in both analyses. *)
val pair_trusted (f:X.functions) (k:K.functions) (pq:bool) (sk:K.server_private) (client:K.client_share)
  (server:K.server_share)
  : Lemma
      (requires initiator_ok f (encode client) /\ normalized f (DH.server_x_part server))
      (ensures
       (let x = encode client in
       let y = response_encode client server in
       (record f k pq).trusted x y /\ (record f k pq).trusted y x))

(* Shares of one role never combine into an honest KEM key, and their
   (dishonest) combination is a constant independent of every KEM secret. *)
val same_role_untrusted (f:X.functions) (pq:bool) (x y:nat)
  : Lemma
      (requires group f x <> DH.group_id /\ origin f x == origin f y)
      (ensures not (trusted f pq x y))

val mismatched_constant (f:X.functions) (k:K.functions) (pq:bool) (seed peer:nat)
  : Lemma
      (requires (width seed == 96 \/ width seed == 64) /\ width peer <> 32 /\
        not (width seed = 96 && width peer = 2336) /\ not (width seed = 64 && width peer = 1216))
      (ensures (record f k pq).shared seed peer == S.zeros 512)
