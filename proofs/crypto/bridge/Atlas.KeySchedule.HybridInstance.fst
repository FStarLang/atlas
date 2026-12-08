module Atlas.KeySchedule.HybridInstance

(* The generic hybrid record of [TLS.HybridSODHRecord] instantiated for the
   deployed X25519MLKEM768 record [DH.pq_completion f]:
   - the codec is [HybridCodec.codec f];
   - the KEM is ML-KEM-768 read off the hybrid functions [f.kem]: decapsulation
     seeds are d||z (64 bytes), coins are m (32 bytes), and the KEM key is
     the 32-byte ML-KEM half of the hybrid secret (D2: [DH.client_key],
     [DH.server_key], computed at the fixed honest X25519 peer [DH.dummy f]);
   - the classical component is X25519 on normalised Core addresses (D1);
   - [mixed] is the constant [zeros 512] of [MultiDH.mismatched_constant];
   - [other] is the X25519-only record [DH.classical f].
   This module also gives the classical premises [classical_injective] and
   [classical_agreement] of the generic theorem. *)

open FStar.Real
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module HS = TLS13.Crypto.Hybrid.Spec
module L = FStar.List.Tot
module D = SSProve.Distribution
module S = TLS.Secrets
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module Entropy = Atlas.KeySchedule.Entropy
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module G = Atlas.KeySchedule.X25519CurveGuard
module W = Atlas.KeySchedule.X25519Wire
module Cof = Atlas.KeySchedule.X25519Cofactor
module DH = Atlas.KeySchedule.DH
module MDH = Atlas.KeySchedule.MultiDH
module HC = Atlas.KeySchedule.HybridCodec
module R = TLS.HybridSODHRecord
module I = TLS.HybridSODHG2Inv
module KG = TLS.KEMGames

#set-options "--fuel 0 --ifuel 1 --z3rlimit 10"

(* ---------------------------------------------------------------------- *)
(* The KEM.                                                                 *)

let client_of_kseed (ks:nat) : K.client_private = Seq.append (HC.dec 64 ks) (B.zeros 32)
let server_of_coins (c:nat) : K.server_private = Seq.append (HC.dec 32 c) (B.zeros 32)
let peer_of_ek (f:X.functions) (ek:nat) : K.client_share = Seq.append (HC.dec 1184 ek) (DH.dummy f)
let ct_share (f:X.functions) (ct:nat) : K.server_share = Seq.append (HC.dec 1088 ct) (DH.dummy f)

let enc64 (b:B.bytes_of_len 64) : nat = DH.encode_bytes b

let keygen : D.dist nat = D.map enc64 (Entropy.sample 64)
let coins : D.dist nat = D.map DH.encode (Entropy.sample 32)

let encapsulation_key (f:X.functions) (ks:nat) : nat =
  HC.enc (Seq.slice (f.X.kem.K.client_public (client_of_kseed ks)) 0 1184)

let encaps (f:X.functions) (ek c:nat) : nat & S.secret =
  match f.X.kem.K.respond (server_of_coins c) (peer_of_ek f ek) with
  | Some server -> HC.enc (Seq.slice server 0 1088), DH.server_key f f.X.kem (server_of_coins c) (peer_of_ek f ek)
  | None -> 0, S.zeros 256

let decaps (f:X.functions) (ks ct:nat) : S.secret =
  DH.client_key f f.X.kem (client_of_kseed ks) (ct_share f ct)

let kem (f:X.functions) : KG.kem = {
  KG.key_width = 256;
  KG.keygen = keygen;
  KG.encapsulation_key = encapsulation_key f;
  KG.coins = coins;
  KG.encaps = encaps f;
  KG.decaps = decaps f
}

(* ---------------------------------------------------------------------- *)
(* The classical component and the record.                                *)

let cpublic (f:X.functions) (s:nat) : nat = DH.encode (f.X.public (HC.dec 32 s))

let cshared (f:X.functions) (s p:nat) : S.secret =
  if HC.ok_cpub f p then DH.x_half f (HC.dec 32 s) (HC.dec 32 p) else []

let classical (f:X.functions) : R.classical = {
  R.csample = D.map DH.encode (Entropy.sample 32);
  R.cpublic = cpublic f;
  R.cshared = cshared f
}

let mixed (_ _:nat) : S.secret = S.zeros 512

let hybrid (f:X.functions) : R.hybrid = {
  R.codec = HC.codec f;
  R.kem = kem f;
  R.classical = classical f;
  R.mixed = mixed;
  R.other = DH.classical f
}

(* ---------------------------------------------------------------------- *)
(* The gate and the invariant on stored exponents.                         *)

(* An initiator share's ML-KEM key is valid (FIPS 203 modulus check):
   [respond] succeeds, which by [K.realizes] does not depend on the
   server's private key. *)
let ek_ok (f:X.functions) (x:nat) : bool =
  Some? (f.X.kem.K.respond (B.zeros 64) (HC.dec 1216 x))

let gen_ok (f:X.functions) (g:nat) : bool =
  g = DH.group_id || g = DH.hybrid_client_group ||
  (DH.responder_group f g && ek_ok f (g - DH.hybrid_base))

let comb_ok (f:X.functions) (x y:nat) : bool =
  not ((DH.pq_completion f).TLS.Core.group x <> (DH.pq_completion f).TLS.Core.group y &&
       (R.record (hybrid f)).TLS.Core.group x = (R.record (hybrid f)).TLS.Core.group y)

let gate (f:X.functions) : TLS.HybridTransfer.gate = {
  TLS.HybridTransfer.gen_ok = gen_ok f;
  TLS.HybridTransfer.comb_ok = comb_ok f
}

let honest_response (f:X.functions) (x e:nat) : prop =
  let x0 = DH.initiator_of x in
  DH.initiator_ok f x0 /\
  (match f.X.kem.K.respond (HC.dec 64 e) (HC.dec 1216 x0) with
   | Some server -> x == DH.response_encode (HC.dec 1216 x0) server
   | None -> False)

(* A stored (share, exponent) pair is honestly generated. *)
let good (f:X.functions) (x e:nat) : prop =
  (HC.width e == 32 /\ x == DH.encode (f.X.public (HC.dec 32 e))) \/
  (HC.width e == 96 /\ x == HC.enc (f.X.kem.K.client_public (HC.dec 96 e))) \/
  (HC.width e == 64 /\ honest_response f x e)

(* ---------------------------------------------------------------------- *)
(* KEM facts.                                                               *)

let slice_append (#n #m:nat) (a:B.bytes_of_len n) (b:B.bytes_of_len m)
  : Lemma (Seq.slice (Seq.append a b) 0 n == a /\ Seq.slice (Seq.append a b) n (n+m) == b)
  = HC.slice_append a b

let realized (f:X.functions{X.realizes f}) : Lemma (MDH.realized f f.X.kem) = ()

(* The ML-KEM half of the responder's secret depends only on the ek and m. *)
let server_key_spec (f:X.functions{X.realizes f}) (sk:K.server_private) (client:K.client_share)
  : Lemma (DH.server_key f f.X.kem sk client ==
      (if HS.mlkem768_ek_valid (Seq.slice client 0 1184)
       then E.encode (HS.mlkem768_encaps_ss (Seq.slice client 0 1184) (HS.server_m sk))
       else S.zeros 256))
  = let ek : B.bytes_of_len 1184 = Seq.slice client 0 1184 in
    let peer : K.client_share = Seq.append ek (DH.dummy f) in
    slice_append #1184 #32 ek (DH.dummy f);
    X.accepts f (HS.server_x sk) Cof.seed;
    assert (HS.share_mlkem peer 1184 == ek);
    assert (HS.share_x25519 peer 1184 == DH.dummy f);
    let key = HS.mlkem768_encaps_ss ek (HS.server_m sk) in
    match f.X.shared (HS.server_x sk) (DH.dummy f) with
    | Some x -> slice_append #32 #32 key x
    | None -> ()

let respond_spec (f:X.functions{X.realizes f}) (sk:K.server_private) (client:K.client_share)
  : Lemma (f.X.kem.K.respond sk client ==
      (if HS.mlkem768_ek_valid (Seq.slice client 0 1184)
       then Some (Seq.append (HS.mlkem768_encaps_ct (Seq.slice client 0 1184) (HS.server_m sk))
                             (C.x25519_public_from_private (HS.server_x sk)))
       else None))
  = ()

let ek_ok_spec (f:X.functions{X.realizes f}) (x:nat)
  : Lemma (ek_ok f x == HS.mlkem768_ek_valid (Seq.slice (HC.dec 1216 x) 0 1184))
  = respond_spec f (B.zeros 64) (HC.dec 1216 x)

let client_key_spec (f:X.functions{X.realizes f}) (sk:K.client_private) (server:K.server_share)
  : Lemma (DH.client_key f f.X.kem sk server ==
      E.encode (HS.mlkem768_decaps (HS.mlkem768_keygen_dk (HS.client_d sk) (HS.client_z sk))
        (Seq.slice server 0 1088)))
  = MDH.client_halves f f.X.kem sk server

(* ---------------------------------------------------------------------- *)
(* Classical facts.                                                         *)

let cpublic_ok (f:X.functions{X.realizes f}) (r:nat)
  : Lemma (HC.ok_cpub f (cpublic f r) /\ HC.dec 32 (cpublic f r) == f.X.public (HC.dec 32 r))
  = HC.roundtrip (f.X.public (HC.dec 32 r));
    MDH.honest_normalized f (HC.dec 32 r)

let agreement (f:X.functions{X.realizes f}) : Lemma (I.classical_agreement (classical f)) =
  introduce forall (s r:nat). cshared f s (cpublic f r) == cshared f r (cpublic f s)
  with (cpublic_ok f r; cpublic_ok f s; X.agrees f (HC.dec 32 s) (HC.dec 32 r))

(* Curve/twist separation for normalised addresses.

   [Cof.address f v = Some v] says v is the coset representative X25519
   itself computes.  A normalised v that is not [G.classified] (its
   canonical u-coordinate is not that of a point on Curve25519) is the
   u-coordinate of a point on the quadratic twist.  The Montgomery ladder
   maps twist u-coordinates to twist u-coordinates, and an honest public
   f.public r is a curve u-coordinate; the u-coordinates shared by the curve
   and its twist are only 0, which X25519 rejects ([None]).  Hence the two
   shared values below always differ.  This is a true mathematical fact about
   Curve25519 (curve and twist u-coordinates are disjoint except 0) that is not
   yet proved in the repository; the classified case is
   [X25519Cofactor.exact]. *)
let x25519_address_injective (f:X.functions) : prop =
  forall (sk r:C.x25519_private) (v:C.x25519_public).
    ~(G.classified v) /\ Cof.address f v == Some v ==>
    ~(f.X.shared sk v == f.X.shared sk (f.X.public r))

let encode_injective (a b:B.bytes_of_len 32)
  : Lemma (requires E.encode a == E.encode b) (ensures a == b)
  = E.decode_encode a; E.decode_encode b

#push-options "--z3rlimit 20"
let x_half_injective (f:X.functions{X.realizes f}) (sk r:C.x25519_private) (v:C.x25519_public)
  : Lemma (requires G.scalar_blind /\ x25519_address_injective f /\ DH.normalized f v /\
        DH.x_half f sk v == DH.x_half f sk (f.X.public r))
      (ensures v == f.X.public r)
  = let p = f.X.public r in
    X.accepts f sk r;
    assert (Some? (f.X.shared Cof.seed v));
    assert (Some? (C.x25519_shared Cof.seed v) == Some? (C.x25519_shared sk v));
    let Some xv = f.X.shared sk v in
    let Some xp = f.X.shared sk p in
    encode_injective xv xp;
    W.generated r;
    G.generated_class r p;
    Cof.generated f r;
    FStar.Classical.move_requires (Cof.exact f sk v) p
#pop-options

let injective_at (f:X.functions{X.realizes f}) (s r p':nat)
  : Lemma (requires G.scalar_blind /\ x25519_address_injective f /\
        cshared f s (cpublic f r) == cshared f s p')
      (ensures p' == cpublic f r)
  = cpublic_ok f r;
    let sk = HC.dec 32 s in
    let rr = HC.dec 32 r in
    if HC.ok_cpub f p' then begin
      x_half_injective f sk rr (HC.dec 32 p');
      HC.enc_dec 32 p'
    end else
      (match f.X.shared sk (f.X.public rr) with
       | Some x -> assert_norm (L.length #bool [] == 0)
       | None -> assert_norm (L.length #bool [] == 0))

let injective (f:X.functions{X.realizes f})
  : Lemma (requires G.scalar_blind /\ x25519_address_injective f)
      (ensures R.classical_injective (classical f))
  = introduce forall (s r p':nat). cshared f s (cpublic f r) == cshared f s p' ==> p' == cpublic f r
    with FStar.Classical.move_requires (injective_at f s r) p'
