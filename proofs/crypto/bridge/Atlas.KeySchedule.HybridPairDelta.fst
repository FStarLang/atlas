module Atlas.KeySchedule.HybridPairDelta

(* The δ coupling of an honest hybrid pair.

   The client derives its handshake secret from [DH.client_secret]
   (ML-KEM decapsulation of the server's ciphertext ++ X25519) and the server
   from [DH.server_secret] (the encapsulated key ++ X25519).  Core installs
   one secret per DH handle, so the bridge's real endpoints agree with the
   Core outputs on both sides exactly when the two secrets agree.  The
   X25519 halves always agree; the ML-KEM halves disagree exactly on the
   decapsulation-failure event of the bridge KEM [HybridInstance.kem f]
   ([pair_bad_fails]).  Averaged over the honest key and coins sampled by
   the driver (96 and 64 uniform bytes), the event has probability at most
   the average-case δ of the Core premise [delta_average (HybridInstance.kem f) δ]
   ([pair_bad_probability]).  [up_to_bad] is the coupling: two [0,1]
   observations that agree off the bad event differ in expectation by at
   most its probability. *)

open FStar.Real
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module HS = TLS13.Crypto.Hybrid.Spec
module L = FStar.List.Tot
module D = SSProve.Distribution
module S = TLS.Secrets
module E = Atlas.KeySchedule.Encoding
module Entropy = Atlas.KeySchedule.Entropy
module Split = Atlas.KeySchedule.EntropySplit
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module DH = Atlas.KeySchedule.DH
module MDH = Atlas.KeySchedule.MultiDH
module HC = Atlas.KeySchedule.HybridCodec
module HI = Atlas.KeySchedule.HybridInstance
module R = TLS.HybridSODHRecord
module KG = TLS.KEMGames
module CA = TLS.HybridSODHCCAAverage
module Seq = FStar.Seq

#set-options "--fuel 0 --ifuel 1 --z3rlimit 10"

(* The honest pair's secrets disagree. *)
let pair_bad (f:X.functions) (csk:K.client_private) (ssk:K.server_private) : bool =
  let client = f.X.kem.K.client_public csk in
  match f.X.kem.K.respond ssk client with
  | Some server -> DH.client_secret f f.X.kem csk server <> DH.server_secret f f.X.kem ssk client
  | None -> true

(* The KEM seed and coins the bridge KEM reads off the driver's draws. *)
let kseed_of (csk:K.client_private) : nat = HI.enc64 (Seq.slice csk 0 64)
let coins_of (ssk:K.server_private) : nat = DH.encode (Seq.slice ssk 0 32)

private let field_facts (csk:K.client_private) (ssk:K.server_private) : Lemma
  (let csk' = HI.client_of_kseed (kseed_of csk) in let ssk' = HI.server_of_coins (coins_of ssk) in
   HS.client_d csk' == HS.client_d csk /\ HS.client_z csk' == HS.client_z csk /\
   HS.server_m ssk' == HS.server_m ssk) =
  let a : B.bytes_of_len 64 = Seq.slice csk 0 64 in
  let m : B.bytes_of_len 32 = Seq.slice ssk 0 32 in
  HC.roundtrip a; HC.roundtrip m;
  assert (HC.dec 64 (kseed_of csk) == a);
  assert (HC.dec 32 (coins_of ssk) == m);
  HI.slice_append #64 #32 a (B.zeros 32);
  HI.slice_append #32 #32 m (B.zeros 32);
  assert (Seq.equal (Seq.slice (HI.client_of_kseed (kseed_of csk)) 0 32) (Seq.slice csk 0 32));
  assert (Seq.equal (Seq.slice (HI.client_of_kseed (kseed_of csk)) 32 64) (Seq.slice csk 32 64));
  assert (Seq.equal (Seq.slice (HI.server_of_coins (coins_of ssk)) 0 32) (Seq.slice ssk 0 32))

(* The honest client share: the ML-KEM ek of (d, z) and the X25519 public. *)
private let client_share_facts (f:X.functions{X.realizes f}) (csk:K.client_private) : Lemma
  (let cs = f.X.kem.K.client_public csk in
   Seq.slice cs 0 1184 == HS.mlkem768_keygen_ek (HS.client_d csk) (HS.client_z csk) /\
   DH.client_x_part cs == f.X.public (DH.client_private_x csk) /\
   HS.mlkem768_ek_valid (Seq.slice cs 0 1184)) =
  let ek = HS.mlkem768_keygen_ek (HS.client_d csk) (HS.client_z csk) in
  let cx = C.x25519_public_from_private (HS.client_x csk) in
  let cs = f.X.kem.K.client_public csk in
  assert (cs == Seq.append ek cx);
  assert (Seq.equal (Seq.slice (Seq.append ek cx) 0 1184) ek);
  assert (Seq.equal (Seq.slice (Seq.append ek cx) 1184 1216) cx);
  HS.lemma_mlkem768_keygen_ek_valid (HS.client_d csk) (HS.client_z csk)

private let append_cancel (a b c:S.secret) : Lemma
  (requires L.length a == L.length b) (ensures (L.append a c == L.append b c) <==> a == b) =
  FStar.Classical.move_requires (FStar.List.Tot.Properties.append_length_inv_head a c b) c

#push-options "--z3rlimit 20"
let pair_bad_fails (f:X.functions{X.realizes f}) (csk:K.client_private) (ssk:K.server_private)
  : Lemma (pair_bad f csk ssk == R.decaps_fails (HI.kem f) (kseed_of csk) (coins_of ssk))
  = let client = f.X.kem.K.client_public csk in
    let ks = kseed_of csk in let c = coins_of ssk in
    let csk' = HI.client_of_kseed ks in let ssk' = HI.server_of_coins c in
    field_facts csk ssk;
    client_share_facts f csk;
    client_share_facts f csk';
    let ek : B.bytes_of_len 1184 = Seq.slice client 0 1184 in
    assert (Seq.slice (f.X.kem.K.client_public csk') 0 1184 == ek);
    HC.roundtrip ek;
    assert (HC.dec 1184 (HI.encapsulation_key f ks) == ek);
    let peer = HI.peer_of_ek f (HI.encapsulation_key f ks) in
    HI.slice_append #1184 #32 ek (DH.dummy f);
    assert (Seq.equal (Seq.slice peer 0 1184) ek);
    HI.respond_spec f ssk client;
    HI.respond_spec f ssk' peer;
    let ct = HS.mlkem768_encaps_ct ek (HS.server_m ssk) in
    let server = Seq.append ct (C.x25519_public_from_private (HS.server_x ssk)) in
    assert (f.X.kem.K.respond ssk client == Some server);
    let server' = Seq.append ct (C.x25519_public_from_private (HS.server_x ssk')) in
    assert (f.X.kem.K.respond ssk' peer == Some server');
    assert (Seq.equal (Seq.slice server' 0 1088) ct);
    assert (Seq.equal (Seq.slice server 0 1088) ct);
    assert (Seq.equal (Seq.slice server 1088 1120) (C.x25519_public_from_private (HS.server_x ssk)));
    HC.roundtrip ct;
    let ctn = HC.enc ct in
    let ctshare = HI.ct_share f ctn in
    HI.slice_append #1088 #32 ct (DH.dummy f);
    assert (Seq.equal (Seq.slice ctshare 0 1088) ct);
    (* the KEM halves *)
    HI.server_key_spec f ssk client;
    HI.server_key_spec f ssk' peer;
    HI.client_key_spec f csk server;
    HI.client_key_spec f csk' ctshare;
    let kc = DH.client_key f f.X.kem csk server in
    let ks_ = DH.server_key f f.X.kem ssk client in
    assert (HI.encaps f (HI.encapsulation_key f ks) c == (ctn, ks_));
    assert (HI.decaps f ks ctn == kc);
    (* the X25519 halves agree *)
    X.agrees f (DH.client_private_x csk) (DH.server_private_x ssk);
    assert (DH.server_x_part server == f.X.public (DH.server_private_x ssk));
    let xh = DH.x_half f (DH.client_private_x csk) (DH.server_x_part server) in
    assert (xh == DH.x_half f (DH.server_private_x ssk) (DH.client_x_part client));
    append_cancel kc ks_ xh
#pop-options

(* ---------------------------------------------------------------------- *)
(* Probability.                                                             *)

let prefix_expect (n m:nat) (h:B.bytes_of_len n -> Tot real)
  : Lemma (D.expect (Entropy.sample (n+m)) (fun (b:B.bytes_of_len (n+m)) -> h (Seq.slice b 0 n)) ==
      D.expect (Entropy.sample n) h)
  = Split.sample_split n m (fun pair -> h (fst pair));
    D.expect_ext (Entropy.sample (n+m)) (fun b -> (fun pair -> h (fst pair)) (Split.split n m b))
      (fun (b:B.bytes_of_len (n+m)) -> h (Seq.slice b 0 n));
    Entropy.independent_expectation n m h (fun _ -> 1.0R);
    D.expect_ext (Entropy.independent n m) (fun pair -> h (fst pair) *. (fun _ -> 1.0R) (snd pair))
      (fun pair -> h (fst pair));
    Entropy.normalized m

let bad_given (f:X.functions) (csk:K.client_private) : real =
  D.expect (Entropy.sample 64) (D.indicator (pair_bad f csk))

let bad_probability (f:X.functions) : real =
  D.expect (Entropy.sample 96) (bad_given f)

let bad_given_failure (f:X.functions{X.realizes f}) (csk:K.client_private)
  : Lemma (bad_given f csk == R.failure_probability (HI.kem f) (kseed_of csk))
  = let k = HI.kem f in let ks = kseed_of csk in
    let h (m:B.bytes_of_len 32) : real = D.indicator (R.decaps_fails k ks) (DH.encode m) in
    let one (ssk:K.server_private) : Lemma (D.indicator (pair_bad f csk) ssk == h (Seq.slice ssk 0 32)) =
      pair_bad_fails f csk ssk in
    FStar.Classical.forall_intro one;
    D.expect_ext (Entropy.sample 64) (D.indicator (pair_bad f csk))
      (fun (b:B.bytes_of_len (32+32)) -> h (Seq.slice b 0 32));
    prefix_expect 32 32 h;
    D.expect_map (Entropy.sample 32) DH.encode (D.indicator (R.decaps_fails k ks));
    D.expect_ext (Entropy.sample 32) (fun m -> D.indicator (R.decaps_fails k ks) (DH.encode m)) h

let bad_probability_failure (f:X.functions{X.realizes f})
  : Lemma (bad_probability f == D.expect (HI.kem f).KG.keygen (R.failure_probability (HI.kem f)))
  = let k = HI.kem f in
    let h (a:B.bytes_of_len 64) : real = R.failure_probability k (HI.enc64 a) in
    FStar.Classical.forall_intro (bad_given_failure f);
    D.expect_ext (Entropy.sample 96) (bad_given f) (fun (b:B.bytes_of_len (64+32)) -> h (Seq.slice b 0 64));
    prefix_expect 64 32 h;
    D.expect_map (Entropy.sample 64) HI.enc64 (R.failure_probability k);
    D.expect_ext (Entropy.sample 64) (fun a -> R.failure_probability k (HI.enc64 a)) h

let pair_bad_probability (f:X.functions{X.realizes f}) (delta:real)
  : Lemma (requires CA.delta_average (HI.kem f) delta)
      (ensures bad_probability f <=. delta)
  = bad_probability_failure f

(* ---------------------------------------------------------------------- *)
(* Up to bad.                                                               *)

let abs (x:real) : real = if x <. 0.0R then 0.0R -. x else x

let up_to_bad (#a:Type0) (d:D.dist a) (u v:a -> Tot real) (bad:a -> Tot bool)
  : Lemma (requires forall x. 0.0R <=. u x /\ u x <=. 1.0R /\ 0.0R <=. v x /\ v x <=. 1.0R /\
      (not (bad x) ==> u x == v x))
    (ensures abs (D.expect d u -. D.expect d v) <=. D.probability d bad)
  = let diff (x:a) : real = u x -. v x in
    let ndiff (x:a) : real = v x -. u x in
    D.expect_add d v diff;
    D.expect_ext d (fun x -> v x +. diff x) u;
    D.expect_add d u ndiff;
    D.expect_ext d (fun x -> u x +. ndiff x) v;
    D.supported_all d (fun x -> diff x <=. D.indicator bad x);
    D.supported_all d (fun x -> ndiff x <=. D.indicator bad x);
    D.expect_mono d diff (D.indicator bad);
    D.expect_mono d ndiff (D.indicator bad)

(* Averaging the per-key coupling over the client's hybrid exponent: a
   per-key gap of at most [bad_given f csk] costs at most δ on average. *)
let average (f:X.functions{X.realizes f}) (delta:real) (u v:K.client_private -> Tot real)
  : Lemma (requires CA.delta_average (HI.kem f) delta /\
      (forall csk. v csk <=. u csk +. bad_given f csk))
    (ensures D.expect (Entropy.sample 96) v <=. D.expect (Entropy.sample 96) u +. delta)
  = let d = Entropy.sample 96 in
    let w (csk:K.client_private) : real = u csk +. bad_given f csk in
    D.supported_all d (fun x -> v x <=. w x);
    D.expect_mono d v w;
    D.expect_add d u (bad_given f);
    D.expect_ext d (fun x -> u x +. bad_given f x) w;
    pair_bad_probability f delta
