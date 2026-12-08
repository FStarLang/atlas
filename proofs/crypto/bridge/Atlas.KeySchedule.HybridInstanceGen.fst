module Atlas.KeySchedule.HybridInstanceGen

(* Generate requests: [DH.pq_completion f] and the generic record
   [R.record (HI.hybrid f)] sample equivalent exponents and produce the same
   shares (the [gen_match]/[gen_reject] conditions of [TLS.HybridTransfer]). *)

open FStar.Real
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module HS = TLS13.Crypto.Hybrid.Spec
module L = FStar.List.Tot
module D = SSProve.Distribution
module Entropy = Atlas.KeySchedule.Entropy
module ES = Atlas.KeySchedule.EntropySplit
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module DH = Atlas.KeySchedule.DH
module MDH = Atlas.KeySchedule.MultiDH
module HC = Atlas.KeySchedule.HybridCodec
module HI = Atlas.KeySchedule.HybridInstance
module R = TLS.HybridSODHRecord
module T = TLS.HybridTransfer
module Core = TLS.Core

#set-options "--fuel 0 --ifuel 1 --z3rlimit 10"

let db (f:X.functions) : Core.dh = DH.pq_completion f
let dh (f:X.functions) : Core.dh = R.record (HI.hybrid f)

(* ---------------------------------------------------------------------- *)
(* Samplers.                                                                *)

let joined (n m:nat) (t:nat -> real) (a:B.bytes_of_len n) (b:B.bytes_of_len m) : real =
  t (DH.encode_bytes (Seq.append a b))

let whole (n:nat) (t:nat -> real) (s:B.bytes_of_len n) : real = t (DH.encode_bytes s)

let split_expect (n m:nat) (t:nat -> real)
  : Lemma (D.expect (Entropy.sample (n+m)) (whole (n+m) t) ==
      D.expect (Entropy.sample n) (fun a -> D.expect (Entropy.sample m) (joined n m t a)))
  = ES.sample_join n m (whole (n+m) t);
    Entropy.independent_joint_expectation n m (joined n m t);
    D.expect_ext (Entropy.independent n m)
      (fun pair -> whole (n+m) t (ES.join #n #m pair))
      (fun (x,y) -> joined n m t x y)

(* A two-stage sampler whose kernel appends independent bytes. *)
let pair_sampler (n m:nat) (en:B.bytes_of_len n -> nat) (kernel:nat -> D.dist nat) (t:nat -> real)
  : Lemma
      (requires (forall (a:B.bytes_of_len n). en a == DH.encode_bytes a) /\
        (forall (a:B.bytes_of_len n).
          D.expect (kernel (DH.encode_bytes a)) t == D.expect (Entropy.sample m) (joined n m t a)))
      (ensures D.expect (D.bind (D.map en (Entropy.sample n)) kernel) t ==
        D.expect (Entropy.sample (n+m)) (whole (n+m) t))
  = D.expect_bind (D.map en (Entropy.sample n)) kernel t;
    D.expect_map (Entropy.sample n) en (fun k -> D.expect (kernel k) t);
    D.expect_ext (Entropy.sample n) (fun a -> D.expect (kernel (en a)) t)
      (fun a -> D.expect (Entropy.sample m) (joined n m t a));
    split_expect n m t

(* An inner kernel [map (iota k) (map encode (sample m))]. *)
let inner (m:nat) (iota:nat -> nat -> nat) (k:nat) (t:nat -> real) (en:B.bytes_of_len m -> nat)
  (d:D.dist nat)
  : Lemma (requires d == D.map en (Entropy.sample m))
      (ensures D.expect (D.map (iota k) d) t ==
      D.expect (Entropy.sample m) (fun b -> t (iota k (en b))))
  = D.expect_map d (iota k) t;
    D.expect_map (Entropy.sample m) en (fun s -> t (iota k s))

let init_dist_eq (f:X.functions) (k:nat)
  : Lemma (R.init_dist (HI.hybrid f) k ==
      D.map (R.init_exponent (HI.hybrid f) k) (D.map DH.encode (Entropy.sample 32)))
  = assert (R.init_dist (HI.hybrid f) k ==
      D.map (R.init_exponent (HI.hybrid f) k) (D.map DH.encode (Entropy.sample 32)))
    by (FStar.Tactics.norm [delta_only [`%R.init_dist; `%HI.hybrid; `%HI.classical; `%D.map];
          iota; zeta; primops];
        FStar.Tactics.trefl ())

let resp_dist_eq (f:X.functions) (k:nat)
  : Lemma (R.resp_dist (HI.hybrid f) k ==
      D.map (R.resp_exponent (HI.hybrid f) k) (D.map DH.encode (Entropy.sample 32)))
  = assert (R.resp_dist (HI.hybrid f) k ==
      D.map (R.resp_exponent (HI.hybrid f) k) (D.map DH.encode (Entropy.sample 32)))
    by (FStar.Tactics.norm [delta_only [`%R.resp_dist; `%HI.hybrid; `%HI.classical; `%D.map];
          iota; zeta; primops];
        FStar.Tactics.trefl ())

let init_kernel (f:X.functions) (t:nat -> real) (a:B.bytes_of_len 64)
  : Lemma (D.expect (R.init_dist (HI.hybrid f) (DH.encode_bytes a)) t ==
      D.expect (Entropy.sample 32) (joined 64 32 t a))
  = init_dist_eq f (DH.encode_bytes a);
    inner 32 (R.init_exponent (HI.hybrid f)) (DH.encode_bytes a) t DH.encode (D.map DH.encode (Entropy.sample 32));
    introduce forall (b:B.bytes_of_len 32).
      t (R.init_exponent (HI.hybrid f) (DH.encode_bytes a) (DH.encode b)) == joined 64 32 t a b
    with (HC.roundtrip a; HC.roundtrip b);
    D.expect_ext (Entropy.sample 32)
      (fun b -> t (R.init_exponent (HI.hybrid f) (DH.encode_bytes a) (DH.encode b))) (joined 64 32 t a)

let resp_kernel (f:X.functions) (t:nat -> real) (a:B.bytes_of_len 32)
  : Lemma (D.expect (R.resp_dist (HI.hybrid f) (DH.encode_bytes a)) t ==
      D.expect (Entropy.sample 32) (joined 32 32 t a))
  = resp_dist_eq f (DH.encode_bytes a);
    inner 32 (R.resp_exponent (HI.hybrid f)) (DH.encode_bytes a) t DH.encode (D.map DH.encode (Entropy.sample 32));
    introduce forall (b:B.bytes_of_len 32).
      t (R.resp_exponent (HI.hybrid f) (DH.encode_bytes a) (DH.encode b)) == joined 32 32 t a b
    with (HC.roundtrip a; HC.roundtrip b);
    D.expect_ext (Entropy.sample 32)
      (fun b -> t (R.resp_exponent (HI.hybrid f) (DH.encode_bytes a) (DH.encode b))) (joined 32 32 t a)

let init_sampler (f:X.functions)
  : Lemma (D.equivalent ((db f).Core.sample_exponent DH.hybrid_client_group)
      ((dh f).Core.sample_exponent DH.hybrid_client_group))
  = let h = HI.hybrid f in
    introduce forall (t:nat -> real).
      D.expect ((db f).Core.sample_exponent DH.hybrid_client_group) t ==
      D.expect ((dh f).Core.sample_exponent DH.hybrid_client_group) t
    with begin
      FStar.Classical.forall_intro (init_kernel f t);
      pair_sampler 64 32 HI.enc64 (R.init_dist h) t;
      D.expect_map (Entropy.sample 96) (fun (b:B.bytes_of_len 96) -> DH.encode_bytes b) t;
      D.expect_ext (Entropy.sample 96) (fun b -> t (DH.encode_bytes b)) (whole 96 t)
    end

let resp_sampler (f:X.functions) (g:nat)
  : Lemma (requires DH.responder_group f g)
      (ensures D.equivalent ((db f).Core.sample_exponent g) ((dh f).Core.sample_exponent g))
  = let h = HI.hybrid f in
    assert (R.responder_group h.R.codec g);
    introduce forall (t:nat -> real).
      D.expect ((db f).Core.sample_exponent g) t == D.expect ((dh f).Core.sample_exponent g) t
    with begin
      FStar.Classical.forall_intro (resp_kernel f t);
      pair_sampler 32 32 DH.encode (R.resp_dist h) t;
      D.expect_map (Entropy.sample 64) (fun (b:B.bytes_of_len 64) -> DH.encode_bytes b) t;
      D.expect_ext (Entropy.sample 64) (fun b -> t (DH.encode_bytes b)) (whole 64 t)
    end

(* ---------------------------------------------------------------------- *)
(* Supports.                                                                *)

let supported_map_all (#a #b:Type0) (d:D.dist a) (f:a -> b) (p:b -> prop)
  : Lemma (requires forall x. p (f x)) (ensures D.supported (D.map f d) p)
  = D.supported_all d (fun x -> p (f x)); D.supported_map d f p

let supported_map2_all (#a:Type0) (d:D.dist a) (g:a -> nat) (f:nat -> nat) (p:nat -> prop)
  : Lemma (requires forall x. p (f (g x))) (ensures D.supported (D.map f (D.map g d)) p)
  = supported_map_all d g (fun y -> p (f y)); D.supported_map (D.map g d) f p

let supported_bind_map_all (#a:Type0) (d:D.dist a) (en:a -> nat) (kernel:nat -> D.dist nat)
  (p:nat -> prop)
  : Lemma (requires forall x. D.supported (kernel (en x)) p)
      (ensures D.supported (D.bind (D.map en d) kernel) p)
  = supported_map_all d en (fun k -> D.supported (kernel k) p);
    D.supported_bind (D.map en d) kernel p

let w (n:nat) (e:nat) : prop = HC.width e == n

let support_29 (f:X.functions)
  : Lemma (D.supported ((dh f).Core.sample_exponent DH.group_id) (w 32))
  = assert ((dh f).Core.sample_exponent DH.group_id == D.map DH.encode (Entropy.sample 32));
    FStar.Classical.forall_intro HC.roundtrip;
    supported_map_all (Entropy.sample 32) DH.encode (w 32)

let support_28_inner (f:X.functions) (a:B.bytes_of_len 64)
  : Lemma (D.supported (R.init_dist (HI.hybrid f) (HI.enc64 a)) (w 96))
  = init_dist_eq f (HI.enc64 a);
    introduce forall (b:B.bytes_of_len 32). w 96 (R.init_exponent (HI.hybrid f) (HI.enc64 a) (DH.encode b))
    with (HC.roundtrip a; HC.roundtrip b; HC.roundtrip (Seq.append a b));
    supported_map2_all (Entropy.sample 32) DH.encode (R.init_exponent (HI.hybrid f) (HI.enc64 a)) (w 96)

let support_28 (f:X.functions)
  : Lemma (D.supported ((dh f).Core.sample_exponent DH.hybrid_client_group) (w 96))
  = FStar.Classical.forall_intro (support_28_inner f);
    supported_bind_map_all (Entropy.sample 64) HI.enc64 (R.init_dist (HI.hybrid f)) (w 96)

let support_resp_inner (f:X.functions) (a:B.bytes_of_len 32)
  : Lemma (D.supported (R.resp_dist (HI.hybrid f) (DH.encode a)) (w 64))
  = resp_dist_eq f (DH.encode a);
    introduce forall (b:B.bytes_of_len 32). w 64 (R.resp_exponent (HI.hybrid f) (DH.encode a) (DH.encode b))
    with (HC.roundtrip a; HC.roundtrip b; HC.roundtrip (Seq.append a b));
    supported_map2_all (Entropy.sample 32) DH.encode (R.resp_exponent (HI.hybrid f) (DH.encode a)) (w 64)

let support_resp (f:X.functions) (g:nat)
  : Lemma (requires DH.responder_group f g)
      (ensures D.supported ((dh f).Core.sample_exponent g) (w 64))
  = assert (R.responder_group (HI.hybrid f).R.codec g);
    FStar.Classical.forall_intro (support_resp_inner f);
    supported_bind_map_all (Entropy.sample 32) DH.encode (R.resp_dist (HI.hybrid f)) (w 64)
