module Atlas.KeySchedule.HybridInstanceShares

(* Generate requests, continued: honest shares and origins agree, and
   requests outside the gate are rejected by [DH.pq_completion f]. *)

open FStar.Real
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module HS = TLS13.Crypto.Hybrid.Spec
module L = FStar.List.Tot
module D = SSProve.Distribution
module Entropy = Atlas.KeySchedule.Entropy
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module DH = Atlas.KeySchedule.DH
module MDH = Atlas.KeySchedule.MultiDH
module HC = Atlas.KeySchedule.HybridCodec
module HI = Atlas.KeySchedule.HybridInstance
module HG = Atlas.KeySchedule.HybridInstanceGen
module R = TLS.HybridSODHRecord
module T = TLS.HybridTransfer
module Core = TLS.Core

#set-options "--fuel 0 --ifuel 1 --z3rlimit 10"


let role_other (f:X.functions) (x:nat)
  : Lemma (requires HC.width x < 3000 /\ not (DH.initiator_ok f x) /\ not (DH.responder_ok f x))
      (ensures HC.role f x == R.Other)
  = FStar.Classical.move_requires HC.unjunk_wide x

(* The three honest share shapes, and the matching generic shares. *)

let share_29 (f:X.functions) (e:nat)
  : Lemma (requires HC.width e == 32)
      (ensures (let x = (HG.db f).Core.public_share DH.group_id e in
        (HG.dh f).Core.public_share DH.group_id e == x /\
        (HG.db f).Core.origin x == DH.group_id /\ (HG.dh f).Core.origin x == DH.group_id /\
        HI.good f x e))
  = let x = DH.encode (f.X.public (DH.decode e)) in
    HC.roundtrip (f.X.public (DH.decode e));
    role_other f x

let seq_facts_init (sk:B.bytes_of_len 96)
  : Lemma (let sk' : K.client_private = Seq.append (Seq.slice sk 0 64) (B.zeros 32) in
      HS.client_d sk' == HS.client_d sk /\ HS.client_z sk' == HS.client_z sk)
  = let sk' : K.client_private = Seq.append (Seq.slice sk 0 64) (B.zeros 32) in
    assert (Seq.equal (HS.client_d sk') (HS.client_d sk));
    assert (Seq.equal (HS.client_z sk') (HS.client_z sk))

#push-options "--z3rlimit 20"
let share_28 (f:X.functions{X.realizes f}) (e:nat)
  : Lemma (requires HC.width e == 96)
      (ensures (let x = (HG.db f).Core.public_share DH.hybrid_client_group e in
        (HG.dh f).Core.public_share DH.hybrid_client_group e == x /\
        (HG.db f).Core.origin x == DH.hybrid_client_group /\
        (HG.dh f).Core.origin x == DH.hybrid_client_group /\
        HI.good f x e))
  = let h = HI.hybrid f in
    let sk = HC.dec 96 e in
    let ks = HC.init_kseed e in
    let cs = HC.init_cseed e in
    HC.roundtrip (Seq.slice sk 0 64);
    HC.roundtrip (Seq.slice sk 64 96);
    seq_facts_init sk;
    let sk' = HI.client_of_kseed ks in
    assert (sk' == Seq.append (Seq.slice sk 0 64) (B.zeros 32));
    let ekb = HS.mlkem768_keygen_ek (HS.client_d sk) (HS.client_z sk) in
    HC.slice_append #1184 #32 ekb (C.x25519_public_from_private (HS.client_x sk'));
    let ek = HI.encapsulation_key f ks in
    assert (ek == HC.enc ekb);
    HC.roundtrip ekb;
    HI.cpublic_ok f cs;
    let cpub = HI.cpublic f cs in
    assert (HC.dec 32 cpub == f.X.public (HS.client_x sk));
    assert (HC.valid_init f ek cpub);
    assert (Seq.equal (Seq.append ekb (f.X.public (HS.client_x sk))) (f.X.kem.K.client_public sk));
    HC.init_law f ek cpub;
    HC.enc_dec 96 e;
    MDH.client_generate f f.X.kem true sk
#pop-options

#push-options "--z3rlimit 30"
let share_resp (f:X.functions{X.realizes f}) (g e:nat)
  : Lemma (requires DH.responder_group f g /\ HI.ek_ok f (g - DH.hybrid_base) /\ HC.width e == 64)
      (ensures (let y = (HG.db f).Core.public_share g e in
        (HG.dh f).Core.public_share g e == y /\
        (HG.db f).Core.origin y == g /\ (HG.dh f).Core.origin y == g /\ HI.good f y e))
  = let h = HI.hybrid f in
    let x = g - DH.hybrid_base in
    let client = HC.dec 1216 x in
    HC.enc_dec 1216 x;
    let sk = HC.dec 64 e in
    HC.enc_dec 64 e;
    let ekb : B.bytes_of_len 1184 = Seq.slice client 0 1184 in
    HI.ek_ok_spec f x;
    assert (R.responder_group h.R.codec g);
    HC.roundtrip ekb;
    assert (HC.init_ek f x == HC.enc ekb);
    let c = HC.resp_coins e in
    HC.roundtrip (Seq.slice sk 0 32);
    HC.roundtrip (Seq.slice sk 32 64);
    let ssk' = HI.server_of_coins c in
    let peer = HI.peer_of_ek f (HC.enc ekb) in
    HC.slice_append #1184 #32 ekb (DH.dummy f);
    HC.slice_append #32 #32 (Seq.slice sk 0 32) (B.zeros 32);
    assert (HS.server_m ssk' == HS.server_m sk);
    HI.respond_spec f ssk' peer;
    HI.respond_spec f sk client;
    let ct = HS.mlkem768_encaps_ct ekb (HS.server_m sk) in
    let srv' = Seq.append ct (C.x25519_public_from_private (HS.server_x ssk')) in
    HC.slice_append #1088 #32 ct (C.x25519_public_from_private (HS.server_x ssk'));
    assert (fst (R.respond h x e) == HC.enc ct);
    HC.roundtrip ct;
    HI.cpublic_ok f (HC.resp_cseed e);
    let cpub = HI.cpublic f (HC.resp_cseed e) in
    assert (HC.dec 32 cpub == f.X.public (HS.server_x sk));
    assert (HC.valid_resp f x (HC.enc ct) cpub);
    let server = Seq.append ct (f.X.public (HS.server_x sk)) in
    assert (f.X.kem.K.respond sk client == Some server);
    assert (HC.resp_bytes (HC.enc ct) cpub == server);
    HC.resp_law f x (HC.enc ct) cpub;
    HC.resp_valid f x (HC.enc ct) cpub;
    MDH.server_generate f f.X.kem true sk client
#pop-options

(* ---------------------------------------------------------------------- *)
(* gen_match and gen_reject.                                                *)

let gen_support (f:X.functions{X.realizes f}) (g:nat) (n:nat)
  : Lemma
      (requires
        D.equivalent ((HG.db f).Core.sample_exponent g) ((HG.dh f).Core.sample_exponent g) /\
        D.supported ((HG.dh f).Core.sample_exponent g) (HG.w n) /\
        (forall (e:nat). HC.width e == n ==>
          (HG.db f).Core.public_share g e == (HG.dh f).Core.public_share g e /\
          (HG.db f).Core.origin ((HG.dh f).Core.public_share g e) ==
            (HG.dh f).Core.origin ((HG.dh f).Core.public_share g e) /\
          ((HG.dh f).Core.origin ((HG.dh f).Core.public_share g e) == g ==>
            HI.good f ((HG.dh f).Core.public_share g e) e)))
      (ensures T.gen_match (HG.db f) (HG.dh f) (HI.good f) g)
  = D.supported_mono ((HG.dh f).Core.sample_exponent g) (HG.w n) (fun e ->
        (HG.db f).Core.public_share g e == (HG.dh f).Core.public_share g e /\
        (HG.db f).Core.origin ((HG.dh f).Core.public_share g e) ==
          (HG.dh f).Core.origin ((HG.dh f).Core.public_share g e) /\
        ((HG.dh f).Core.origin ((HG.dh f).Core.public_share g e) == g ==>
          HI.good f ((HG.dh f).Core.public_share g e) e));
    assert (T.gen_match (HG.db f) (HG.dh f) (HI.good f) g)
      by (FStar.Tactics.norm [delta_only [`%T.gen_match; `%D.equivalent]]; FStar.Tactics.smt ())

let sampler_29 (f:X.functions)
  : Lemma (D.equivalent ((HG.db f).Core.sample_exponent DH.group_id)
      ((HG.dh f).Core.sample_exponent DH.group_id))
  = assert ((HG.db f).Core.sample_exponent DH.group_id == (HG.dh f).Core.sample_exponent DH.group_id)

let gen_match_at (f:X.functions{X.realizes f}) (g:nat)
  : Lemma (requires HI.gen_ok f g) (ensures T.gen_match (HG.db f) (HG.dh f) (HI.good f) g)
  = if g = DH.group_id then begin
      sampler_29 f;
      HG.support_29 f;
      FStar.Classical.forall_intro (FStar.Classical.move_requires (share_29 f));
      gen_support f g 32
    end else if g = DH.hybrid_client_group then begin
      HG.init_sampler f;
      HG.support_28 f;
      FStar.Classical.forall_intro (FStar.Classical.move_requires (share_28 f));
      gen_support f g 96
    end else begin
      HG.resp_sampler f g;
      HG.support_resp f g;
      FStar.Classical.forall_intro (FStar.Classical.move_requires (share_resp f g));
      gen_support f g 64
    end

let origin_zero (f:X.functions) : Lemma ((HG.db f).Core.origin 0 == 0) =
  assert_norm (DH.width 0 == 0)

let rejected_share (f:X.functions{X.realizes f}) (g e:nat)
  : Lemma (requires DH.responder_group f g /\ not (HI.ek_ok f (g - DH.hybrid_base)))
      (ensures (HG.db f).Core.origin ((HG.db f).Core.public_share g e) <> g)
  = HI.ek_ok_spec f (g - DH.hybrid_base);
    HI.respond_spec f (HC.dec 64 e) (HC.dec 1216 (g - DH.hybrid_base));
    origin_zero f

#push-options "--fuel 1"
let abort_supported (p:nat -> prop) : Lemma (D.supported #nat D.Abort p) = ()
#pop-options

let gen_reject_at (f:X.functions{X.realizes f}) (g:nat)
  : Lemma (requires not (HI.gen_ok f g)) (ensures T.gen_reject (HG.db f) g)
  = if DH.responder_group f g then begin
      FStar.Classical.forall_intro (rejected_share f g);
      D.supported_all ((HG.db f).Core.sample_exponent g)
        (fun e -> (HG.db f).Core.origin ((HG.db f).Core.public_share g e) <> g);
      assert (T.gen_reject (HG.db f) g)
        by (FStar.Tactics.norm [delta_only [`%T.gen_reject]]; FStar.Tactics.smt ())
    end else begin
      assert ((HG.db f).Core.sample_exponent g == D.Abort);
      abort_supported (fun e -> (HG.db f).Core.origin ((HG.db f).Core.public_share g e) <> g);
      assert (T.gen_reject (HG.db f) g)
        by (FStar.Tactics.norm [delta_only [`%T.gen_reject]]; FStar.Tactics.smt ())
    end
