module Atlas.KeySchedule.HybridInstanceComb

(* Combine requests: on honestly stored exponents, [DH.pq_completion f] and
   the generic record [R.record (HI.hybrid f)] agree on groups, shared values
   and trust bits whenever the gate admits the request. *)

open FStar.Real
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module HS = TLS13.Crypto.Hybrid.Spec
module L = FStar.List.Tot
module S = TLS.Secrets
module E = Atlas.KeySchedule.Encoding
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module DH = Atlas.KeySchedule.DH
module MDH = Atlas.KeySchedule.MultiDH
module HC = Atlas.KeySchedule.HybridCodec
module HI = Atlas.KeySchedule.HybridInstance
module HG = Atlas.KeySchedule.HybridInstanceGen
module HSh = Atlas.KeySchedule.HybridInstanceShares
module R = TLS.HybridSODHRecord
module T = TLS.HybridTransfer
module Core = TLS.Core

#set-options "--fuel 0 --ifuel 1 --z3rlimit 10"

(* ---------------------------------------------------------------------- *)
(* Groups.                                                                  *)

let resp_role (f:X.functions) (y:nat)
  : Lemma (requires DH.responder_ok f y)
      (ensures HC.role f y == R.Resp /\ not (DH.initiator_ok f y) /\
        HC.resp_init f y == DH.initiator_of y)
  = ()

(* The generic record refines the deployed one: it may give a group to a
   junk value, which the deployed record puts in group 0. *)
let group_rel (f:X.functions) (y:nat)
  : Lemma ((HG.db f).Core.group y == (HG.dh f).Core.group y \/ (HG.db f).Core.group y == 0)
  = if DH.initiator_ok f y then ()
    else if DH.responder_ok f y then resp_role f y
    else if HC.width y = 32 then HSh.role_other f y
    else ()

let group_29 (f:X.functions) (y:nat)
  : Lemma (requires (HG.db f).Core.group y == DH.group_id) (ensures HC.width y == 32)
  = ()

let group_hybrid (f:X.functions) (x y:nat)
  : Lemma (requires DH.initiator_ok f x /\ (HG.db f).Core.group y == DH.hybrid_base + x)
      (ensures (DH.initiator_ok f y /\ y == x) \/
        (DH.responder_ok f y /\ not (DH.initiator_ok f y) /\ DH.initiator_of y == x))
  = ()

(* Honest stored shares. *)

let good_32 (f:X.functions) (x e:nat)
  : Lemma (requires HC.width e == 32 /\ HI.good f x e)
      (ensures HC.width x == 32 /\ HC.role f x == R.Other /\
        (HG.db f).Core.group x == DH.group_id /\ (HG.dh f).Core.group x == DH.group_id)
  = HC.roundtrip (f.X.public (HC.dec 32 e));
    HSh.role_other f x

let good_96 (f:X.functions{X.realizes f}) (x e:nat)
  : Lemma (requires HC.width e == 96 /\ HI.good f x e)
      (ensures DH.initiator_ok f x /\
        (HG.db f).Core.group x == DH.hybrid_base + x /\ (HG.dh f).Core.group x == DH.hybrid_base + x)
  = let sk = HC.dec 96 e in
    HC.enc_dec 96 e;
    MDH.client_generate f f.X.kem true sk

let good_64 (f:X.functions{X.realizes f}) (x e:nat)
  : Lemma (requires HC.width e == 64 /\ HI.good f x e)
      (ensures DH.responder_ok f x /\ not (DH.initiator_ok f x) /\
        DH.initiator_ok f (DH.initiator_of x) /\
        f.X.kem.K.respond (HC.dec 64 e) (HC.dec 1216 (DH.initiator_of x)) ==
          Some (DH.responder_part x) /\
        x == DH.response_encode (HC.dec 1216 (DH.initiator_of x)) (DH.responder_part x) /\
        (HG.db f).Core.group x == DH.hybrid_base + DH.initiator_of x /\
        (HG.dh f).Core.group x == DH.hybrid_base + DH.initiator_of x)
  = let x0 = DH.initiator_of x in
    let sk = HC.dec 64 e in
    let client = HC.dec 1216 x0 in
    HC.enc_dec 64 e;
    HC.enc_dec 1216 x0;
    MDH.server_generate f f.X.kem true sk client;
    let Some server = f.X.kem.K.respond sk client in
    MDH.response_roundtrip client server;
    resp_role f x

let good_group (f:X.functions{X.realizes f}) (x e:nat)
  : Lemma (requires HI.good f x e)
      (ensures (HG.db f).Core.group x == (HG.dh f).Core.group x /\ (HG.db f).Core.group x <> 0)
  = if HC.width e = 32 then good_32 f x e
    else if HC.width e = 96 then good_96 f x e
    else good_64 f x e

(* ---------------------------------------------------------------------- *)
(* Shared values and trust, by exponent shape.                             *)

let case_32 (f:X.functions) (x y e:nat)
  : Lemma (requires HC.width e == 32 /\ HI.good f x e /\
        (HG.db f).Core.group x == (HG.db f).Core.group y)
      (ensures (HG.db f).Core.shared e y == (HG.dh f).Core.shared e y /\
        (HG.db f).Core.trusted x y == (HG.dh f).Core.trusted x y)
  = good_32 f x e;
    group_29 f y;
    HSh.role_other f y;
    FStar.Classical.move_requires HC.unjunk_wide e;
    assert (HC.kind e == R.OtherSeed)

let seq_facts_init (sk:B.bytes_of_len 96)
  : Lemma (let sk' : K.client_private = Seq.append (Seq.slice sk 0 64) (B.zeros 32) in
      HS.client_d sk' == HS.client_d sk /\ HS.client_z sk' == HS.client_z sk)
  = HSh.seq_facts_init sk

let seq_facts_resp (sk:B.bytes_of_len 64)
  : Lemma (let sk' : K.server_private = Seq.append (Seq.slice sk 0 32) (B.zeros 32) in
      HS.server_m sk' == HS.server_m sk)
  = let sk' : K.server_private = Seq.append (Seq.slice sk 0 32) (B.zeros 32) in
    assert (Seq.equal (HS.server_m sk') (HS.server_m sk))

(* An initiator exponent against its responder: both records compute
   decaps(dk, ct) ++ X25519(x, sx). *)
#push-options "--z3rlimit 20"
let client_pair (f:X.functions{X.realizes f}) (e y:nat)
  : Lemma (requires HC.width e == 96 /\ DH.responder_ok f y)
      (ensures (HG.db f).Core.shared e y == (HG.dh f).Core.shared e y)
  = let sk = HC.dec 96 e in
    let rp = DH.responder_part y in
    resp_role f y;
    assert (HC.kind e == R.InitSeed);
    (* the KEM half *)
    let ks = HC.init_kseed e in
    let ct = HC.resp_ct f y in
    HC.roundtrip (Seq.slice sk 0 64);
    HC.roundtrip (Seq.slice rp 0 1088);
    let ksk : B.bytes_of_len 64 = Seq.slice sk 0 64 in
    let ctb : B.bytes_of_len 1088 = Seq.slice rp 0 1088 in
    assert (HC.dec 64 ks == ksk);
    assert (HC.dec 1088 ct == ctb);
    assert (HI.client_of_kseed ks == Seq.append ksk (B.zeros 32));
    seq_facts_init sk;
    HC.slice_append #1088 #32 ctb (DH.dummy f);
    HI.client_key_spec f (HI.client_of_kseed ks) (HI.ct_share f ct);
    HI.client_key_spec f sk rp;
    assert (HI.decaps f ks ct == DH.client_key f f.X.kem sk rp);
    (* the X25519 half *)
    let cs = HC.init_cseed e in
    let cp = HC.resp_cpub f y in
    HC.roundtrip (Seq.slice sk 64 96);
    HC.roundtrip (DH.server_x_part rp);
    assert (HC.ok_cpub f cp);
    assert (HI.cshared f cs cp == DH.x_half f (DH.client_private_x sk) (DH.server_x_part rp));
    assert (HC.width y == 2336)
#pop-options

(* A responder exponent against its initiator: both records compute
   encaps_ss(ek, m) ++ X25519(sx, x). *)
#push-options "--z3rlimit 20"
let server_pair (f:X.functions{X.realizes f}) (e y:nat)
  : Lemma (requires HC.width e == 64 /\ DH.initiator_ok f y /\
        Some? (f.X.kem.K.respond (HC.dec 64 e) (HC.dec 1216 y)))
      (ensures (HG.db f).Core.shared e y == (HG.dh f).Core.shared e y)
  = let sk = HC.dec 64 e in
    let client = HC.dec 1216 y in
    assert (HC.kind e == R.RespSeed);
    assert (HC.role f y == R.Init);
    (* the KEM half *)
    let ek = HC.init_ek f y in
    let c = HC.resp_coins e in
    let ekb : B.bytes_of_len 1184 = Seq.slice client 0 1184 in
    let mb : B.bytes_of_len 32 = Seq.slice sk 0 32 in
    HC.roundtrip ekb;
    HC.roundtrip mb;
    assert (HC.dec 1184 ek == ekb);
    assert (HC.dec 32 c == mb);
    let ssk : K.server_private = Seq.append mb (B.zeros 32) in
    let peer : K.client_share = Seq.append ekb (DH.dummy f) in
    assert (HI.server_of_coins c == ssk);
    assert (HI.peer_of_ek f ek == peer);
    HC.slice_append #1184 #32 ekb (DH.dummy f);
    seq_facts_resp sk;
    HI.respond_spec f sk client;
    HI.respond_spec f ssk peer;
    HI.server_key_spec f ssk peer;
    HI.server_key_spec f sk client;
    assert (snd (R.respond (HI.hybrid f) y e) == DH.server_key f f.X.kem sk client);
    (* the X25519 half *)
    let cs = HC.resp_cseed e in
    let cp = HC.init_cpub f y in
    HC.roundtrip (Seq.slice sk 32 64);
    HC.roundtrip (DH.client_x_part client);
    assert (HC.ok_cpub f cp);
    assert (HI.cshared f cs cp == DH.x_half f (DH.server_private_x sk) (DH.client_x_part client))
#pop-options

let width_ne_init (f:X.functions) (y:nat)
  : Lemma (requires DH.initiator_ok f y) (ensures HC.width y == 1216) = ()

let width_ne_resp (f:X.functions) (y:nat)
  : Lemma (requires DH.responder_ok f y) (ensures HC.width y == 2336) = ()

#push-options "--z3rlimit 20"
let case_96 (f:X.functions{X.realizes f}) (x y e:nat)
  : Lemma (requires HC.width e == 96 /\ HI.good f x e /\
        (HG.db f).Core.group x == (HG.db f).Core.group y)
      (ensures (HG.db f).Core.shared e y == (HG.dh f).Core.shared e y /\
        (HG.db f).Core.trusted x y == (HG.dh f).Core.trusted x y)
  = good_96 f x e;
    group_hybrid f x y;
    assert (HC.kind e == R.InitSeed);
    if DH.initiator_ok f y then begin
      width_ne_init f y;
      MDH.mismatched_constant f f.X.kem true e y
    end else begin
      resp_role f y;
      width_ne_resp f y;
      client_pair f e y
    end
#pop-options

#push-options "--z3rlimit 20"
let case_64 (f:X.functions{X.realizes f}) (x y e:nat)
  : Lemma (requires HC.width e == 64 /\ HI.good f x e /\
        (HG.db f).Core.group x == (HG.db f).Core.group y)
      (ensures (HG.db f).Core.shared e y == (HG.dh f).Core.shared e y /\
        (HG.db f).Core.trusted x y == (HG.dh f).Core.trusted x y)
  = good_64 f x e;
    let x0 = DH.initiator_of x in
    group_hybrid f x0 y;
    assert (HC.kind e == R.RespSeed);
    resp_role f x;
    if DH.initiator_ok f y then begin
      server_pair f e y
    end else begin
      resp_role f y;
      width_ne_resp f y;
      MDH.mismatched_constant f f.X.kem true e y
    end
#pop-options

(* ---------------------------------------------------------------------- *)
(* The Combine side conditions.                                            *)

let comb_case (f:X.functions{X.realizes f}) (x y e:nat)
  : Lemma (requires HI.comb_ok f x y /\ HI.good f x e)
      (ensures
        (((HG.db f).Core.group x = (HG.db f).Core.group y) ==
          ((HG.dh f).Core.group x = (HG.dh f).Core.group y)) /\
        ((HG.db f).Core.group x = (HG.db f).Core.group y ==>
          (HG.db f).Core.shared e y == (HG.dh f).Core.shared e y /\
          (forall (e':nat). HI.good f y e' ==>
            (HG.db f).Core.trusted x y == (HG.dh f).Core.trusted x y)))
  = good_group f x e;
    group_rel f y;
    if (HG.db f).Core.group x = (HG.db f).Core.group y then begin
      if HC.width e = 32 then case_32 f x y e
      else if HC.width e = 96 then case_96 f x y e
      else case_64 f x y e
    end

let comb_match_at (f:X.functions{X.realizes f}) (x y:nat)
  : Lemma (requires HI.comb_ok f x y) (ensures T.comb_match (HG.db f) (HG.dh f) (HI.good f) x y)
  = introduce forall (e:nat). HI.good f x e ==>
      (((HG.db f).Core.group x = (HG.db f).Core.group y) ==
        ((HG.dh f).Core.group x = (HG.dh f).Core.group y)) /\
      ((HG.db f).Core.group x = (HG.db f).Core.group y ==>
        (HG.db f).Core.shared e y == (HG.dh f).Core.shared e y /\
        (forall (e':nat). HI.good f y e' ==>
          (HG.db f).Core.trusted x y == (HG.dh f).Core.trusted x y))
    with introduce _ ==> _ with comb_case f x y e;
    assert (T.comb_match (HG.db f) (HG.dh f) (HI.good f) x y)
      by (FStar.Tactics.norm [delta_only [`%T.comb_match]]; FStar.Tactics.smt ())

let comb_reject_at (f:X.functions) (x y:nat)
  : Lemma (requires not (HI.comb_ok f x y)) (ensures T.comb_reject (HG.db f) (HI.good f) x y)
  = assert (T.comb_reject (HG.db f) (HI.good f) x y)
      by (FStar.Tactics.norm [delta_only [`%T.comb_reject; `%HI.comb_ok; `%HG.db]];
          FStar.Tactics.smt ())
