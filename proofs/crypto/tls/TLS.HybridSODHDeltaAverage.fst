module TLS.HybridSODHDeltaAverage

(* The decryption-failure (delta) hop with average-case delta.

   Theorem [delta_hop_avg]: for an SODH adversary making at most n queries,
     |Pr[SODH_b(record h) -> 1] - Pr[Checked_b(h) -> 1]| <= n * (n * delta)
   when the failure probability averaged over honest key generation is at
   most delta ([TLS.HybridSODHCCAAverage.delta_average]).

   Proof: the run is instrumented with a ghost log of exponent writes
   (TLS.HybridSODHDeltaLog).  The potential is the total failure
   probability of the initiator KEM seeds written so far.  A responder
   Generate for initiator x aborts in the checked game with probability
   fp(seed of x) <= potential; an initiator Generate grows the potential by
   delta in expectation; nothing else writes exponents.
   (TLS.HybridSODHPotential.potential_loss.) *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module G = SSProve.Game
module P = SSProve.Projection
module A = SSProve.Access
module QB = SSProve.QueryBound
module B = TLS.Components
module H = TLS.Handles
module K = TLS.Store
module C = TLS.Crypto
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module KG = TLS.KEMGames
module R = TLS.HybridSODHRecord
module HC = TLS.HybridSODHCorrectness
module Dom = TLS.HybridSODHDomination
module PJ = TLS.HybridSODHProjection
module SL = TLS.HybridSODHSimLaw
module Pot = TLS.HybridSODHPotential
module CA = TLS.HybridSODHCCAAverage
module DL = TLS.HybridSODHDeltaLog

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* ---------------------------------------------------------------------- *)
(* Potential.                                                               *)

let w (h:R.hybrid) (x e:nat) : real =
  if h.R.codec.R.role x = R.Init && h.R.codec.R.kind e = R.InitSeed
  then R.failure_probability h.R.kem (h.R.codec.R.init_kseed e) else 0.0R

let w_nonneg (h:R.hybrid) (x e:nat) : Lemma (0.0R <=. w h x e)
  = CA.fp_nonneg h.R.kem (h.R.codec.R.init_kseed e)

let rec phi_l (h:R.hybrid) (l:list (nat & nat)) : Tot real (decreases l) =
  match l with
  | [] -> 0.0R
  | (x,e)::rest -> w h x e +. phi_l h rest

let rec phi_l_nonneg (h:R.hybrid) (l:list (nat & nat))
  : Lemma (ensures 0.0R <=. phi_l h l) (decreases l)
  = match l with
    | [] -> ()
    | (x,e)::rest -> w_nonneg h x e; phi_l_nonneg h rest

let rec phi_l_snoc (h:R.hybrid) (l:list (nat & nat)) (x e:nat)
  : Lemma (ensures phi_l h (L.append l [(x,e)]) == phi_l h l +. w h x e) (decreases l)
  = match l with
    | [] -> ()
    | _::rest -> phi_l_snoc h rest x e

let phi (h:R.hybrid) (st:DL.istate) : real = phi_l h (snd st)

let phi_nonneg (h:R.hybrid) (st:DL.istate) : Lemma (0.0R <=. phi h st)
  = phi_l_nonneg h (snd st)

let ok_at (h:R.hybrid) (st:DL.istate) (x:nat) : prop =
  match (fst st).B.exponents x with
  | Some ex -> w h x ex <=. phi h st
  | None -> True

let inv (h:R.hybrid) (st:DL.istate) : prop = forall (x:nat). ok_at h st x

let inv_initial (h:R.hybrid) : Lemma (inv h (B.initial, [])) = ()

let write_phi (h:R.hybrid) (st:DL.istate) (y e:nat)
  : Lemma (phi h (DL.write_st st y e) == phi h st +. w h y e)
  = phi_l_snoc h (snd st) y e

let inv_write (h:R.hybrid) (st:DL.istate) (y e:nat)
  : Lemma (requires inv h st) (ensures inv h (DL.write_st st y e))
  = write_phi h st y e;
    w_nonneg h y e;
    phi_nonneg h st;
    let aux (x:nat) : Lemma (ok_at h (DL.write_st st y e) x)
      = assert ((fst (DL.write_st st y e)).B.exponents x ==
          (if x = y then Some e else (fst st).B.exponents x));
        assert (ok_at h st x) in
    FStar.Classical.forall_intro aux

let inv_frame (#a:Type0) (h:R.hybrid) (st:DL.istate) (z:E.result (a & DL.istate))
  : Lemma (requires inv h st /\ DL.ifr st z)
      (ensures Pot.inv_at (inv h) z /\ Pot.phi_at (phi h) z <=. phi h st)
  = match z with
    | E.Win -> phi_nonneg h st
    | E.Normal vs ->
      let aux (x:nat) : Lemma (ok_at h (snd vs) x) = assert (ok_at h st x) in
      FStar.Classical.forall_intro aux

(* ---------------------------------------------------------------------- *)
(* Code that writes no exponents.                                           *)

let frame_step (p:C.primitives) (h:R.hybrid) (#a:Type0) (c:O.code B.request B.response a)
  (st:DL.istate) (delta:real) (m:nat) (g g':E.result (a & DL.istate) -> Tot real)
  : Lemma (requires A.uses c DL.no_write /\ inv h st /\ 0.0R <=. delta /\
        Pot.cont_ok (inv h) (phi h) delta m g g')
      (ensures D.expect (E.run c (DL.istep p) st) g <=.
               D.expect (E.run c (DL.istep p) st) g' +. Pot.bnd (phi h) delta (m+1) st)
  = let d = E.run c (DL.istep p) st in
    DL.run_frame p c st;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (inv_frame #a h st));
    D.supported_mono d (DL.ifr st) (Pot.inv_at (inv h));
    phi_nonneg h st;
    Pot.mono_on d (DL.ifr st) (Pot.phi_at (phi h)) (Pot.const_fn (phi h st));
    Pot.expect_const d (phi h st);
    FStar.Classical.forall_intro (phi_nonneg h);
    Pot.same_growth d (inv h) (phi h) delta m g g' st

(* ---------------------------------------------------------------------- *)
(* Generate under the instrumented handler.                                 *)

let gen_val (h:R.hybrid) (g:nat) (st:DL.istate) (f:E.result (nat & DL.istate) -> Tot real) (e:nat)
  : real =
  let y = (R.record h).Core.public_share g e in
  if (R.record h).Core.origin y <> g then 0.0R
  else f (E.Normal (y, DL.write_st st y e))

let gen_write (dh:Core.dh) (g e:nat) : O.code B.request B.response nat =
  O.Call (B.WriteExponent (dh.Core.public_share g e) e) (fun _ -> O.Ret (dh.Core.public_share g e))

let gen_write_eq (dh:Core.dh) (g e:nat)
  : Lemma (HC.generate_rest dh g e ==
      (if dh.Core.origin (dh.Core.public_share g e) <> g then O.Fail else gen_write dh g e))
  = assert (HC.generate_rest dh g e ==
      (if dh.Core.origin (dh.Core.public_share g e) <> g then O.Fail else gen_write dh g e))
      by (FStar.Tactics.norm [delta_only [`%HC.generate_rest; `%gen_write]]; FStar.Tactics.trefl ())

let gen_write_run (p:C.primitives) (dh:Core.dh) (g e:nat) (st:DL.istate)
  : Lemma (E.run (gen_write dh g e) (DL.istep p) st ==
      E.bind (DL.istep p (B.WriteExponent (dh.Core.public_share g e) e) st)
        (fun ys -> D.Return (E.Normal (dh.Core.public_share g e, snd ys))))
  = assert (E.run (gen_write dh g e) (DL.istep p) st ==
      E.bind (DL.istep p (B.WriteExponent (dh.Core.public_share g e) e) st)
        (fun ys -> D.Return (E.Normal (dh.Core.public_share g e, snd ys))))
      by (FStar.Tactics.norm [delta_only [`%gen_write; `%E.run]; iota; zeta]; FStar.Tactics.trefl ())

let gen_rest_run (p:C.primitives) (h:R.hybrid) (g:nat) (st:DL.istate)
  (f:E.result (nat & DL.istate) -> Tot real) (e:nat)
  : Lemma (D.expect (E.run (HC.generate_rest (R.record h) g e) (DL.istep p) st) f ==
           gen_val h g st f e)
  = let dh = R.record h in
    let y = dh.Core.public_share g e in
    gen_write_eq dh g e;
    if dh.Core.origin y <> g then ()
    else begin
      gen_write_run p dh g e st;
      DL.istep_write p y e st
    end

let gen_run (p:C.primitives) (h:R.hybrid) (g:nat) (st:DL.istate)
  (f:E.result (nat & DL.istate) -> Tot real)
  : Lemma (D.expect (E.run (Core.generate (R.record h) g) (DL.istep p) st) f ==
           D.expect ((R.record h).Core.sample_exponent g) (gen_val h g st f))
  = let dh = R.record h in
    HC.generate_unfold dh g;
    E.run_sample_bind (dh.Core.sample_exponent g) (HC.generate_rest dh g) (DL.istep p) st f;
    FStar.Classical.forall_intro (gen_rest_run p h g st f);
    D.expect_ext (dh.Core.sample_exponent g)
      (fun e -> D.expect (E.run (HC.generate_rest dh g e) (DL.istep p) st) f)
      (gen_val h g st f)

let bad_st (h:R.hybrid) (g:nat) (st:DL.istate) (e:nat) : bool =
  HC.bad h (HC.target h g) ((fst st).B.exponents (HC.target h g)) e

let chk_val (h:R.hybrid) (g:nat) (st:DL.istate) (f:E.result (nat & DL.istate) -> Tot real) (e:nat)
  : real =
  if bad_st h g st e then 0.0R else gen_val h g st f e

let chk_rest_eq (p:C.primitives) (h:R.hybrid) (g e:nat) (st:DL.istate)
  : Lemma (E.run (HC.checked_rest h g e) (DL.istep p) st ==
      E.bind (DL.istep p (B.ReadExponent (HC.target h g)) st)
        (fun ys -> E.run (if HC.bad h (HC.target h g) (fst ys) e then O.Fail
                          else HC.generate_rest (R.record h) g e) (DL.istep p) (snd ys)))
  = assert (E.run (HC.checked_rest h g e) (DL.istep p) st ==
      E.bind (DL.istep p (B.ReadExponent (HC.target h g)) st)
        (fun ys -> E.run (if HC.bad h (HC.target h g) (fst ys) e then O.Fail
                          else HC.generate_rest (R.record h) g e) (DL.istep p) (snd ys)))
      by (FStar.Tactics.norm [delta_only [`%HC.checked_rest]; zeta]; FStar.Tactics.trefl ())

let chk_rest_run (p:C.primitives) (h:R.hybrid) (g:nat) (st:DL.istate)
  (f:E.result (nat & DL.istate) -> Tot real) (e:nat)
  : Lemma (D.expect (E.run (HC.checked_rest h g e) (DL.istep p) st) f == chk_val h g st f e)
  = let x = HC.target h g in
    chk_rest_eq p h g e st;
    DL.istep_read p x st;
    gen_rest_run p h g st f e

let chk_run (p:C.primitives) (h:R.hybrid) (g:nat) (st:DL.istate)
  (f:E.result (nat & DL.istate) -> Tot real)
  : Lemma (requires R.responder_group h.R.codec g)
      (ensures D.expect (E.run (HC.checked_generate h g) (DL.istep p) st) f ==
           D.expect ((R.record h).Core.sample_exponent g) (chk_val h g st f))
  = let dh = R.record h in
    assert (HC.checked_generate h g ==
      O.bind #B.request #B.response #nat #nat (O.sample (dh.Core.sample_exponent g)) (HC.checked_rest h g));
    E.run_sample_bind (dh.Core.sample_exponent g) (HC.checked_rest h g) (DL.istep p) st f;
    FStar.Classical.forall_intro (chk_rest_run p h g st f);
    D.expect_ext (dh.Core.sample_exponent g)
      (fun e -> D.expect (E.run (HC.checked_rest h g e) (DL.istep p) st) f)
      (chk_val h g st f)

(* ---------------------------------------------------------------------- *)
(* Weight growth and bad-event probability.                                 *)

let gw (h:R.hybrid) (g e:nat) : real = w h ((R.record h).Core.public_share g e) e

let init_weight (h:R.hybrid) (k cs:nat)
  : Lemma (requires R.codec_laws h.R.codec)
      (ensures gw h h.R.codec.R.init_group (R.init_exponent h k cs) == R.failure_probability h.R.kem k)
  = R.generate_init h (R.init_exponent h k cs)

let init_inner (h:R.hybrid) (k:nat) : real =
  D.expect (R.init_dist h k) (gw h h.R.codec.R.init_group)

let init_inner_bound (h:R.hybrid) (k:nat)
  : Lemma (requires R.codec_laws h.R.codec)
      (ensures init_inner h k <=. R.failure_probability h.R.kem k)
  = let cl = h.R.classical.R.csample in
    let v = R.failure_probability h.R.kem k in
    CA.fp_nonneg h.R.kem k;
    D.expect_map cl (R.init_exponent h k) (gw h h.R.codec.R.init_group);
    FStar.Classical.forall_intro (FStar.Classical.move_requires (init_weight h k));
    D.expect_ext cl (fun cs -> gw h h.R.codec.R.init_group (R.init_exponent h k cs)) (Pot.const_fn v);
    Pot.expect_const cl v

let gw_bound (h:R.hybrid) (g:nat) (delta:real)
  : Lemma (requires R.codec_laws h.R.codec /\ CA.delta_average h.R.kem delta)
      (ensures D.expect ((R.record h).Core.sample_exponent g) (gw h g) <=. delta)
  = CA.average_nonneg h.R.kem delta;
    let c = h.R.codec in
    if g = c.R.init_group then begin
      assert ((R.record h).Core.sample_exponent g == D.bind h.R.kem.KG.keygen (R.init_dist h));
      D.expect_bind h.R.kem.KG.keygen (R.init_dist h) (gw h g);
      D.expect_ext h.R.kem.KG.keygen (fun k -> D.expect (R.init_dist h k) (gw h g)) (init_inner h);
      FStar.Classical.forall_intro (FStar.Classical.move_requires (init_inner_bound h));
      Pot.mono_all h.R.kem.KG.keygen (init_inner h) (R.failure_probability h.R.kem)
    end else begin
      let zero (e:nat) : Lemma (gw h g e == Pot.const_fn 0.0R e) =
        if R.responder_group c g then R.generate_resp h (g - c.R.base) e
        else R.generated_other h g e in
      FStar.Classical.forall_intro zero;
      D.expect_ext ((R.record h).Core.sample_exponent g) (gw h g) (Pot.const_fn 0.0R);
      Pot.expect_const ((R.record h).Core.sample_exponent g) 0.0R
    end

let wst (h:R.hybrid) (x:nat) (stored:option nat) : real =
  match stored with Some ex -> w h x ex | None -> 0.0R

let coins_bound_avg (h:R.hybrid) (x:nat) (stored:option nat)
  : Lemma (requires h.R.codec.R.role x == R.Init)
      (ensures D.probability h.R.kem.KG.coins (HC.bad_coins h x stored) <=. wst h x stored)
  = match stored with
    | Some ex ->
      if h.R.codec.R.kind ex = R.InitSeed &&
         h.R.kem.KG.encapsulation_key (h.R.codec.R.init_kseed ex) = h.R.codec.R.init_ek x
      then R.failure_probability_eq h.R.kem (h.R.codec.R.init_kseed ex) (HC.bad_coins h x stored)
      else begin
        w_nonneg h x ex;
        HC.zero_probability h.R.kem.KG.coins (HC.bad_coins h x stored) (wst h x stored)
      end
    | None -> HC.zero_probability h.R.kem.KG.coins (HC.bad_coins h x stored) 0.0R

let bad_ind2 (h:R.hybrid) (x:nat) (stored:option nat) (e:nat) : real =
  if HC.bad h x stored e then 1.0R else 0.0R

let bad_probability_avg (h:R.hybrid) (g:nat) (stored:option nat)
  : Lemma
      (requires R.codec_laws h.R.codec /\ R.responder_group h.R.codec g)
      (ensures D.expect ((R.record h).Core.sample_exponent g)
                 (bad_ind2 h (HC.target h g) stored) <=. wst h (HC.target h g) stored)
  = D.expect_ext ((R.record h).Core.sample_exponent g) (bad_ind2 h (HC.target h g) stored)
      (D.indicator (HC.bad h (HC.target h g) stored));
    HC.responder_exponent h g;
    D.expect_bind h.R.kem.KG.coins (R.resp_dist h) (D.indicator (HC.bad h (HC.target h g) stored));
    FStar.Classical.forall_intro (FStar.Classical.move_requires (HC.inner_bound h (HC.target h g) stored));
    D.supported_all h.R.kem.KG.coins (fun co ->
      D.probability (R.resp_dist h co) (HC.bad h (HC.target h g) stored) <=.
      D.indicator (HC.bad_coins h (HC.target h g) stored) co);
    D.expect_mono h.R.kem.KG.coins
      (fun co -> D.probability (R.resp_dist h co) (HC.bad h (HC.target h g) stored))
      (D.indicator (HC.bad_coins h (HC.target h g) stored));
    coins_bound_avg h (HC.target h g) stored

(* ---------------------------------------------------------------------- *)
(* Arithmetic.                                                              *)

let mul_le (c a b:real) : Lemma (requires 0.0R <=. c /\ a <=. b) (ensures c *. a <=. c *. b) = ()

let bnd_shift (h:R.hybrid) (delta:real) (m:nat) (st st':DL.istate) (wv:real)
  : Lemma (requires phi h st' == phi h st +. wv)
      (ensures Pot.bnd (phi h) delta m st' == Pot.bnd (phi h) delta m st +. of_int m *. wv)
  = ()

let bnd_grow (h:R.hybrid) (delta:real) (m:nat) (st:DL.istate)
  : Lemma (requires 0.0R <=. delta)
      (ensures Pot.bnd (phi h) delta m st +. of_int m *. delta <=. Pot.bnd (phi h) delta (m+1) st)
  = phi_nonneg h st;
    Pot.bnd_step (phi h) delta m st;
    mul_le (of_int m) 0.0R delta;
    assert (Pot.bnd (phi h) delta (m+1) st ==
      of_int m *. phi h st +. phi h st +. of_int m *. of_int m *. delta +. 2.0R *. of_int m *. delta +. delta);
    assert (Pot.bnd (phi h) delta m st == of_int m *. phi h st +. of_int m *. of_int m *. delta)

(* ---------------------------------------------------------------------- *)
(* Generate.                                                                *)

let scaled_gw (h:R.hybrid) (g:nat) (m:nat) (e:nat) : real = of_int m *. gw h g e

let same_pointwise (h:R.hybrid) (g:nat) (st:DL.istate) (delta:real) (m:nat)
  (gg gg':E.result (nat & DL.istate) -> Tot real) (e:nat)
  : Lemma (requires inv h st /\ 0.0R <=. delta /\ Pot.cont_ok (inv h) (phi h) delta m gg gg')
      (ensures gen_val h g st gg e <=.
               gen_val h g st gg' e +. scaled_gw h g m e +. Pot.bnd (phi h) delta m st)
  = let y = (R.record h).Core.public_share g e in
    phi_nonneg h st;
    Pot.bnd_nonneg (phi h) delta m st;
    w_nonneg h y e;
    mul_le (of_int m) 0.0R (gw h g e);
    if (R.record h).Core.origin y <> g then ()
    else begin
      let st' = DL.write_st st y e in
      inv_write h st y e;
      write_phi h st y e;
      bnd_shift h delta m st st' (w h y e);
      assert (Pot.inv_at (inv h) (E.Normal #(nat & DL.istate) (y, st')))
    end

let gen_same_step (p:C.primitives) (h:R.hybrid) (g:nat) (st:DL.istate) (delta:real) (m:nat)
  (gg gg':E.result (nat & DL.istate) -> Tot real)
  : Lemma (requires R.codec_laws h.R.codec /\ CA.delta_average h.R.kem delta /\
        inv h st /\ Pot.cont_ok (inv h) (phi h) delta m gg gg')
      (ensures D.expect (E.run (Core.generate (R.record h) g) (DL.istep p) st) gg <=.
               D.expect (E.run (Core.generate (R.record h) g) (DL.istep p) st) gg' +.
               Pot.bnd (phi h) delta (m+1) st)
  = let d = (R.record h).Core.sample_exponent g in
    CA.average_nonneg h.R.kem delta;
    gen_run p h g st gg;
    gen_run p h g st gg';
    phi_nonneg h st;
    Pot.bnd_nonneg (phi h) delta m st;
    FStar.Classical.forall_intro (FStar.Classical.move_requires
      (same_pointwise h g st delta m gg gg'));
    Pot.bad_growth d (gen_val h g st gg) (gen_val h g st gg') (scaled_gw h g m)
      (Pot.bnd (phi h) delta m st);
    Pot.scale_split d (scaled_gw h g m) (gw h g) (of_int m);
    gw_bound h g delta;
    mul_le (of_int m) (D.expect d (gw h g)) delta;
    bnd_grow h delta m st

let bad_ind (h:R.hybrid) (g:nat) (st:DL.istate) (e:nat) : real =
  if bad_st h g st e then 1.0R else 0.0R

let ok_wst (h:R.hybrid) (st:DL.istate) (x:nat)
  : Lemma (requires ok_at h st x) (ensures wst h x ((fst st).B.exponents x) <=. phi h st)
  = phi_nonneg h st

let resp_bad_bound (h:R.hybrid) (g:nat) (st:DL.istate)
  : Lemma (requires R.codec_laws h.R.codec /\ R.responder_group h.R.codec g /\ inv h st)
      (ensures D.expect ((R.record h).Core.sample_exponent g) (bad_ind h g st) <=. phi h st)
  = let x = HC.target h g in
    let stored = (fst st).B.exponents x in
    D.expect_ext ((R.record h).Core.sample_exponent g) (bad_ind h g st) (bad_ind2 h x stored);
    bad_probability_avg h g stored;
    ok_wst h st x

let resp_pointwise (h:R.hybrid) (g:nat) (st:DL.istate) (delta:real) (m:nat)
  (gg gg':E.result (nat & DL.istate) -> Tot real) (e:nat)
  : Lemma (requires R.codec_laws h.R.codec /\ R.responder_group h.R.codec g /\
        inv h st /\ 0.0R <=. delta /\ Pot.cont_ok (inv h) (phi h) delta m gg gg')
      (ensures gen_val h g st gg e <=.
               chk_val h g st gg' e +. bad_ind h g st e +. Pot.bnd (phi h) delta m st)
  = let y = (R.record h).Core.public_share g e in
    phi_nonneg h st;
    Pot.bnd_nonneg (phi h) delta m st;
    if (R.record h).Core.origin y <> g then ()
    else begin
      let st' = DL.write_st st y e in
      R.generate_resp h (g - h.R.codec.R.base) e;
      assert (w h y e == 0.0R);
      inv_write h st y e;
      write_phi h st y e;
      bnd_shift h delta m st st' (w h y e);
      assert (Pot.inv_at (inv h) (E.Normal #(nat & DL.istate) (y, st')))
    end

let gen_resp_step (p:C.primitives) (h:R.hybrid) (g:nat) (st:DL.istate) (delta:real) (m:nat)
  (gg gg':E.result (nat & DL.istate) -> Tot real)
  : Lemma (requires R.codec_laws h.R.codec /\ R.responder_group h.R.codec g /\ 0.0R <=. delta /\
        inv h st /\ Pot.cont_ok (inv h) (phi h) delta m gg gg')
      (ensures D.expect (E.run (Core.generate (R.record h) g) (DL.istep p) st) gg <=.
               D.expect (E.run (HC.checked_generate h g) (DL.istep p) st) gg' +.
               Pot.bnd (phi h) delta (m+1) st)
  = let d = (R.record h).Core.sample_exponent g in
    let x = HC.target h g in
    let stored = (fst st).B.exponents x in
    gen_run p h g st gg;
    chk_run p h g st gg';
    phi_nonneg h st;
    Pot.bnd_nonneg (phi h) delta m st;
    FStar.Classical.forall_intro (FStar.Classical.move_requires
      (resp_pointwise h g st delta m gg gg'));
    Pot.bad_growth d (gen_val h g st gg) (chk_val h g st gg') (bad_ind h g st)
      (Pot.bnd (phi h) delta m st);
    resp_bad_bound h g st;
    Pot.bnd_step (phi h) delta m st;
    let a = D.expect d (gen_val h g st gg) in
    let b = D.expect d (chk_val h g st gg') in
    assert (a <=. b +. D.expect d (bad_ind h g st) +. Pot.bnd (phi h) delta m st);
    assert (a <=. b +. Pot.bnd (phi h) delta (m+1) st)

(* ---------------------------------------------------------------------- *)
(* All SODH requests.                                                       *)

let combine_set (dh:Core.dh) (x y e:nat) (other:option nat) : O.code B.request B.response H.handle =
  O.invoke (B.Set DH None (H.dh_handle x y) (Some? other && dh.Core.trusted x y)
    {K.algorithm=None; K.value=dh.Core.shared e y})

let combine_inner (dh:Core.dh) (x y:nat) (exponent:option nat) : O.code B.request B.response H.handle =
  match exponent with
  | None -> O.Fail
  | Some e -> O.Call (B.ReadExponent y) (combine_set dh x y e)

let combine_eq (dh:Core.dh) (x y:nat)
  : Lemma (Core.combine dh x y ==
      (if dh.Core.group x <> dh.Core.group y then O.Fail
       else O.Call (B.ReadExponent x) (combine_inner dh x y)))
  = assert (Core.combine dh x y ==
      (if dh.Core.group x <> dh.Core.group y then O.Fail
       else O.Call (B.ReadExponent x) (combine_inner dh x y)))
      by (FStar.Tactics.norm [delta_only [`%Core.combine; `%combine_inner; `%combine_set]]; FStar.Tactics.trefl ())

let combine_uses (dh:Core.dh) (x y:nat) : Lemma (A.uses (Core.combine dh x y) DL.no_write)
  = combine_eq dh x y;
    let set_ok (e:nat) (other:option nat) : Lemma (A.uses (combine_set dh x y e other) DL.no_write)
      = A.invoke #B.request #B.response (B.Set DH None (H.dh_handle x y) (Some? other && dh.Core.trusted x y)
          {K.algorithm=None; K.value=dh.Core.shared e y}) DL.no_write in
    let inner_ok (exponent:option nat) : Lemma (A.uses (combine_inner dh x y exponent) DL.no_write)
      = match exponent with
        | None -> ()
        | Some e -> A.call (B.ReadExponent y) (combine_set dh x y e) DL.no_write (set_ok e) in
    if dh.Core.group x <> dh.Core.group y then ()
    else A.call (B.ReadExponent x) (combine_inner dh x y) DL.no_write inner_ok

unfold let real_impl (h:R.hybrid) (ml:nat) (bit:bool) = PG.sodh_implementation (R.record h) ml bit
unfold let chk_impl (h:R.hybrid) (ml:nat) (bit:bool) = HC.checked_implementation h ml bit

let ilifted (p:C.primitives)
  (impl:(q:PG.sodh_request -> O.code B.request B.response (PG.sodh_response q)))
  : E.handler PG.sodh_request PG.sodh_response DL.istate =
  fun q st -> E.run (impl q) (DL.istep p) st

let combine_real (h:R.hybrid) (ml:nat) (bit:bool) (x y:nat)
  : Lemma (real_impl h ml bit (PG.CombineDH x y) == Core.combine (R.record h) x y)
  = assert (real_impl h ml bit (PG.CombineDH x y) == Core.combine (R.record h) x y)
        by (FStar.Tactics.norm [delta_only [`%real_impl; `%PG.sodh_implementation; `%Core.implementation]; iota; zeta];
            FStar.Tactics.trefl ())

let other_uses (h:R.hybrid) (ml:nat) (bit:bool) (q:PG.sodh_request)
  : Lemma (requires not (PG.GenerateDH? q))
      (ensures A.uses (real_impl h ml bit q) DL.no_write /\ chk_impl h ml bit q == real_impl h ml bit q)
  = match q with
    | PG.CombineDH x y ->
      combine_real h ml bit x y;
      combine_uses (R.record h) x y
    | _ ->
      SL.uses_local h ml bit q;
      DL.uses_mono (real_impl h ml bit q) PJ.frame_allowed DL.no_write

let request_step (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool) (delta:real)
  (q:PG.sodh_request) (st:DL.istate) (m:nat)
  (gg gg':E.result (PG.sodh_response q & DL.istate) -> Tot real)
  : Lemma (requires R.codec_laws h.R.codec /\ CA.delta_average h.R.kem delta /\
        inv h st /\ Pot.cont_ok (inv h) (phi h) delta m gg gg')
      (ensures D.expect (ilifted p (real_impl h ml bit) q st) gg <=.
               D.expect (ilifted p (chk_impl h ml bit) q st) gg' +. Pot.bnd (phi h) delta (m+1) st)
  = CA.average_nonneg h.R.kem delta;
    match q with
    | PG.GenerateDH g ->
      HC.generate_request h ml bit g;
      if R.responder_group h.R.codec g then gen_resp_step p h g st delta m gg gg'
      else gen_same_step p h g st delta m gg gg'
    | _ ->
      other_uses h ml bit q;
      frame_step p h (real_impl h ml bit q) st delta m gg gg'

let potential_raw (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool) (delta:real)
  : Lemma (requires R.codec_laws h.R.codec /\ CA.delta_average h.R.kem delta)
      (ensures forall (q:PG.sodh_request) (st:DL.istate) (m:nat)
      (gg gg':E.result (PG.sodh_response q & DL.istate) -> Tot real).
      (inv h st /\ Pot.cont_ok (inv h) (phi h) delta m gg gg') ==>
      D.expect (ilifted p (real_impl h ml bit) q st) gg <=.
      D.expect (ilifted p (chk_impl h ml bit) q st) gg' +. Pot.bnd (phi h) delta (m+1) st)
  = introduce forall (q:PG.sodh_request) (st:DL.istate) (m:nat)
      (gg gg':E.result (PG.sodh_response q & DL.istate) -> Tot real).
      (inv h st /\ Pot.cont_ok (inv h) (phi h) delta m gg gg') ==>
      D.expect (ilifted p (real_impl h ml bit) q st) gg <=.
      D.expect (ilifted p (chk_impl h ml bit) q st) gg' +. Pot.bnd (phi h) delta (m+1) st
    with introduce _ ==> _
    with request_step p h ml bit delta q st m gg gg'

let potential (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool) (delta:real)
  : Lemma (requires R.codec_laws h.R.codec /\ CA.delta_average h.R.kem delta)
      (ensures Pot.potential_step (ilifted p (chk_impl h ml bit)) (ilifted p (real_impl h ml bit))
        (inv h) (phi h) delta)
  = potential_raw p h ml bit delta;
    assert (Pot.potential_step (ilifted p (chk_impl h ml bit)) (ilifted p (real_impl h ml bit))
        (inv h) (phi h) delta)
      by (FStar.Tactics.norm [delta_only [`%Pot.potential_step]]; FStar.Tactics.smt ())

(* Masses under the instrumented and the original handler agree. *)
let forget_mass (p:C.primitives)
  (impl:(q:PG.sodh_request -> O.code B.request B.response (PG.sodh_response q)))
  (adversary:O.code PG.sodh_request PG.sodh_response bool)
  : Lemma (D.mass (E.run adversary (ilifted p impl) (B.initial, [])) ==
           D.mass (E.run adversary (fun x st -> E.run (impl x) (HC.core_step p) st) B.initial))
  = let left : E.handler PG.sodh_request PG.sodh_response B.state =
      fun x st -> E.run (impl x) (HC.core_step p) st in
    let law (q:PG.sodh_request) (st:DL.istate)
      (test:E.result (PG.sodh_response q & B.state) -> Tot real)
      : Lemma (D.expect (ilifted p impl q st) (fun x -> test (P.result fst x)) ==
               D.expect (left q (fst st)) test)
      = DL.run_forget p (impl q) st test in
    P.run adversary left (ilifted p impl) fst law (B.initial, []) (fun _ -> 1.0R);
    D.expect_ext (E.run adversary (ilifted p impl) (B.initial, []))
      (fun x -> (fun (_:E.result (bool & B.state)) -> 1.0R) (P.result fst x)) (fun _ -> 1.0R)

let avg_removal (p:C.primitives)
  (impl' impl:(q:PG.sodh_request -> O.code B.request B.response (PG.sodh_response q)))
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool) (bound:real)
  : Lemma
      (requires
        Dom.handler_dominated (fun x st -> E.run (impl' x) (HC.core_step p) st)
          (fun x st -> E.run (impl x) (HC.core_step p) st) /\
        D.mass (E.run adversary (ilifted p impl) (B.initial, [])) <=.
        D.mass (E.run adversary (ilifted p impl') (B.initial, [])) +. bound)
      (ensures G.indistinguishable
        (E.observe (O.link adversary impl) (HC.core_step p) (D.Return B.initial) on_win)
        (E.observe (O.link adversary impl') (HC.core_step p) (D.Return B.initial) on_win)
        (fun b -> b) bound)
  = let h' : E.handler PG.sodh_request PG.sodh_response B.state =
      fun x st -> E.run (impl' x) (HC.core_step p) st in
    let h : E.handler PG.sodh_request PG.sodh_response B.state =
      fun x st -> E.run (impl x) (HC.core_step p) st in
    E.observe_link adversary impl (HC.core_step p) B.initial on_win (D.indicator (fun b -> b));
    E.observe_link adversary impl' (HC.core_step p) B.initial on_win (D.indicator (fun b -> b));
    Dom.observe_dominated adversary h' h B.initial on_win;
    Dom.observe_mass adversary h' B.initial on_win;
    Dom.observe_mass adversary h B.initial on_win;
    forget_mass p impl adversary;
    forget_mass p impl' adversary;
    Dom.gap_of_removal (E.observe adversary h' (D.Return B.initial) on_win)
      (E.observe adversary h (D.Return B.initial) on_win) (fun b -> b)

let mass_loss (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (delta:real) (n:nat)
  : Lemma
      (requires R.codec_laws h.R.codec /\ CA.delta_average h.R.kem delta /\
        QB.bounded adversary n)
      (ensures D.mass (E.run adversary (ilifted p (real_impl h ml bit)) (B.initial, [])) <=.
        D.mass (E.run adversary (ilifted p (chk_impl h ml bit)) (B.initial, [])) +.
        of_int n *. (of_int n *. delta))
  = CA.average_nonneg h.R.kem delta;
    potential p h ml bit delta;
    FStar.Classical.forall_intro (phi_nonneg h);
    inv_initial h;
    Pot.potential_loss adversary (ilifted p (chk_impl h ml bit)) (ilifted p (real_impl h ml bit))
      (inv h) (phi h) delta n (B.initial, []);
    assert (Pot.bnd (phi h) delta n (B.initial, []) == of_int n *. (0.0R +. of_int n *. delta))

(* The average-case delta hop. *)
let delta_hop_avg (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool)
  (delta:real) (n:nat)
  : Lemma
      (requires R.codec_laws h.R.codec /\ CA.delta_average h.R.kem delta /\
        QB.bounded adversary n)
      (ensures G.indistinguishable
        (PG.sodh_observe p (R.record h) ml bit adversary on_win)
        (HC.checked_observe p h ml bit adversary on_win)
        (fun b -> b) (of_int n *. (of_int n *. delta)))
  = FStar.Classical.forall_intro_2 (HC.request_dominated p h ml bit);
    mass_loss p h ml bit adversary delta n;
    avg_removal p (chk_impl h ml bit) (real_impl h ml bit) adversary on_win
      (of_int n *. (of_int n *. delta))
