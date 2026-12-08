module Atlas.KeySchedule.HybridInstanceMain

(* The hybrid SODH theorem for the deployed X25519MLKEM768 record.

   [TLS.HybridTransferMain.hybrid_tls_secure_transfer] instantiated for
   db = [DH.pq_completion f] and the generic record [R.record (HI.hybrid f)]
   under the gate [HI.gate f]:
   - [correspond] discharges [T.correspond] (Generate: honest sampling and
     shares coincide, out-of-gate groups abort or produce no share of the
     group; Combine: groups, shared values and trust bits coincide on honest
     stored exponents);
   - the codec laws, [classical_injective] and [classical_agreement] of the
     generic theorem are discharged for X25519 on normalised addresses
     ([HybridCodec.laws], [HybridInstance.injective], [HybridInstance.agreement]).

   What remains are:
   - the X25519 facts [G.scalar_blind] (an existing bridge premise) and
     [HI.x25519_address_injective] (curve/twist separation, see its docstring);
   - the hardness, statistical and query-bound premises collected in
     [residual], all about the ML-KEM-768 KEM [HI.kem f] (key width 256 bits)
     and HMAC [p], for the filtered adversary [O.link a (T.filter (HI.gate f))]. *)

open FStar.Real
module D = SSProve.Distribution
module O = SSProve.Oracle
module G = SSProve.Game
module QB = SSProve.QueryBound
module C = TLS.Crypto
module KG = TLS.KEMGames
module DP = TLS.DualPRFGames
module DR = TLS.DualPRFCheckReduction
module R = TLS.HybridSODHRecord
module CC = TLS.HybridSODHCCA
module CA = TLS.HybridSODHCCAAverage
module GU = TLS.HybridSODHGuess
module MP = TLS.HybridSODHMainPlain
module TM = TLS.HybridTransferMain
module T = TLS.HybridTransfer
module X = Atlas.KeySchedule.X25519
module XG = Atlas.KeySchedule.X25519CurveGuard
module DH = Atlas.KeySchedule.DH
module HC = Atlas.KeySchedule.HybridCodec
module HI = Atlas.KeySchedule.HybridInstance
module HG = Atlas.KeySchedule.HybridInstanceGen
module HSh = Atlas.KeySchedule.HybridInstanceShares
module HCo = Atlas.KeySchedule.HybridInstanceComb

#set-options "--fuel 0 --ifuel 0 --z3rlimit 10"

(* ---------------------------------------------------------------------- *)
(* Correspondence.                                                          *)

let correspond (f:X.functions{X.realizes f})
  : Lemma (T.correspond (DH.pq_completion f) (R.record (HI.hybrid f)) (HI.gate f) (HI.good f))
  = introduce forall (g:nat).
      (HI.gen_ok f g ==> T.gen_match (HG.db f) (HG.dh f) (HI.good f) g) /\
      (not (HI.gen_ok f g) ==> T.gen_reject (HG.db f) g)
    with begin
      FStar.Classical.move_requires (HSh.gen_match_at f) g;
      FStar.Classical.move_requires (HSh.gen_reject_at f) g
    end;
    introduce forall (x y:nat).
      (HI.comb_ok f x y ==> T.comb_match (HG.db f) (HG.dh f) (HI.good f) x y) /\
      (not (HI.comb_ok f x y) ==> T.comb_reject (HG.db f) (HI.good f) x y)
    with begin
      FStar.Classical.move_requires (HCo.comb_match_at f x) y;
      FStar.Classical.move_requires (HCo.comb_reject_at f x) y
    end;
    assert (T.correspond (DH.pq_completion f) (R.record (HI.hybrid f)) (HI.gate f) (HI.good f))
      by (FStar.Tactics.norm [delta_only [`%T.correspond; `%HI.gate; `%HG.db; `%HG.dh]; iota];
          FStar.Tactics.smt ())

(* ---------------------------------------------------------------------- *)
(* The residual premises: hardness, statistics and query bounds.           *)

let filtered (f:X.functions) (a:O.code TLS.Core.request TLS.Core.response bool)
  : O.code TLS.Core.request TLS.Core.response bool =
  O.link a (T.filter (HI.gate f))

let sodh_adversary (p:C.primitives) (background:TLS.Components.policy) (parse:TLS.Check.transcript)
  (f:X.functions) (ml:nat) (a:O.code TLS.Core.request TLS.Core.response bool) (on_win:bool)
  : O.code TLS.PrimitiveGames.sodh_request TLS.PrimitiveGames.sodh_response bool =
  TLS.SODHReduction.adversary p background parse (R.record (HI.hybrid f)) ml (filtered f a) on_win

let residual (p:C.primitives) (background:TLS.Components.policy) (parse:TLS.Check.transcript)
  (f:X.functions) (ml:nat) (a:O.code TLS.Core.request TLS.Core.response bool) (on_win:bool)
  (delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21:real) (n n_check:nat) : prop =
  let h = HI.hybrid f in
  let adv = sodh_adversary p background parse f ml a on_win in
  CA.delta_average (HI.kem f) delta /\ GU.ek_min_entropy (HI.kem f) guess /\
  QB.bounded adv n /\
  KG.cca_secure (HI.kem f) (CC.reduction p h ml false adv on_win) eps_cca0 /\
  KG.cca_secure (HI.kem f) (CC.reduction p h ml true adv on_win) eps_cca1 /\
  QB.bounded (MP.check_adversary p h ml false adv on_win) n_check /\
  QB.bounded (MP.check_adversary p h ml true adv on_win) n_check /\
  DP.dual_prf_secure p 256 (DR.r1 p (MP.check_adversary p h ml false adv on_win)) eps_prf10 /\
  DP.dual_prf_secure p 256 (DR.r2 p (MP.check_adversary p h ml false adv on_win)) eps_prf20 /\
  DP.dual_prf_secure p 256 (DR.r1 p (MP.check_adversary p h ml true adv on_win)) eps_prf11 /\
  DP.dual_prf_secure p 256 (DR.r2 p (MP.check_adversary p h ml true adv on_win)) eps_prf21

(* Unfolding [residual] gives back the remaining conjuncts of
   [MP.premises_plain] for [HI.hybrid f]. *)
let plain_of_residual (p:C.primitives) (background:TLS.Components.policy)
  (parse:TLS.Check.transcript) (f:X.functions)
  (ml:nat) (a:O.code TLS.Core.request TLS.Core.response bool) (on_win:bool)
  (delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21:real) (n n_check:nat)
  : Lemma
      ((R.codec_laws (HI.hybrid f).R.codec /\ R.classical_injective (HI.hybrid f).R.classical /\
        TLS.HybridSODHG2Inv.classical_agreement (HI.hybrid f).R.classical /\
        residual p background parse f ml a on_win
          delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21 n n_check) ==>
       MP.premises_plain p (HI.hybrid f) ml
         (TLS.SODHReduction.adversary p background parse (R.record (HI.hybrid f)) ml
           (O.link a (T.filter (HI.gate f))) on_win)
         on_win delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21 n n_check)
  = assert ((R.codec_laws (HI.hybrid f).R.codec /\ R.classical_injective (HI.hybrid f).R.classical /\
        TLS.HybridSODHG2Inv.classical_agreement (HI.hybrid f).R.classical /\
        residual p background parse f ml a on_win
          delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21 n n_check) ==>
       MP.premises_plain p (HI.hybrid f) ml
         (TLS.SODHReduction.adversary p background parse (R.record (HI.hybrid f)) ml
           (O.link a (T.filter (HI.gate f))) on_win)
         on_win delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21 n n_check)
      by (FStar.Tactics.norm [delta_only [`%MP.premises_plain; `%residual; `%sodh_adversary;
            `%filtered]; zeta; iota; primops];
          FStar.Tactics.smt ())

(* ---------------------------------------------------------------------- *)
(* The corollary.                                                           *)

let hybrid_tls_secure_pq (p:C.primitives) (background:TLS.Components.policy)
  (parse:TLS.Check.transcript) (f:X.functions{X.realizes f})
  (ml:nat) (a:O.code TLS.Core.request TLS.Core.response bool) (on_win:bool)
  (delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21:real) (n n_check:nat)
  : Lemma
      (requires
        XG.scalar_blind /\ HI.x25519_address_injective f /\
        residual p background parse f ml a on_win
          delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21 n n_check)
      (ensures G.indistinguishable
        (TLS.Check.observe p parse (DH.pq_completion f) (TLS.SODHReduction.hybrid_policy background)
          false ml a on_win)
        (TLS.Check.observe p parse (DH.pq_completion f) (TLS.SODHReduction.hybrid_policy background)
          true ml a on_win)
        (fun b -> b)
        (MP.eps_total 256 delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21
          n n_check))
  = let h = HI.hybrid f in
    correspond f;
    HC.laws f;
    HI.injective f;
    HI.agreement f;
    plain_of_residual p background parse f ml a on_win
      delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21 n n_check;
    assert ((HI.hybrid f).R.kem.KG.key_width == 256);
    TM.hybrid_tls_secure_transfer p background parse (DH.pq_completion f) h (HI.gate f) (HI.good f)
      ml a on_win delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21 n n_check
