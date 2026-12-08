module TLS.HybridSODHMainPlain

(* TLS.HybridSODHMain restated with premises on the plain multi-key
   dual-PRF game (TLS.DualPRFGames.dual_prf_secure) instead of the dual-PRF
   game with key checks (TLS.DualPRFCheckGames.dual_prf_check_secure).

   For each bit b, the check-game adversary of TLS.HybridSODHMain is
     cb = PL.reduction p h ml b false adversary on_win
   and TLS.DualPRFCheckReduction.check_from_plain turns
     dual_prf_secure (DR.r1 p cb) e1b  /\  dual_prf_secure (DR.r2 p cb) e2b
     /\ QB.bounded cb n_check
   into dual_prf_check_secure cb (DR.check_bound kw n_check e1b e2b), where
     check_bound kw nc e1 e2 = e1 + e2 + nc*nc*2^-kw + nc*2^-256.
   [n_check] bounds the number of check-game queries (NewKey, Eval, Check,
   Same) made by the reductions [cb]; it is an explicit premise because
   [psim] canonicalizes a ciphertext by scanning the DH log, so its
   per-query cost is not a constant (roughly n_check <= n*(n+2)). *)

open FStar.Real
module D = SSProve.Distribution
module O = SSProve.Oracle
module G = SSProve.Game
module QB = SSProve.QueryBound
module C = TLS.Crypto
module PG = TLS.PrimitiveGames
module KG = TLS.KEMGames
module DP = TLS.DualPRFGames
module DPC = TLS.DualPRFCheckGames
module DR = TLS.DualPRFCheckReduction
module R = TLS.HybridSODHRecord
module CC = TLS.HybridSODHCCA
module CA = TLS.HybridSODHCCAAverage
module PL = TLS.HybridSODHPRFLaw
module GU = TLS.HybridSODHGuess
module I = TLS.HybridSODHG2Inv
module M = TLS.HybridSODHMain

#set-options "--fuel 0 --ifuel 0 --z3rlimit 10"

(* The check-game adversary for bit b. *)
let check_adversary (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool)
  : O.code DPC.check_request DPC.check_response bool =
  PL.reduction p h ml bit false adversary on_win

(* The assumptions on the primitives, with plain dPRF premises. *)
let premises_plain (p:C.primitives) (h:R.hybrid) (ml:nat)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool)
  (delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21:real) (n n_check:nat) : prop =
  R.codec_laws h.R.codec /\ R.classical_injective h.R.classical /\
  I.classical_agreement h.R.classical /\
  CA.delta_average h.R.kem delta /\ GU.ek_min_entropy h.R.kem guess /\
  QB.bounded adversary n /\
  KG.cca_secure h.R.kem (CC.reduction p h ml false adversary on_win) eps_cca0 /\
  KG.cca_secure h.R.kem (CC.reduction p h ml true adversary on_win) eps_cca1 /\
  QB.bounded (check_adversary p h ml false adversary on_win) n_check /\
  QB.bounded (check_adversary p h ml true adversary on_win) n_check /\
  DP.dual_prf_secure p h.R.kem.KG.key_width (DR.r1 p (check_adversary p h ml false adversary on_win)) eps_prf10 /\
  DP.dual_prf_secure p h.R.kem.KG.key_width (DR.r2 p (check_adversary p h ml false adversary on_win)) eps_prf20 /\
  DP.dual_prf_secure p h.R.kem.KG.key_width (DR.r1 p (check_adversary p h ml true adversary on_win)) eps_prf11 /\
  DP.dual_prf_secure p h.R.kem.KG.key_width (DR.r2 p (check_adversary p h ml true adversary on_win)) eps_prf21

let eps_check (kw n_check:nat) (eps1 eps2:real) : real = DR.check_bound kw n_check eps1 eps2

let premises_from_plain (p:C.primitives) (h:R.hybrid) (ml:nat)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool)
  (delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21:real) (n n_check:nat)
  : Lemma
      (requires premises_plain p h ml adversary on_win delta guess eps_cca0 eps_cca1
        eps_prf10 eps_prf20 eps_prf11 eps_prf21 n n_check)
      (ensures M.premises p h ml adversary on_win delta guess eps_cca0 eps_cca1
        (eps_check h.R.kem.KG.key_width n_check eps_prf10 eps_prf20)
        (eps_check h.R.kem.KG.key_width n_check eps_prf11 eps_prf21) n)
  = let kw = h.R.kem.KG.key_width in
    DR.check_from_plain p kw n_check (check_adversary p h ml false adversary on_win) eps_prf10 eps_prf20;
    DR.check_from_plain p kw n_check (check_adversary p h ml true adversary on_win) eps_prf11 eps_prf21

let eps_total (kw:nat) (delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21:real)
  (n n_check:nat) : real =
  of_int n *. (of_int n *. delta) +.
  M.eps_mid delta guess eps_cca0 eps_cca1
    (eps_check kw n_check eps_prf10 eps_prf20) (eps_check kw n_check eps_prf11 eps_prf21) n +.
  of_int n *. (of_int n *. delta)

(* End-to-end on the SODH game. *)
let hybrid_sodh_secure_plain (p:C.primitives) (h:R.hybrid) (ml:nat)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool)
  (delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21:real) (n n_check:nat)
  : Lemma
      (requires premises_plain p h ml adversary on_win delta guess eps_cca0 eps_cca1
        eps_prf10 eps_prf20 eps_prf11 eps_prf21 n n_check)
      (ensures G.indistinguishable
        (PG.sodh_observe p (R.record h) ml false adversary on_win)
        (PG.sodh_observe p (R.record h) ml true adversary on_win)
        (fun b -> b)
        (eps_total h.R.kem.KG.key_width delta guess eps_cca0 eps_cca1
          eps_prf10 eps_prf20 eps_prf11 eps_prf21 n n_check))
  = let kw = h.R.kem.KG.key_width in
    premises_from_plain p h ml adversary on_win delta guess eps_cca0 eps_cca1
      eps_prf10 eps_prf20 eps_prf11 eps_prf21 n n_check;
    M.hybrid_sodh_secure p h ml adversary on_win delta guess eps_cca0 eps_cca1
      (eps_check kw n_check eps_prf10 eps_prf20) (eps_check kw n_check eps_prf11 eps_prf21) n

(* End-to-end on the TLS key-schedule game. *)
let hybrid_tls_secure_plain (p:C.primitives) (background:TLS.Components.policy) (parse:TLS.Check.transcript)
  (h:R.hybrid) (ml:nat) (a:O.code TLS.Core.request TLS.Core.response bool) (on_win:bool)
  (delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21:real) (n n_check:nat)
  : Lemma
      (requires
        premises_plain p h ml (TLS.SODHReduction.adversary p background parse (R.record h) ml a on_win) on_win
          delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21 n n_check)
      (ensures G.indistinguishable
        (TLS.Check.observe p parse (R.record h) (TLS.SODHReduction.hybrid_policy background) false ml a on_win)
        (TLS.Check.observe p parse (R.record h) (TLS.SODHReduction.hybrid_policy background) true ml a on_win)
        (fun b -> b)
        (eps_total h.R.kem.KG.key_width delta guess eps_cca0 eps_cca1
          eps_prf10 eps_prf20 eps_prf11 eps_prf21 n n_check))
  = let kw = h.R.kem.KG.key_width in
    let adv = TLS.SODHReduction.adversary p background parse (R.record h) ml a on_win in
    premises_from_plain p h ml adv on_win delta guess eps_cca0 eps_cca1
      eps_prf10 eps_prf20 eps_prf11 eps_prf21 n n_check;
    M.hybrid_tls_secure p background parse h ml a on_win delta guess eps_cca0 eps_cca1
      (eps_check kw n_check eps_prf10 eps_prf20) (eps_check kw n_check eps_prf11 eps_prf21) n
