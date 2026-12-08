module TLS.HybridSODHMain

(* Discharging the middle hop of TLS.HybridSODH (checked_hop) for the
   hybrid KEM + classical Core DH record, from:
     - IND-CCA of the KEM (two reductions, one per bit),
     - dual-PRF security of the check game (two reductions, one per bit),
     - average-case decapsulation failure delta,
     - encapsulation-key min-entropy (the guess term),
     - classical_injective and classical_agreement of the classical part,
     - codec laws, and a query bound n.

   Chain for each bit b (all hops verified):
     Checked_b
       ~[n^2 delta + eps_cca_b]   CCA game, real keys -> ideal keys    (cca_hop_avg)
       ==                          check game (bit=false), PRF reduction (PL.glue)
       ~[eps_check_b]              check game (bit=true)                 (dual_prf_check_secure)
       ~[n^2 guess]                same, aborting on late initiators     (guess_hop)
   and the two bits meet with equality (TLS.HybridSODHG2.g2). *)

open FStar.Real
module D = SSProve.Distribution
module O = SSProve.Oracle
module G = SSProve.Game
module QB = SSProve.QueryBound
module C = TLS.Crypto
module PG = TLS.PrimitiveGames
module KG = TLS.KEMGames
module DPC = TLS.DualPRFCheckGames
module R = TLS.HybridSODHRecord
module HC = TLS.HybridSODHCorrectness
module HS = TLS.HybridSODH
module CC = TLS.HybridSODHCCA
module CA = TLS.HybridSODHCCAAverage
module DA = TLS.HybridSODHDeltaAverage
module PL = TLS.HybridSODHPRFLaw
module GU = TLS.HybridSODHGuess
module G2 = TLS.HybridSODHG2
module I = TLS.HybridSODHG2Inv

#set-options "--fuel 0 --ifuel 0 --z3rlimit 10"

(* The assumptions on the primitives, for one adversary. *)
let premises (p:C.primitives) (h:R.hybrid) (ml:nat)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool)
  (delta guess eps_cca0 eps_cca1 eps_check0 eps_check1:real) (n:nat) : prop =
  R.codec_laws h.R.codec /\ R.classical_injective h.R.classical /\
  I.classical_agreement h.R.classical /\
  CA.delta_average h.R.kem delta /\ GU.ek_min_entropy h.R.kem guess /\
  QB.bounded adversary n /\
  KG.cca_secure h.R.kem (CC.reduction p h ml false adversary on_win) eps_cca0 /\
  KG.cca_secure h.R.kem (CC.reduction p h ml true adversary on_win) eps_cca1 /\
  DPC.dual_prf_check_secure p h.R.kem.KG.key_width (PL.reduction p h ml false false adversary on_win) eps_check0 /\
  DPC.dual_prf_check_secure p h.R.kem.KG.key_width (PL.reduction p h ml true false adversary on_win) eps_check1

let eps_side (delta guess eps_cca eps_check:real) (n:nat) : real =
  ((of_int n *. (of_int n *. delta) +. eps_cca) +. eps_check) +. of_int n *. (of_int n *. guess)

let eps_mid (delta guess eps_cca0 eps_cca1 eps_check0 eps_check1:real) (n:nat) : real =
  eps_side delta guess eps_cca0 eps_check0 n +. eps_side delta guess eps_cca1 eps_check1 n

(* One side: Checked_b is close to the aborting check game in the ideal world. *)
let side (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool)
  (delta guess eps_cca eps_check:real) (n:nat)
  : Lemma
      (requires R.codec_laws h.R.codec /\ CA.delta_average h.R.kem delta /\
        GU.ek_min_entropy h.R.kem guess /\ QB.bounded adversary n /\
        KG.cca_secure h.R.kem (CC.reduction p h ml bit adversary on_win) eps_cca /\
        DPC.dual_prf_check_secure p h.R.kem.KG.key_width (PL.reduction p h ml bit false adversary on_win) eps_check)
      (ensures G.indistinguishable
        (HC.checked_observe p h ml bit adversary on_win)
        (DPC.check_observe p h.R.kem.KG.key_width true (PL.reduction p h ml bit true adversary on_win) false)
        (fun b -> b) (eps_side delta guess eps_cca eps_check n))
  = let kw = h.R.kem.KG.key_width in
    let ev = D.indicator (fun (b:bool) -> b) in
    CA.cca_hop_avg p h ml bit adversary on_win delta eps_cca n;
    PL.glue p h ml bit adversary on_win ev;
    GU.guess_hop p h ml bit adversary on_win guess n;
    let c0 = D.probability (HC.checked_observe p h ml bit adversary on_win) (fun b -> b) in
    let c1 = D.probability (KG.cca_observe h.R.kem true (CC.reduction p h ml bit adversary on_win) false) (fun b -> b) in
    let c2 = D.probability (DPC.check_observe p kw false (PL.reduction p h ml bit false adversary on_win) false) (fun b -> b) in
    let c3 = D.probability (DPC.check_observe p kw true (PL.reduction p h ml bit false adversary on_win) false) (fun b -> b) in
    let c4 = D.probability (DPC.check_observe p kw true (PL.reduction p h ml bit true adversary on_win) false) (fun b -> b) in
    assert (c1 == c2);
    G.triangle c0 c2 c3 (of_int n *. (of_int n *. delta) +. eps_cca) eps_check;
    G.triangle c0 c3 c4 ((of_int n *. (of_int n *. delta) +. eps_cca) +. eps_check) (of_int n *. (of_int n *. guess))

(* The middle hop of TLS.HybridSODH, discharged. *)
let checked_hop_proof (p:C.primitives) (h:R.hybrid) (ml:nat)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool)
  (delta guess eps_cca0 eps_cca1 eps_check0 eps_check1:real) (n:nat)
  : Lemma
      (requires premises p h ml adversary on_win delta guess eps_cca0 eps_cca1 eps_check0 eps_check1 n)
      (ensures HS.checked_hop p h ml adversary on_win
        (eps_mid delta guess eps_cca0 eps_cca1 eps_check0 eps_check1 n))
  = let kw = h.R.kem.KG.key_width in
    side p h ml false adversary on_win delta guess eps_cca0 eps_check0 n;
    side p h ml true adversary on_win delta guess eps_cca1 eps_check1 n;
    G2.g2 p h ml adversary on_win (D.indicator (fun (b:bool) -> b));
    let c0 = D.probability (HC.checked_observe p h ml false adversary on_win) (fun b -> b) in
    let m0 = D.probability (DPC.check_observe p kw true (PL.reduction p h ml false true adversary on_win) false) (fun b -> b) in
    let m1 = D.probability (DPC.check_observe p kw true (PL.reduction p h ml true true adversary on_win) false) (fun b -> b) in
    let c1 = D.probability (HC.checked_observe p h ml true adversary on_win) (fun b -> b) in
    assert (m0 == m1);
    G.triangle c0 m1 c1 (eps_side delta guess eps_cca0 eps_check0 n) (eps_side delta guess eps_cca1 eps_check1 n)

(* End-to-end on the SODH game, with average-case delta on the outer hops. *)
let hybrid_sodh_secure (p:C.primitives) (h:R.hybrid) (ml:nat)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool)
  (delta guess eps_cca0 eps_cca1 eps_check0 eps_check1:real) (n:nat)
  : Lemma
      (requires premises p h ml adversary on_win delta guess eps_cca0 eps_cca1 eps_check0 eps_check1 n)
      (ensures G.indistinguishable
        (PG.sodh_observe p (R.record h) ml false adversary on_win)
        (PG.sodh_observe p (R.record h) ml true adversary on_win)
        (fun b -> b)
        (of_int n *. (of_int n *. delta) +.
          eps_mid delta guess eps_cca0 eps_cca1 eps_check0 eps_check1 n +.
          of_int n *. (of_int n *. delta)))
  = let e = eps_mid delta guess eps_cca0 eps_cca1 eps_check0 eps_check1 n in
    let d = of_int n *. (of_int n *. delta) in
    checked_hop_proof p h ml adversary on_win delta guess eps_cca0 eps_cca1 eps_check0 eps_check1 n;
    DA.delta_hop_avg p h ml false adversary on_win delta n;
    DA.delta_hop_avg p h ml true adversary on_win delta n;
    let p0 = D.probability (PG.sodh_observe p (R.record h) ml false adversary on_win) (fun b -> b) in
    let c0 = D.probability (HC.checked_observe p h ml false adversary on_win) (fun b -> b) in
    let c1 = D.probability (HC.checked_observe p h ml true adversary on_win) (fun b -> b) in
    let p1 = D.probability (PG.sodh_observe p (R.record h) ml true adversary on_win) (fun b -> b) in
    G.triangle p0 c0 c1 d e;
    G.triangle p0 c1 p1 (d +. e) d

(* End-to-end on the TLS key-schedule game (via TLS.SODHSecurity). *)
let hybrid_tls_secure (p:C.primitives) (background:TLS.Components.policy) (parse:TLS.Check.transcript)
  (h:R.hybrid) (ml:nat) (a:O.code TLS.Core.request TLS.Core.response bool) (on_win:bool)
  (delta guess eps_cca0 eps_cca1 eps_check0 eps_check1:real) (n:nat)
  : Lemma
      (requires
        premises p h ml (TLS.SODHReduction.adversary p background parse (R.record h) ml a on_win) on_win
          delta guess eps_cca0 eps_cca1 eps_check0 eps_check1 n)
      (ensures G.indistinguishable
        (TLS.Check.observe p parse (R.record h) (TLS.SODHReduction.hybrid_policy background) false ml a on_win)
        (TLS.Check.observe p parse (R.record h) (TLS.SODHReduction.hybrid_policy background) true ml a on_win)
        (fun b -> b)
        (of_int n *. (of_int n *. delta) +.
          eps_mid delta guess eps_cca0 eps_cca1 eps_check0 eps_check1 n +.
          of_int n *. (of_int n *. delta)))
  = let adv = TLS.SODHReduction.adversary p background parse (R.record h) ml a on_win in
    hybrid_sodh_secure p h ml adv on_win delta guess eps_cca0 eps_cca1 eps_check0 eps_check1 n;
    TLS.SODHSecurity.tls_sodh_hop p background parse (R.record h) ml a on_win
      (of_int n *. (of_int n *. delta) +.
        eps_mid delta guess eps_cca0 eps_cca1 eps_check0 eps_check1 n +.
        of_int n *. (of_int n *. delta))
