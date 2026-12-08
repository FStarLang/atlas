module TLS.HybridSODH

(* Top-level composition for the hybrid (KEM + classical) Core DH record.

   Proven here (no admits):
     SODH_b(record h)  ~_{n*delta}  Checked_b(h)       for b = false, true
   (TLS.HybridSODHCorrectness.delta_hop), composed by the triangle
   inequality with an explicit premise for the middle hop

     Checked_false(h) ~_{eps_mid} Checked_true(h)                (premise)

   The premise is where the IND-CCA and dual-PRF reductions belong. Intended
   decomposition (NOT proven; see the report / comments in
   TLS.HybridSODHRecord):
     eps_mid <= 2 * eps_cca + 2 * eps_dprf + collision and key-recovery terms,
   which requires relational (coupled) simulations of KG.cca_step and
   DPG.prf_step against B.step, plus the additional hypotheses
   R.classical_injective and "mixed values independent of KEM secrets".

   The conclusion has exactly the shape required by
   TLS.SODHSecurity.tls_sodh_hop (instantiate the adversary with
   TLS.SODHSecurity's reduction adversary and dh := R.record h). *)

open FStar.Real
module D = SSProve.Distribution
module O = SSProve.Oracle
module G = SSProve.Game
module QB = SSProve.QueryBound
module C = TLS.Crypto
module PG = TLS.PrimitiveGames
module R = TLS.HybridSODHRecord
module HC = TLS.HybridSODHCorrectness

#set-options "--fuel 0 --ifuel 0 --z3rlimit 10"

(* The middle-hop obligation, named so that callers can see exactly what
   remains to be discharged by the CCA/dPRF reductions. *)
let checked_hop (p:C.primitives) (h:R.hybrid) (max_level:nat)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool) (eps_mid:real) : prop =
  G.indistinguishable
    (HC.checked_observe p h max_level false adversary on_win)
    (HC.checked_observe p h max_level true adversary on_win)
    (fun b -> b) eps_mid

let hybrid_sodh (p:C.primitives) (h:R.hybrid) (max_level:nat)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool)
  (delta eps_mid:real) (n:nat)
  : Lemma
      (requires R.codec_laws h.R.codec /\ R.delta_correct h.R.kem delta /\
        R.classical_injective h.R.classical /\
        QB.bounded adversary n /\ checked_hop p h max_level adversary on_win eps_mid)
      (ensures G.indistinguishable
        (PG.sodh_observe p (R.record h) max_level false adversary on_win)
        (PG.sodh_observe p (R.record h) max_level true adversary on_win)
        (fun b -> b) (of_int n *. delta +. eps_mid +. of_int n *. delta))
  = HC.delta_hop p h max_level false adversary on_win delta n;
    HC.delta_hop p h max_level true adversary on_win delta n;
    let p0 = D.probability (PG.sodh_observe p (R.record h) max_level false adversary on_win) (fun b -> b) in
    let c0 = D.probability (HC.checked_observe p h max_level false adversary on_win) (fun b -> b) in
    let c1 = D.probability (HC.checked_observe p h max_level true adversary on_win) (fun b -> b) in
    let p1 = D.probability (PG.sodh_observe p (R.record h) max_level true adversary on_win) (fun b -> b) in
    G.triangle p0 c0 c1 (of_int n *. delta) eps_mid;
    G.triangle p0 c1 p1 (of_int n *. delta +. eps_mid) (of_int n *. delta)

(* End-to-end: plug into TLS.SODHSecurity.tls_sodh_hop. *)
let hybrid_tls_hop (p:C.primitives) (background:TLS.Components.policy) (parse:TLS.Check.transcript)
  (h:R.hybrid) (max_level:nat) (a:O.code TLS.Core.request TLS.Core.response bool) (on_win:bool)
  (delta eps_mid:real) (n:nat)
  : Lemma
      (requires
        (let adv = TLS.SODHReduction.adversary p background parse (R.record h) max_level a on_win in
         R.codec_laws h.R.codec /\ R.delta_correct h.R.kem delta /\
         R.classical_injective h.R.classical /\
         QB.bounded adv n /\ checked_hop p h max_level adv on_win eps_mid))
      (ensures G.indistinguishable
        (TLS.Check.observe p parse (R.record h) (TLS.SODHReduction.hybrid_policy background) false max_level a on_win)
        (TLS.Check.observe p parse (R.record h) (TLS.SODHReduction.hybrid_policy background) true max_level a on_win)
        (fun b -> b) (of_int n *. delta +. eps_mid +. of_int n *. delta))
  = let adv = TLS.SODHReduction.adversary p background parse (R.record h) max_level a on_win in
    hybrid_sodh p h max_level adv on_win delta eps_mid n;
    TLS.SODHSecurity.tls_sodh_hop p background parse (R.record h) max_level a on_win
      (of_int n *. delta +. eps_mid +. of_int n *. delta)
