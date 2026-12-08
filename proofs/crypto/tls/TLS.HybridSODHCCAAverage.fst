module TLS.HybridSODHCCAAverage

(* Average-case delta for the CCA hop.

   [delta_average k delta]: the decapsulation-failure probability, averaged
   over honestly generated keys (and encapsulation coins), is at most delta.
   This is the delta of ML-KEM's correctness statement.  It follows from
   the worst-case [R.delta_correct] (lemma [worst_average]).

   Removing the decapsulation check from the CCA game costs at most
   n^2 * delta: each challenge loses fp(key) <= sum of fp over the keys
   generated so far (the potential), and each key generation grows the
   potential by delta in expectation (TLS.HybridSODHPotential). *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module G = SSProve.Game
module QB = SSProve.QueryBound
module C = TLS.Crypto
module PG = TLS.PrimitiveGames
module KG = TLS.KEMGames
module R = TLS.HybridSODHRecord
module HC = TLS.HybridSODHCorrectness
module Dom = TLS.HybridSODHDomination
module SL = TLS.HybridSODHSimLaw
module CC = TLS.HybridSODHCCA
module Pot = TLS.HybridSODHPotential

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let delta_average (k:KG.kem) (delta:real) : prop =
  D.expect k.KG.keygen (R.failure_probability k) <=. delta

let fp_nonneg (k:KG.kem) (seed:nat) : Lemma (0.0R <=. R.failure_probability k seed)
  = R.failure_probability_bounds k seed

let average_nonneg (k:KG.kem) (delta:real)
  : Lemma (requires delta_average k delta) (ensures 0.0R <=. delta)
  = FStar.Classical.forall_intro (fp_nonneg k);
    Dom.expect_nonneg k.KG.keygen (R.failure_probability k)

let worst_average (k:KG.kem) (delta:real)
  : Lemma (requires R.delta_correct k delta) (ensures delta_average k delta)
  = HC.delta_nonneg k delta;
    Pot.mono_all k.KG.keygen (R.failure_probability k) (Pot.const_fn delta);
    Pot.expect_const k.KG.keygen delta

(* ---------------------------------------------------------------------- *)
(* The potential: total failure probability of the generated keys.         *)

let rec phi (k:KG.kem) (users:KG.cca_state) : Tot real (decreases users) =
  match users with
  | [] -> 0.0R
  | u::rest -> R.failure_probability k u.KG.seed +. phi k rest

let rec phi_nonneg (k:KG.kem) (users:KG.cca_state)
  : Lemma (ensures 0.0R <=. phi k users) (decreases users)
  = match users with
    | [] -> ()
    | u::rest -> fp_nonneg k u.KG.seed; phi_nonneg k rest

let rec phi_snoc (k:KG.kem) (users:KG.cca_state) (u:KG.user)
  : Lemma (ensures phi k (L.append users [u]) == phi k users +. R.failure_probability k u.KG.seed)
      (decreases users)
  = match users with
    | [] -> ()
    | _::rest -> phi_snoc k rest u

let rec phi_update (k:KG.kem) (users:KG.cca_state) (i:nat) (u u':KG.user)
  : Lemma (requires KG.get users i == Some u /\ u'.KG.seed == u.KG.seed)
      (ensures phi k (KG.update users i u') == phi k users)
      (decreases users)
  = match users with
    | [] -> ()
    | _::rest -> if i = 0 then () else phi_update k rest (i-1) u u'

let rec phi_get (k:KG.kem) (users:KG.cca_state) (i:nat) (u:KG.user)
  : Lemma (requires KG.get users i == Some u)
      (ensures R.failure_probability k u.KG.seed <=. phi k users)
      (decreases users)
  = match users with
    | [] -> ()
    | v::rest ->
      fp_nonneg k v.KG.seed; phi_nonneg k rest;
      if i = 0 then () else phi_get k rest (i-1) u

let phi_challenge (k:KG.kem) (users:KG.cca_state) (i:nat) (u:KG.user) (c:KG.challenge)
  : Lemma (requires KG.get users i == Some u)
      (ensures phi k (KG.add_challenge users i u c) == phi k users)
  = phi_update k users i u ({u with KG.challenges=L.append u.KG.challenges [c]})

let true_inv (_:KG.cca_state) : prop = True

(* ---------------------------------------------------------------------- *)
(* Per-request potential steps.                                             *)

let supported_true (#a:Type0) (d:D.dist (E.result (a & KG.cca_state)))
  : Lemma (D.supported d (Pot.inv_at true_inv))
  = D.supported_all d (Pot.inv_at true_inv)

let newkey_kont (k:KG.kem) (users:KG.cca_state) (seed:nat)
  : D.dist (E.result ((nat & nat) & KG.cca_state)) =
  D.Return (E.Normal ((L.length users, k.KG.encapsulation_key seed),
    L.append users [{KG.seed=seed; KG.challenges=[]}]))

let newkey_phi (k:KG.kem) (users:KG.cca_state) (seed:nat) : real =
  D.expect (newkey_kont k users seed) (Pot.phi_at (phi k))

let newkey_growth (k:KG.kem) (delta:real) (users:KG.cca_state)
  : Lemma (requires delta_average k delta)
      (ensures D.expect (D.bind k.KG.keygen (newkey_kont k users)) (Pot.phi_at (phi k)) <=.
               phi k users +. delta)
  = D.expect_bind k.KG.keygen (newkey_kont k users) (Pot.phi_at (phi k));
    D.expect_ext k.KG.keygen (fun seed -> D.expect (newkey_kont k users seed) (Pot.phi_at (phi k)))
      (newkey_phi k users);
    let pw (seed:nat) : Lemma (newkey_phi k users seed ==
        Pot.const_fn (phi k users) seed +. R.failure_probability k seed) =
      phi_snoc k users ({KG.seed=seed; KG.challenges=[]}) in
    FStar.Classical.forall_intro pw;
    Pot.add_split k.KG.keygen (newkey_phi k users) (Pot.const_fn (phi k users)) (R.failure_probability k);
    phi_nonneg k users;
    Pot.expect_const k.KG.keygen (phi k users)

let newkey_step (k:KG.kem) (delta:real) (users:KG.cca_state) (m:nat)
  (g g':E.result (KG.cca_response KG.NewKey & KG.cca_state) -> Tot real)
  : Lemma (requires delta_average k delta /\ Pot.cont_ok true_inv (phi k) delta m g g')
      (ensures D.expect (KG.cca_step k false KG.NewKey users) g <=.
               D.expect (KG.cca_checked k KG.NewKey users) g' +. Pot.bnd (phi k) delta (m+1) users)
  = CC.checked_newkey k users;
    assert (KG.cca_step k false KG.NewKey users == D.bind k.KG.keygen (newkey_kont k users))
      by (FStar.Tactics.norm [delta_only [`%KG.cca_step; `%newkey_kont]; iota; zeta]; FStar.Tactics.trefl ());
    newkey_growth k delta users;
    average_nonneg k delta;
    phi_nonneg k users;
    FStar.Classical.forall_intro (phi_nonneg k);
    supported_true (KG.cca_step k false KG.NewKey users);
    Pot.same_growth (KG.cca_step k false KG.NewKey users) true_inv (phi k) delta m g g' users

let decaps_step (k:KG.kem) (delta:real) (users:KG.cca_state) (i ct:nat) (m:nat)
  (g g':E.result (KG.cca_response (KG.Decaps i ct) & KG.cca_state) -> Tot real)
  : Lemma (requires delta_average k delta /\ Pot.cont_ok true_inv (phi k) delta m g g')
      (ensures D.expect (KG.cca_step k false (KG.Decaps i ct) users) g <=.
               D.expect (KG.cca_checked k (KG.Decaps i ct) users) g' +. Pot.bnd (phi k) delta (m+1) users)
  = CC.checked_decaps k users i ct;
    CC.step_decaps k false users i ct;
    average_nonneg k delta;
    phi_nonneg k users;
    FStar.Classical.forall_intro (phi_nonneg k);
    supported_true (KG.cca_step k false (KG.Decaps i ct) users);
    Pot.same_growth (KG.cca_step k false (KG.Decaps i ct) users) true_inv (phi k) delta m g g' users

let real_e (k:KG.kem) (users:KG.cca_state) (i:nat) (u:KG.user)
  (g:E.result ((nat & (nat & secret)) & KG.cca_state) -> Tot real) (c:nat) : real =
  D.expect (CC.real_k k false users i u c) g

let chal_e (k:KG.kem) (users:KG.cca_state) (i:nat) (u:KG.user)
  (g:E.result ((nat & (nat & secret)) & KG.cca_state) -> Tot real) (c:nat) : real =
  D.expect (SL.chal_k k users i u c) g

let chal_coin (k:KG.kem) (delta:real) (users:KG.cca_state) (i:nat) (u:KG.user) (m:nat)
  (g g':E.result ((nat & (nat & secret)) & KG.cca_state) -> Tot real) (c:nat)
  : Lemma (requires KG.get users i == Some u /\ 0.0R <=. delta /\ Pot.cont_ok true_inv (phi k) delta m g g')
      (ensures real_e k users i u g c <=.
        chal_e k users i u g' c +. CC.fail_ind k u.KG.seed c +. Pot.bnd (phi k) delta m users)
  = CC.chal_pointwise k users i u c g;
    CC.chal_pointwise k users i u c g';
    let r = k.KG.encaps (k.KG.encapsulation_key u.KG.seed) c in
    let st' = KG.add_challenge users i u ({KG.cct=fst r; KG.ccoins=c}) in
    let z : E.result ((nat & (nat & secret)) & KG.cca_state) =
      E.Normal ((L.length u.KG.challenges, r), st') in
    phi_challenge k users i u ({KG.cct=fst r; KG.ccoins=c});
    phi_nonneg k users;
    Pot.bnd_nonneg (phi k) delta m users;
    assert (Pot.bnd (phi k) delta m st' == Pot.bnd (phi k) delta m users);
    assert (real_e k users i u g c == g z);
    assert (g z <=. g' z +. Pot.bnd (phi k) delta m users);
    if R.decaps_fails k u.KG.seed c then
      assert (CC.fail_ind k u.KG.seed c == 1.0R /\ chal_e k users i u g' c == 0.0R)
    else
      assert (CC.fail_ind k u.KG.seed c == 0.0R /\ chal_e k users i u g' c == g' z)

let chal_step (k:KG.kem) (delta:real) (users:KG.cca_state) (i:nat) (m:nat)
  (g g':E.result ((nat & (nat & secret)) & KG.cca_state) -> Tot real)
  : Lemma (requires delta_average k delta /\ Pot.cont_ok true_inv (phi k) delta m g g')
      (ensures D.expect (KG.cca_step k false (KG.Challenge i) users) g <=.
               D.expect (KG.cca_checked k (KG.Challenge i) users) g' +. Pot.bnd (phi k) delta (m+1) users)
  = SL.challenge_match k users i;
    CC.step_challenge k false users i;
    average_nonneg k delta;
    phi_nonneg k users;
    Pot.bnd_nonneg (phi k) delta (m+1) users;
    match KG.get users i with
    | None -> ()
    | Some u ->
      let d = k.KG.coins in
      D.expect_bind d (CC.real_k k false users i u) g;
      D.expect_bind d (SL.chal_k k users i u) g';
      D.expect_ext d (fun c -> D.expect (CC.real_k k false users i u c) g) (real_e k users i u g);
      D.expect_ext d (fun c -> D.expect (SL.chal_k k users i u c) g') (chal_e k users i u g');
      Pot.bnd_nonneg (phi k) delta m users;
      FStar.Classical.forall_intro (FStar.Classical.move_requires (chal_coin k delta users i u m g g'));
      Pot.bad_growth d (real_e k users i u g) (chal_e k users i u g') (CC.fail_ind k u.KG.seed)
        (Pot.bnd (phi k) delta m users);
      CC.fail_prob k u.KG.seed;
      phi_get k users i u;
      Pot.bnd_step (phi k) delta m users

let cca_potential_raw (k:KG.kem) (delta:real)
  : Lemma (requires delta_average k delta)
      (ensures forall (x:KG.cca_request) (users:KG.cca_state) (m:nat)
      (g g':E.result (KG.cca_response x & KG.cca_state) -> Tot real).
      (true_inv users /\ Pot.cont_ok true_inv (phi k) delta m g g') ==>
      D.expect (KG.cca_step k false x users) g <=.
      D.expect (KG.cca_checked k x users) g' +. Pot.bnd (phi k) delta (m+1) users)
  = introduce forall (x:KG.cca_request) (users:KG.cca_state) (m:nat)
      (g g':E.result (KG.cca_response x & KG.cca_state) -> Tot real).
      (true_inv users /\ Pot.cont_ok true_inv (phi k) delta m g g') ==>
      D.expect (KG.cca_step k false x users) g <=.
      D.expect (KG.cca_checked k x users) g' +. Pot.bnd (phi k) delta (m+1) users
    with introduce _ ==> _
    with (match x with
      | KG.NewKey -> newkey_step k delta users m g g'
      | KG.Decaps i ct -> decaps_step k delta users i ct m g g'
      | KG.Challenge i -> chal_step k delta users i m g g')

let cca_potential (k:KG.kem) (delta:real)
  : Lemma (requires delta_average k delta)
      (ensures Pot.potential_step (KG.cca_checked k) (KG.cca_step k false) true_inv (phi k) delta)
  = cca_potential_raw k delta;
    assert (Pot.potential_step (KG.cca_checked k) (KG.cca_step k false) true_inv (phi k) delta)
      by (FStar.Tactics.norm [delta_only [`%Pot.potential_step]]; FStar.Tactics.smt ())

(* ---------------------------------------------------------------------- *)
(* The average-case CCA hop.                                                *)

let checked_removal_avg (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool) (delta:real) (n:nat)
  : Lemma (requires delta_average h.R.kem delta /\ QB.bounded adversary n)
      (ensures G.indistinguishable
        (E.observe (CC.reduction p h ml bit adversary on_win) (KG.cca_step h.R.kem false)
          (D.Return KG.cca_initial) on_win)
        (E.observe (CC.reduction p h ml bit adversary on_win) (KG.cca_checked h.R.kem)
          (D.Return KG.cca_initial) on_win)
        (fun b -> b) (of_int n *. (of_int n *. delta)))
  = let k = h.R.kem in
    let ba = CC.reduction p h ml bit adversary on_win in
    average_nonneg k delta;
    CC.checked_dominated k;
    cca_potential k delta;
    FStar.Classical.forall_intro (phi_nonneg k);
    CC.reduction_bounded p h ml bit adversary on_win n;
    Dom.observe_dominated ba (KG.cca_checked k) (KG.cca_step k false) KG.cca_initial on_win;
    Dom.observe_mass ba (KG.cca_checked k) KG.cca_initial on_win;
    Dom.observe_mass ba (KG.cca_step k false) KG.cca_initial on_win;
    Pot.potential_loss ba (KG.cca_checked k) (KG.cca_step k false) true_inv (phi k) delta n
      KG.cca_initial;
    assert (Pot.bnd (phi k) delta n KG.cca_initial == of_int n *. (of_int n *. delta));
    Dom.gap_of_removal (E.observe ba (KG.cca_checked k) (D.Return KG.cca_initial) on_win)
      (E.observe ba (KG.cca_step k false) (D.Return KG.cca_initial) on_win) (fun b -> b)

let cca_hop_avg (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool)
  (delta epsilon:real) (n:nat)
  : Lemma
      (requires R.codec_laws h.R.codec /\ delta_average h.R.kem delta /\
        QB.bounded adversary n /\
        KG.cca_secure h.R.kem (CC.reduction p h ml bit adversary on_win) epsilon)
      (ensures G.indistinguishable
        (HC.checked_observe p h ml bit adversary on_win)
        (KG.cca_observe h.R.kem true (CC.reduction p h ml bit adversary on_win) false)
        (fun b -> b) (of_int n *. (of_int n *. delta) +. epsilon))
  = let k = h.R.kem in
    let ba = CC.reduction p h ml bit adversary on_win in
    CC.exact p h ml bit adversary on_win (D.indicator (fun b -> b));
    checked_removal_avg p h ml bit adversary on_win delta n;
    CC.step_winless k false;
    CC.observe_winless ba (KG.cca_step k false) KG.cca_initial on_win false (D.indicator (fun b -> b))
