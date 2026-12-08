module TLS.HybridSODHPRFLawGen

(* The dual-PRF simulator S2 (real check game) against S1 (ideal CCA game):
   GenerateDH. *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module X = SSProve.Context
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module KG = TLS.KEMGames
module DP = TLS.DualPRFGames
module DPC = TLS.DualPRFCheckGames
module R = TLS.HybridSODHRecord
module HC = TLS.HybridSODHCorrectness
module PJ = TLS.HybridSODHProjection
module S = TLS.HybridSODHSim
module Rep = TLS.HybridSODHRep
open TLS.HybridSODHPRFSim
open TLS.HybridSODHPRFInv

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold let cr (p:C.primitives) (h:R.hybrid) = DPC.check_step p h.R.kem.KG.key_width false
unfold let ci (h:R.hybrid) = KG.cca_step h.R.kem true

let mr (#a #lo #ex:Type0) (big:E.result (a & (lo & ex)) -> Tot real)
  (z:E.result (E.result (a & lo) & ex)) : real = big (X.merge z)

(* The statement of a per-request law, unfolded. *)
let law_at (#a:Type0) (p:C.primitives) (h:R.hybrid)
  (right:check_code (E.result (a & plocal))) (left:S.cca_code (E.result (a & S.local)))
  (y:plocal & DP.prf_state)
  (big:E.result (a & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (a & (S.local & KG.cca_state)) -> Tot real) : prop =
  D.expect (E.run right (cr p h) (snd y)) (mr big) ==
  D.expect (E.run left (ci h) (snd (project p y))) (mr test)

unfold let pinv_h (h:R.hybrid) = pinv h.R.kem.KG.key_width

(* A call, unfolded. *)
let call_run (#q #a #s:Type0) (#r:q -> Type0) (x:q) (k:r x -> O.code q r a)
  (step:E.handler q r s) (st:s) (f:E.result (a & s) -> Tot real)
  : Lemma (D.expect (E.run (O.Call x k) step st) f ==
      D.expect (step x st) (fun o -> match o with
        | E.Win -> f E.Win
        | E.Normal v -> D.expect (E.run (k (fst v)) step (snd v)) f))
  = assert (E.run (O.Call x k) step st ==
      E.bind (step x st) (fun ys -> E.run (k (fst ys)) step (snd ys)))
      by (FStar.Tactics.trefl ());
    E.expect_bind (step x st) (fun ys -> E.run (k (fst ys)) step (snd ys)) f

(* ---------------------------------------------------------------------- *)
(* Initiator.                                                               *)

let ri_cs (h:R.hybrid) (l:plocal) (ps:DP.prf_state)
  (big:E.result (nat & (plocal & DP.prf_state)) -> Tot real) (seed cs:nat) : real =
  big (E.Normal (pinit_share h seed cs, (pinit_out h l seed cs, ps)))

let li_cs (h:R.hybrid) (l1:S.local) (users:KG.cca_state)
  (test:E.result (nat & (S.local & KG.cca_state)) -> Tot real) (seed cs:nat) : real =
  test (X.merge (E.Normal (S.init_step h l1 (L.length users) (h.R.kem.KG.encapsulation_key seed) cs,
    L.append users [new_user seed])))

let init_right_seed (p:C.primitives) (h:R.hybrid) (l:plocal) (ps:DP.prf_state)
  (big:E.result (nat & (plocal & DP.prf_state)) -> Tot real) (seed:nat)
  : Lemma (D.expect (E.run (pinit_seed h false l seed) (cr p h) ps) (mr big) ==
      D.expect h.R.classical.R.csample (ri_cs h l ps big seed))
  = E.run_sample_bind h.R.classical.R.csample (pinit_cs h false l seed) (cr p h) ps (mr big);
    D.expect_ext h.R.classical.R.csample
      (fun cs -> D.expect (E.run (pinit_cs h false l seed cs) (cr p h) ps) (mr big))
      (ri_cs h l ps big seed)

let init_right (p:C.primitives) (h:R.hybrid) (l:plocal) (ps:DP.prf_state)
  (big:E.result (nat & (plocal & DP.prf_state)) -> Tot real)
  : Lemma (D.expect (E.run (pgenerate h false h.R.codec.R.init_group l) (cr p h) ps) (mr big) ==
      D.expect h.R.kem.KG.keygen (fun seed -> D.expect h.R.classical.R.csample (ri_cs h l ps big seed)))
  = E.run_sample_bind h.R.kem.KG.keygen (pinit_seed h false l) (cr p h) ps (mr big);
    FStar.Classical.forall_intro (init_right_seed p h l ps big);
    D.expect_ext h.R.kem.KG.keygen
      (fun seed -> D.expect (E.run (pinit_seed h false l seed) (cr p h) ps) (mr big))
      (fun seed -> D.expect h.R.classical.R.csample (ri_cs h l ps big seed))

let newkey_ideal (k:KG.kem) (users:KG.cca_state)
  : Lemma (KG.cca_step k true KG.NewKey users ==
      D.bind #nat #(E.result ((nat & nat) & KG.cca_state)) k.KG.keygen (fun seed ->
        D.Return (E.Normal ((L.length users, k.KG.encapsulation_key seed),
          L.append users [{KG.seed=seed; KG.challenges=[]}]))))
  = assert (KG.cca_step k true KG.NewKey users ==
      D.bind #nat #(E.result ((nat & nat) & KG.cca_state)) k.KG.keygen (fun seed ->
        D.Return (E.Normal ((L.length users, k.KG.encapsulation_key seed),
          L.append users [{KG.seed=seed; KG.challenges=[]}]))))
      by (FStar.Tactics.norm [delta_only [`%KG.cca_step]; iota; zeta]; FStar.Tactics.trefl ())

let init_m (h:R.hybrid) (l1:S.local) (f:E.result (E.result (nat & S.local) & KG.cca_state) -> Tot real)
  (x:E.result ((nat & nat) & KG.cca_state)) : real =
  match x with
  | E.Win -> f E.Win
  | E.Normal v -> D.expect (E.run (S.init_cont h l1 (fst v)) (ci h) (snd v)) f

let init_left_seed (h:R.hybrid) (l1:S.local) (users:KG.cca_state)
  (test:E.result (nat & (S.local & KG.cca_state)) -> Tot real) (seed:nat)
  : Lemma (D.expect (D.Return #(E.result ((nat & nat) & KG.cca_state))
        (E.Normal ((L.length users, h.R.kem.KG.encapsulation_key seed),
          L.append users [{KG.seed=seed; KG.challenges=[]}]))) (init_m h l1 (mr test)) ==
      D.expect h.R.classical.R.csample (li_cs h l1 users test seed))
  = let ek = h.R.kem.KG.encapsulation_key seed in
    let users' = L.append users [new_user seed] in
    assert (S.init_cont h l1 (L.length users, ek) ==
      O.bind #KG.cca_request #KG.cca_response #nat #(E.result (nat & S.local))
        (O.sample h.R.classical.R.csample)
        (fun cs -> O.Ret (S.init_step h l1 (L.length users) ek cs)))
      by (FStar.Tactics.norm [delta_only [`%S.init_cont; `%fst; `%snd]; iota; zeta]; FStar.Tactics.trefl ());
    E.run_sample_bind h.R.classical.R.csample
      (fun cs -> O.Ret #KG.cca_request #KG.cca_response (S.init_step h l1 (L.length users) ek cs))
      (ci h) users' (mr test);
    D.expect_ext h.R.classical.R.csample
      (fun cs -> D.expect (E.run (O.Ret #KG.cca_request #KG.cca_response
        (S.init_step h l1 (L.length users) ek cs)) (ci h) users') (mr test))
      (li_cs h l1 users test seed)

let init_left (h:R.hybrid) (l1:S.local) (users:KG.cca_state)
  (test:E.result (nat & (S.local & KG.cca_state)) -> Tot real)
  : Lemma (D.expect (E.run (S.sim_generate h h.R.codec.R.init_group l1) (ci h) users) (mr test) ==
      D.expect h.R.kem.KG.keygen (fun seed -> D.expect h.R.classical.R.csample (li_cs h l1 users test seed)))
  = assert (S.sim_generate h h.R.codec.R.init_group l1 == O.Call KG.NewKey (S.init_cont h l1));
    call_run KG.NewKey (S.init_cont h l1) (ci h) users (mr test);
    D.expect_ext (ci h KG.NewKey users)
      (fun o -> match o with
        | E.Win -> mr test E.Win
        | E.Normal v -> D.expect (E.run (S.init_cont h l1 (fst v)) (ci h) (snd v)) (mr test))
      (init_m h l1 (mr test));
    newkey_ideal h.R.kem users;
    D.expect_bind #nat #(E.result ((nat & nat) & KG.cca_state)) h.R.kem.KG.keygen (fun seed ->
        D.Return (E.Normal ((L.length users, h.R.kem.KG.encapsulation_key seed),
          L.append users [{KG.seed=seed; KG.challenges=[]}]))) (init_m h l1 (mr test));
    FStar.Classical.forall_intro (init_left_seed h l1 users test);
    D.expect_ext h.R.kem.KG.keygen
      (fun seed -> D.expect (D.Return #(E.result ((nat & nat) & KG.cca_state))
        (E.Normal ((L.length users, h.R.kem.KG.encapsulation_key seed),
          L.append users [{KG.seed=seed; KG.challenges=[]}]))) (init_m h l1 (mr test)))
      (fun seed -> D.expect h.R.classical.R.csample (li_cs h l1 users test seed))

let init_point (p:C.primitives) (h:R.hybrid) (l:plocal) (ps:DP.prf_state)
  (big:E.result (nat & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (nat & (S.local & KG.cca_state)) -> Tot real) (seed cs:nat)
  : Lemma (requires pinv_h h (l,ps) /\ PJ.agrees (pinv_h h) (project p) big test)
      (ensures ri_cs h l ps big seed cs ==
        li_cs h (fst (project p (l,ps))) (snd (project p (l,ps))) test seed cs)
  = let l' = pinit_out h l seed cs in
    assert (pinv_h h (l',ps));
    assert (PJ.post_inv (pinv_h h) (E.Normal #(nat & (plocal & DP.prf_state)) (pinit_share h seed cs,(l',ps))))

let init_law (p:C.primitives) (h:R.hybrid) (l:plocal) (ps:DP.prf_state)
  (big:E.result (nat & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (nat & (S.local & KG.cca_state)) -> Tot real)
  : Lemma (requires pinv_h h (l,ps) /\ PJ.agrees (pinv_h h) (project p) big test)
      (ensures law_at p h (pgenerate h false h.R.codec.R.init_group l)
        (S.sim_generate h h.R.codec.R.init_group (fst (project p (l,ps)))) (l,ps) big test)
  = let (l1,users) = project p (l,ps) in
    init_right p h l ps big;
    init_left h l1 users test;
    let per (seed:nat) : Lemma (D.expect h.R.classical.R.csample (ri_cs h l ps big seed) ==
        D.expect h.R.classical.R.csample (li_cs h l1 users test seed))
      = FStar.Classical.forall_intro (init_point p h l ps big test seed);
        D.expect_ext h.R.classical.R.csample (ri_cs h l ps big seed) (li_cs h l1 users test seed) in
    FStar.Classical.forall_intro per;
    D.expect_ext h.R.kem.KG.keygen
      (fun seed -> D.expect h.R.classical.R.csample (ri_cs h l ps big seed))
      (fun seed -> D.expect h.R.classical.R.csample (li_cs h l1 users test seed))

(* ---------------------------------------------------------------------- *)
(* Honest responder.                                                        *)

let keys_snoc (ps:DP.prf_state) (key:secret) : DP.prf_state =
  {ps with DP.keys = L.append ps.DP.keys [key]}

let rr_cs (h:R.hybrid) (g:nat) (l:plocal) (i:nat) (u:KG.user) (ps:DP.prf_state)
  (big:E.result (nat & (plocal & DP.prf_state)) -> Tot real) (coins:nat) (key:secret) (cs:nat) : real =
  big (E.Normal (presp_y h g u coins cs,
    (presp_out h g l i u coins (L.length ps.DP.keys) cs, keys_snoc ps key)))

let rr_key (h:R.hybrid) (g:nat) (l:plocal) (i:nat) (u:KG.user) (ps:DP.prf_state)
  (big:E.result (nat & (plocal & DP.prf_state)) -> Tot real) (coins:nat) (key:secret) : real =
  D.expect h.R.classical.R.csample (rr_cs h g l i u ps big coins key)

let nk_ret (ps:DP.prf_state) (key:secret) : D.dist (E.result (nat & DP.prf_state)) =
  D.Return (E.Normal #(nat & DP.prf_state) (L.length ps.DP.keys, keys_snoc ps key))

let newkey_real (p:C.primitives) (h:R.hybrid) (ps:DP.prf_state)
  : Lemma (cr p h DPC.CNewKey ps == D.bind (uniform h.R.kem.KG.key_width) (nk_ret ps))
  = assert (cr p h DPC.CNewKey ps == D.bind (uniform h.R.kem.KG.key_width) (nk_ret ps))
      by (FStar.Tactics.norm [delta_only [`%DPC.check_step; `%DP.prf_step; `%nk_ret; `%keys_snoc]; iota; zeta];
          FStar.Tactics.trefl ())

let nk_m (p:C.primitives) (h:R.hybrid) (g:nat) (l:plocal) (i:nat) (u:KG.user) (coins:nat)
  (f:E.result (E.result (nat & plocal) & DP.prf_state) -> Tot real)
  (o:E.result (nat & DP.prf_state)) : real =
  match o with
  | E.Win -> f E.Win
  | E.Normal v -> D.expect (E.run (presp_c h g l i u coins (fst v)) (cr p h) (snd v)) f

let resp_right_key (p:C.primitives) (h:R.hybrid) (g:nat) (l:plocal) (i:nat) (u:KG.user)
  (ps:DP.prf_state) (big:E.result (nat & (plocal & DP.prf_state)) -> Tot real) (coins:nat) (key:secret)
  : Lemma (D.expect (nk_ret ps key) (nk_m p h g l i u coins (mr big)) == rr_key h g l i u ps big coins key)
  = E.run_sample_bind h.R.classical.R.csample (presp_cs h g l i u coins (L.length ps.DP.keys))
      (cr p h) (keys_snoc ps key) (mr big);
    D.expect_ext h.R.classical.R.csample
      (fun cs -> D.expect (E.run (presp_cs h g l i u coins (L.length ps.DP.keys) cs) (cr p h)
        (keys_snoc ps key)) (mr big))
      (rr_cs h g l i u ps big coins key)

let resp_right_coins (p:C.primitives) (h:R.hybrid) (g:nat) (l:plocal) (i:nat) (u:KG.user)
  (ps:DP.prf_state) (big:E.result (nat & (plocal & DP.prf_state)) -> Tot real) (coins:nat)
  : Lemma (D.expect (E.run (presp_coins h g l i u coins) (cr p h) ps) (mr big) ==
      D.expect (uniform h.R.kem.KG.key_width) (rr_key h g l i u ps big coins))
  = call_run DPC.CNewKey (presp_c h g l i u coins) (cr p h) ps (mr big);
    D.expect_ext (cr p h DPC.CNewKey ps)
      (fun o -> match o with
        | E.Win -> mr big E.Win
        | E.Normal v -> D.expect (E.run (presp_c h g l i u coins (fst v)) (cr p h) (snd v)) (mr big))
      (nk_m p h g l i u coins (mr big));
    newkey_real p h ps;
    D.expect_bind (uniform h.R.kem.KG.key_width) (nk_ret ps) (nk_m p h g l i u coins (mr big));
    FStar.Classical.forall_intro (resp_right_key p h g l i u ps big coins);
    D.expect_ext (uniform h.R.kem.KG.key_width)
      (fun key -> D.expect (nk_ret ps key) (nk_m p h g l i u coins (mr big)))
      (rr_key h g l i u ps big coins)

let resp_right (p:C.primitives) (h:R.hybrid) (g:nat) (l:plocal) (i:nat) (u:KG.user)
  (ps:DP.prf_state) (big:E.result (nat & (plocal & DP.prf_state)) -> Tot real)
  : Lemma (requires g <> h.R.codec.R.init_group /\ phonest_target h g l.ltable == Some i /\
        KG.get l.users i == Some u)
      (ensures D.expect (E.run (pgenerate h false g l) (cr p h) ps) (mr big) ==
        D.expect h.R.kem.KG.coins (fun coins ->
          D.expect (uniform h.R.kem.KG.key_width) (rr_key h g l i u ps big coins)))
  = assert (pgenerate h false g l == O.bind (O.sample h.R.kem.KG.coins) (presp_coins h g l i u));
    E.run_sample_bind h.R.kem.KG.coins (presp_coins h g l i u) (cr p h) ps (mr big);
    FStar.Classical.forall_intro (resp_right_coins p h g l i u ps big);
    D.expect_ext h.R.kem.KG.coins
      (fun coins -> D.expect (E.run (presp_coins h g l i u coins) (cr p h) ps) (mr big))
      (fun coins -> D.expect (uniform h.R.kem.KG.key_width) (rr_key h g l i u ps big coins))

(* The left side: S1 against the ideal CCA game. *)
let chal_ret (k:KG.kem) (users:KG.cca_state) (i:nat) (u:KG.user) (coins:nat) (ct:nat) (key:secret)
  : D.dist (E.result ((nat & (nat & secret)) & KG.cca_state)) =
  D.Return (E.Normal ((L.length u.KG.challenges, (ct,key)),
    KG.add_challenge users i u {KG.cct=ct; KG.ccoins=coins}))

let chal_e (k:KG.kem) (users:KG.cca_state) (i:nat) (u:KG.user) (coins:nat) (e:nat & secret)
  : D.dist (E.result ((nat & (nat & secret)) & KG.cca_state)) =
  let ct, real = e in
  D.bind (KG.challenge_key k true real) (fun key ->
    D.Return (E.Normal ((L.length u.KG.challenges, (ct,key)),
      KG.add_challenge users i u {KG.cct=ct; KG.ccoins=coins})))

let chal_i (k:KG.kem) (users:KG.cca_state) (i:nat) (u:KG.user) (coins:nat)
  : D.dist (E.result ((nat & (nat & secret)) & KG.cca_state)) =
  chal_e k users i u coins (k.KG.encaps (k.KG.encapsulation_key u.KG.seed) coins)

let challenge_ideal (k:KG.kem) (users:KG.cca_state) (i:nat)
  : Lemma (KG.cca_step k true (KG.Challenge i) users ==
      (match KG.get users i with
       | Some u -> D.bind #nat #(E.result ((nat & (nat & secret)) & KG.cca_state)) k.KG.coins (chal_i k users i u)
       | None -> D.Abort))
  = assert (KG.cca_step k true (KG.Challenge i) users ==
      (match KG.get users i with
       | Some u -> D.bind #nat #(E.result ((nat & (nat & secret)) & KG.cca_state)) k.KG.coins (chal_i k users i u)
       | None -> D.Abort))
      by (FStar.Tactics.norm [delta_only [`%KG.cca_step; `%chal_i; `%chal_e]; iota; zeta]; FStar.Tactics.trefl ())

let chal_e_eq (k:KG.kem) (users:KG.cca_state) (i:nat) (u:KG.user) (coins:nat) (ct:nat) (real:secret)
  : Lemma (chal_e k users i u coins (ct,real) == D.bind (uniform k.KG.key_width) (chal_ret k users i u coins ct))
  = assert (chal_e k users i u coins (ct,real) == D.bind (uniform k.KG.key_width) (chal_ret k users i u coins ct))
      by (FStar.Tactics.norm [delta_only [`%chal_e; `%chal_ret; `%KG.challenge_key]; iota; zeta]; FStar.Tactics.trefl ())

let chal_i_eq (h:R.hybrid) (users:KG.cca_state) (i:nat) (u:KG.user) (coins:nat)
  : Lemma (chal_i h.R.kem users i u coins ==
      D.bind (uniform h.R.kem.KG.key_width) (chal_ret h.R.kem users i u coins (pct h u coins)))
  = let k = h.R.kem in
    let e = k.KG.encaps (k.KG.encapsulation_key u.KG.seed) coins in
    assert (e == (fst e, snd e));
    chal_e_eq k users i u coins (fst e) (snd e)

let lr_cs (h:R.hybrid) (g:nat) (l1:S.local) (users:KG.cca_state) (i:nat) (u:KG.user)
  (test:E.result (nat & (S.local & KG.cca_state)) -> Tot real) (coins:nat) (key:secret) (cs:nat) : real =
  test (X.merge (E.Normal (S.resp_step h g l1 i (L.length u.KG.challenges) (pct h u coins) key cs,
    KG.add_challenge users i u {KG.cct=pct h u coins; KG.ccoins=coins})))

let lr_key (h:R.hybrid) (g:nat) (l1:S.local) (users:KG.cca_state) (i:nat) (u:KG.user)
  (test:E.result (nat & (S.local & KG.cca_state)) -> Tot real) (coins:nat) (key:secret) : real =
  D.expect h.R.classical.R.csample (lr_cs h g l1 users i u test coins key)

let resp_m (h:R.hybrid) (g:nat) (l1:S.local) (i:nat)
  (f:E.result (E.result (nat & S.local) & KG.cca_state) -> Tot real)
  (x:E.result ((nat & (nat & secret)) & KG.cca_state)) : real =
  match x with
  | E.Win -> f E.Win
  | E.Normal v -> D.expect (E.run (S.resp_cont h g l1 i (fst v)) (ci h) (snd v)) f

let resp_left_key (h:R.hybrid) (g:nat) (l1:S.local) (users:KG.cca_state) (i:nat) (u:KG.user)
  (test:E.result (nat & (S.local & KG.cca_state)) -> Tot real) (coins:nat) (key:secret)
  : Lemma (D.expect (chal_ret h.R.kem users i u coins (pct h u coins) key) (resp_m h g l1 i (mr test)) ==
      lr_key h g l1 users i u test coins key)
  = let j = L.length u.KG.challenges in
    let ct = pct h u coins in
    let users' = KG.add_challenge users i u {KG.cct=ct; KG.ccoins=coins} in
    assert (S.resp_cont h g l1 i (j,(ct,key)) ==
      O.bind #KG.cca_request #KG.cca_response #nat #(E.result (nat & S.local))
        (O.sample h.R.classical.R.csample) (fun cs -> O.Ret (S.resp_step h g l1 i j ct key cs)))
      by (FStar.Tactics.norm [delta_only [`%S.resp_cont; `%fst; `%snd]; iota; zeta]; FStar.Tactics.trefl ());
    E.run_sample_bind h.R.classical.R.csample
      (fun cs -> O.Ret #KG.cca_request #KG.cca_response (S.resp_step h g l1 i j ct key cs))
      (ci h) users' (mr test);
    D.expect_ext h.R.classical.R.csample
      (fun cs -> D.expect (E.run (O.Ret #KG.cca_request #KG.cca_response (S.resp_step h g l1 i j ct key cs))
        (ci h) users') (mr test))
      (lr_cs h g l1 users i u test coins key)

let resp_left_coins (h:R.hybrid) (g:nat) (l1:S.local) (users:KG.cca_state) (i:nat) (u:KG.user)
  (test:E.result (nat & (S.local & KG.cca_state)) -> Tot real) (coins:nat)
  : Lemma (D.expect (chal_i h.R.kem users i u coins) (resp_m h g l1 i (mr test)) ==
      D.expect (uniform h.R.kem.KG.key_width) (lr_key h g l1 users i u test coins))
  = chal_i_eq h users i u coins;
    D.expect_bind (uniform h.R.kem.KG.key_width) (chal_ret h.R.kem users i u coins (pct h u coins))
      (resp_m h g l1 i (mr test));
    FStar.Classical.forall_intro (resp_left_key h g l1 users i u test coins);
    D.expect_ext (uniform h.R.kem.KG.key_width)
      (fun key -> D.expect (chal_ret h.R.kem users i u coins (pct h u coins) key) (resp_m h g l1 i (mr test)))
      (lr_key h g l1 users i u test coins)

let resp_left (h:R.hybrid) (g:nat) (l1:S.local) (users:KG.cca_state) (i:nat) (u:KG.user)
  (test:E.result (nat & (S.local & KG.cca_state)) -> Tot real)
  : Lemma (requires g <> h.R.codec.R.init_group /\ S.honest_target h g l1.S.ltable == Some i /\
        KG.get users i == Some u)
      (ensures D.expect (E.run (S.sim_generate h g l1) (ci h) users) (mr test) ==
        D.expect h.R.kem.KG.coins (fun coins ->
          D.expect (uniform h.R.kem.KG.key_width) (lr_key h g l1 users i u test coins)))
  = assert (S.sim_generate h g l1 == O.Call (KG.Challenge i) (S.resp_cont h g l1 i));
    call_run (KG.Challenge i) (S.resp_cont h g l1 i) (ci h) users (mr test);
    D.expect_ext (ci h (KG.Challenge i) users)
      (fun o -> match o with
        | E.Win -> mr test E.Win
        | E.Normal v -> D.expect (E.run (S.resp_cont h g l1 i (fst v)) (ci h) (snd v)) (mr test))
      (resp_m h g l1 i (mr test));
    challenge_ideal h.R.kem users i;
    D.expect_bind #nat #(E.result ((nat & (nat & secret)) & KG.cca_state)) h.R.kem.KG.coins
      (chal_i h.R.kem users i u) (resp_m h g l1 i (mr test));
    FStar.Classical.forall_intro (resp_left_coins h g l1 users i u test);
    D.expect_ext h.R.kem.KG.coins
      (fun coins -> D.expect (chal_i h.R.kem users i u coins) (resp_m h g l1 i (mr test)))
      (fun coins -> D.expect (uniform h.R.kem.KG.key_width) (lr_key h g l1 users i u test coins))

let resp_point (p:C.primitives) (h:R.hybrid) (g:nat) (l:plocal) (i:nat) (u:KG.user)
  (ps:DP.prf_state)
  (big:E.result (nat & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (nat & (S.local & KG.cca_state)) -> Tot real) (coins:nat) (key:secret) (cs:nat)
  : Lemma (requires pinv_h h (l,ps) /\ PJ.agrees (pinv_h h) (project p) big test /\
        L.length key == h.R.kem.KG.key_width)
      (ensures rr_cs h g l i u ps big coins key cs ==
        lr_cs h g (fst (project p (l,ps))) l.users i u test coins key cs)
  = let keys = ps.DP.keys in
    let n = L.length keys in
    let ps' = keys_snoc ps key in
    let l' = presp_out h g l i u coins n cs in
    pinv_snoc h.R.kem.KG.key_width l ps key;
    FStar.List.Tot.Properties.append_length keys [key];
    resolve_snoc keys key l.ltable;
    ctable_snoc p keys key l.raw;
    proj_snoc keys key (ctable p keys l.raw) l.lst;
    key_of_snoc keys key n;
    assert (table_ok (n + 1) l'.ltable);
    assert (pinv_h h (l',ps'));
    assert (PJ.post_inv (pinv_h h) (E.Normal #(nat & (plocal & DP.prf_state)) (presp_y h g u coins cs,(l',ps'))))

let resp_per (p:C.primitives) (h:R.hybrid) (g:nat) (l:plocal) (ps:DP.prf_state) (i:nat) (u:KG.user)
  (big:E.result (nat & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (nat & (S.local & KG.cca_state)) -> Tot real) (coins:nat)
  : Lemma (requires pinv_h h (l,ps) /\ PJ.agrees (pinv_h h) (project p) big test)
      (ensures D.expect (uniform h.R.kem.KG.key_width) (rr_key h g l i u ps big coins) ==
        D.expect (uniform h.R.kem.KG.key_width) (lr_key h g (fst (project p (l,ps))) l.users i u test coins))
  = let l1 = fst (project p (l,ps)) in
    let users = l.users in
    let kw = h.R.kem.KG.key_width in
    let per_key (key:secret) : Lemma (L.length key == kw ==>
        rr_key h g l i u ps big coins key == lr_key h g l1 users i u test coins key)
      = if L.length key = kw then begin
          FStar.Classical.forall_intro (FStar.Classical.move_requires
            (resp_point p h g l i u ps big test coins key));
          D.expect_ext h.R.classical.R.csample (rr_cs h g l i u ps big coins key)
            (lr_cs h g l1 users i u test coins key)
        end in
    FStar.Classical.forall_intro per_key;
    uniform_length kw;
    D.supported_mono (uniform kw) (fun key -> L.length key == kw)
      (fun key -> rr_key h g l i u ps big coins key == lr_key h g l1 users i u test coins key);
    D.expect_supported_ext (uniform kw) (rr_key h g l i u ps big coins)
      (lr_key h g l1 users i u test coins)

let resp_law (p:C.primitives) (h:R.hybrid) (g:nat) (l:plocal) (ps:DP.prf_state) (i:nat) (u:KG.user)
  (big:E.result (nat & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (nat & (S.local & KG.cca_state)) -> Tot real)
  : Lemma (requires pinv_h h (l,ps) /\ PJ.agrees (pinv_h h) (project p) big test /\
        g <> h.R.codec.R.init_group /\ phonest_target h g l.ltable == Some i /\
        KG.get l.users i == Some u)
      (ensures law_at p h (pgenerate h false g l) (S.sim_generate h g (fst (project p (l,ps)))) (l,ps) big test)
  = let l1 = fst (project p (l,ps)) in
    let users = l.users in
    assert (snd (project p (l,ps)) == users);
    honest_target_resolve h ps.DP.keys g l.ltable;
    resp_right p h g l i u ps big;
    resp_left h g l1 users i u test;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (resp_per p h g l ps i u big test));
    D.expect_ext h.R.kem.KG.coins
      (fun coins -> D.expect (uniform h.R.kem.KG.key_width) (rr_key h g l i u ps big coins))
      (fun coins -> D.expect (uniform h.R.kem.KG.key_width) (lr_key h g l1 users i u test coins))

let resp_none_law (p:C.primitives) (h:R.hybrid) (g:nat) (l:plocal) (ps:DP.prf_state) (i:nat)
  (big:E.result (nat & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (nat & (S.local & KG.cca_state)) -> Tot real)
  : Lemma (requires g <> h.R.codec.R.init_group /\ phonest_target h g l.ltable == Some i /\
        KG.get l.users i == None)
      (ensures law_at p h (pgenerate h false g l) (S.sim_generate h g (fst (project p (l,ps)))) (l,ps) big test)
  = let (l1,users) = project p (l,ps) in
    honest_target_resolve h ps.DP.keys g l.ltable;
    assert (pgenerate h false g l == O.Fail);
    assert (S.sim_generate h g l1 == O.Call (KG.Challenge i) (S.resp_cont h g l1 i));
    call_run (KG.Challenge i) (S.resp_cont h g l1 i) (ci h) users (mr test);
    challenge_ideal h.R.kem users i

(* ---------------------------------------------------------------------- *)
(* Plain generation.                                                        *)

let rp_e (p:C.primitives) (h:R.hybrid) (g:nat) (l:plocal) (ps:DP.prf_state)
  (big:E.result (nat & (plocal & DP.prf_state)) -> Tot real) (e:nat) : real =
  D.expect (E.run (pplain_step h g l e) (cr p h) ps) (mr big)

let lp_e (h:R.hybrid) (g:nat) (l1:S.local) (users:KG.cca_state)
  (test:E.result (nat & (S.local & KG.cca_state)) -> Tot real) (e:nat) : real =
  D.expect (E.run (S.plain_step h g l1 e) (ci h) users) (mr test)

let plain_point (p:C.primitives) (h:R.hybrid) (g:nat) (l:plocal) (ps:DP.prf_state)
  (big:E.result (nat & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (nat & (S.local & KG.cca_state)) -> Tot real) (e:nat)
  : Lemma (requires pinv_h h (l,ps) /\ PJ.agrees (pinv_h h) (project p) big test)
      (ensures rp_e p h g l ps big e ==
        lp_e h g (fst (project p (l,ps))) (snd (project p (l,ps))) test e)
  = let y = (R.record h).Core.public_share g e in
    if (R.record h).Core.origin y <> g then ()
    else begin
      let l' = {l with ltable=(y,PPlain e)::l.ltable} in
      assert (pinv_h h (l',ps));
      assert (PJ.post_inv (pinv_h h) (E.Normal #(nat & (plocal & DP.prf_state)) (y,(l',ps))))
    end

let plain_law (p:C.primitives) (h:R.hybrid) (g:nat) (l:plocal) (ps:DP.prf_state)
  (big:E.result (nat & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (nat & (S.local & KG.cca_state)) -> Tot real)
  : Lemma (requires pinv_h h (l,ps) /\ PJ.agrees (pinv_h h) (project p) big test /\
        g <> h.R.codec.R.init_group /\ phonest_target h g l.ltable == None)
      (ensures law_at p h (pgenerate h false g l) (S.sim_generate h g (fst (project p (l,ps)))) (l,ps) big test)
  = let l1 = fst (project p (l,ps)) in
    let users = l.users in
    assert (snd (project p (l,ps)) == users);
    let d = (R.record h).Core.sample_exponent g in
    honest_target_resolve h ps.DP.keys g l.ltable;
    assert (pgenerate h false g l == O.bind (O.sample d) (pplain_step h g l));
    assert (S.sim_generate h g l1 ==
      O.bind #KG.cca_request #KG.cca_response #nat #(E.result (nat & S.local)) (O.sample d) (S.plain_step h g l1));
    E.run_sample_bind d (pplain_step h g l) (cr p h) ps (mr big);
    E.run_sample_bind d (S.plain_step h g l1) (ci h) users (mr test);
    FStar.Classical.forall_intro (FStar.Classical.move_requires (plain_point p h g l ps big test));
    D.expect_ext d (fun e -> D.expect (E.run (pplain_step h g l e) (cr p h) ps) (mr big)) (rp_e p h g l ps big);
    D.expect_ext d (fun e -> D.expect (E.run (S.plain_step h g l1 e) (ci h) users) (mr test)) (lp_e h g l1 users test);
    D.expect_ext d (rp_e p h g l ps big) (lp_e h g l1 users test)

let generate_law (p:C.primitives) (h:R.hybrid) (g:nat) (l:plocal) (ps:DP.prf_state)
  (big:E.result (nat & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (nat & (S.local & KG.cca_state)) -> Tot real)
  : Lemma (requires pinv_h h (l,ps) /\ PJ.agrees (pinv_h h) (project p) big test)
      (ensures law_at p h (pgenerate h false g l) (S.sim_generate h g (fst (project p (l,ps)))) (l,ps) big test)
  = if g = h.R.codec.R.init_group then init_law p h l ps big test
    else match phonest_target h g l.ltable with
      | Some i ->
        (match KG.get l.users i with
         | Some u -> resp_law p h g l ps i u big test
         | None -> resp_none_law p h g l ps i big test)
      | None -> plain_law p h g l ps big test
