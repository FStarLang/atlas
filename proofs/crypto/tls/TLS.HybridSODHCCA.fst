module TLS.HybridSODHCCA

(* The IND-CCA hop of the hybrid SODH proof.

   The reduction [reduction] runs the SODH adversary against the simulator
   TLS.HybridSODHSim, which answers using a multi-user multi-challenge
   IND-CCA oracle.  Against the checked real CCA game [KG.cca_checked] the
   simulation is exact (TLS.HybridSODHSimLaw.law, coupled via the
   projection/invariant of TLS.HybridSODHSim); removing the check costs at
   most delta per call; the real CCA game is then replaced by the ideal one
   (uniform challenge keys) at the cost of the IND-CCA advantage. *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module G = SSProve.Game
module X = SSProve.Context
module QB = SSProve.QueryBound
module B = TLS.Components
module C = TLS.Crypto
module PG = TLS.PrimitiveGames
module KG = TLS.KEMGames
module R = TLS.HybridSODHRecord
module HC = TLS.HybridSODHCorrectness
module PJ = TLS.HybridSODHProjection
module Dom = TLS.HybridSODHDomination
module S = TLS.HybridSODHSim
module SL = TLS.HybridSODHSimLaw

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* ---------------------------------------------------------------------- *)
(* The reduction.                                                           *)

let reduction (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool)
  : O.code KG.cca_request KG.cca_response bool =
  O.bind (X.reduce adversary (S.sim p h ml bit) S.local_initial)
    (fun outcome -> O.Ret (E.resolve on_win outcome))

(* ---------------------------------------------------------------------- *)
(* Handlers that never Win: on_win is irrelevant.                          *)

let normal (#a:Type0) (x:E.result a) : prop = b2t (E.Normal? x)

let winless (#q #s:Type0) (#r:q -> Type0) (step:E.handler q r s) : prop =
  forall (x:q) (st:s). D.supported (step x st) normal

let rec run_winless (#q #a #s:Type0) (#r:q -> Type0)
  (p:O.code q r a) (step:E.handler q r s) (st:s)
  : Lemma (requires winless step) (ensures D.supported (E.run p step st) normal) (decreases p)
  = match p with
    | O.Ret _ | O.Fail -> ()
    | O.Flip l r -> run_winless l step st; run_winless r step st
    | O.Choose _ l r -> run_winless l step st; run_winless r step st
    | O.Call x k ->
      let next = fun (ys:r x & s) -> E.run (k (fst ys)) step (snd ys) in
      assert (E.run (O.Call x k) step st ==
        E.bind (step x st) (fun (ys:r x & s) -> E.run (k (fst ys)) step (snd ys)))
        by (FStar.Tactics.trefl ());
      let aux (ys:r x & s) : Lemma (D.supported (next ys) normal) =
        run_winless (k (fst ys)) step (snd ys) in
      FStar.Classical.forall_intro aux;
      D.supported_mono (step x st) normal (fun z -> D.supported (E.finish next z) normal);
      D.supported_bind (step x st) (E.finish next) normal

let observe_winless (#q #s:Type0) (#r:q -> Type0)
  (p:O.code q r bool) (step:E.handler q r s) (st:s) (w1 w2:bool) (test:bool -> Tot real)
  : Lemma (requires winless step)
      (ensures D.expect (E.observe p step (D.Return st) w1) test ==
               D.expect (E.observe p step (D.Return st) w2) test)
  = E.observe_return p step st w1;
    E.observe_return p step st w2;
    D.expect_map (E.run p step st) (E.resolve w1) test;
    D.expect_map (E.run p step st) (E.resolve w2) test;
    run_winless p step st;
    D.supported_mono (E.run p step st) normal
      (fun x -> test (E.resolve w1 x) == test (E.resolve w2 x));
    D.expect_supported_ext (E.run p step st)
      (fun x -> test (E.resolve w1 x)) (fun x -> test (E.resolve w2 x))

(* ---------------------------------------------------------------------- *)
(* The CCA handlers, per request.                                           *)

let real_cont (users:KG.cca_state) (i:nat) (u:KG.user) (ct coins:nat) (key:secret)
  : D.dist (E.result ((nat & (nat & secret)) & KG.cca_state)) =
  D.Return (E.Normal ((L.length u.KG.challenges, (ct,key)),
    KG.add_challenge users i u {KG.cct=ct; KG.ccoins=coins}))

let real_k (k:KG.kem) (bit:bool) (users:KG.cca_state) (i:nat) (u:KG.user) (coins:nat)
  : D.dist (E.result ((nat & (nat & secret)) & KG.cca_state)) =
  let ct, real = k.KG.encaps (k.KG.encapsulation_key u.KG.seed) coins in
  D.bind (KG.challenge_key k bit real) (real_cont users i u ct coins)

let step_challenge (k:KG.kem) (bit:bool) (users:KG.cca_state) (i:nat)
  : Lemma (KG.cca_step k bit (KG.Challenge i) users ==
      (match KG.get users i with
       | Some u -> D.bind #nat #(E.result ((nat & (nat & secret)) & KG.cca_state)) k.KG.coins (real_k k bit users i u)
       | None -> D.Abort))
  = assert (KG.cca_step k bit (KG.Challenge i) users ==
      (match KG.get users i with
       | Some u -> D.bind #nat #(E.result ((nat & (nat & secret)) & KG.cca_state)) k.KG.coins (real_k k bit users i u)
       | None -> D.Abort))
      by (FStar.Tactics.norm [delta_only [`%KG.cca_step; `%real_k; `%real_cont]; iota; zeta]; FStar.Tactics.trefl ())

let step_newkey (k:KG.kem) (bit:bool) (users:KG.cca_state)
  : Lemma (KG.cca_step k bit KG.NewKey users ==
      D.bind #nat #(E.result ((nat & nat) & KG.cca_state)) k.KG.keygen (fun seed ->
        D.Return (E.Normal ((L.length users, k.KG.encapsulation_key seed),
          L.append users [{KG.seed=seed; KG.challenges=[]}]))))
  = assert (KG.cca_step k bit KG.NewKey users ==
      D.bind #nat #(E.result ((nat & nat) & KG.cca_state)) k.KG.keygen (fun seed ->
        D.Return (E.Normal ((L.length users, k.KG.encapsulation_key seed),
          L.append users [{KG.seed=seed; KG.challenges=[]}]))))
      by (FStar.Tactics.norm [delta_only [`%KG.cca_step]; iota; zeta]; FStar.Tactics.trefl ())

let decaps_result (k:KG.kem) (users:KG.cca_state) (i ct:nat)
  : D.dist (E.result (option secret & KG.cca_state)) =
  match KG.get users i with
  | Some u ->
    if KG.refused_ct ct u.KG.challenges then D.Return (E.Normal (None,users))
    else D.Return (E.Normal (Some (k.KG.decaps u.KG.seed ct),users))
  | None -> D.Return (E.Normal (None,users))

let step_decaps (k:KG.kem) (bit:bool) (users:KG.cca_state) (i ct:nat)
  : Lemma (KG.cca_step k bit (KG.Decaps i ct) users == decaps_result k users i ct)
  = assert (KG.cca_step k bit (KG.Decaps i ct) users == decaps_result k users i ct)
      by (FStar.Tactics.norm [delta_only [`%KG.cca_step; `%decaps_result]; iota; zeta];
          FStar.Tactics.trefl ())

let checked_newkey (k:KG.kem) (users:KG.cca_state)
  : Lemma (KG.cca_checked k KG.NewKey users == KG.cca_step k false KG.NewKey users)
  = assert (KG.cca_checked k KG.NewKey users == KG.cca_step k false KG.NewKey users)
      by (FStar.Tactics.norm [delta_only [`%KG.cca_checked]; iota; zeta]; FStar.Tactics.trefl ())

let checked_decaps (k:KG.kem) (users:KG.cca_state) (i ct:nat)
  : Lemma (KG.cca_checked k (KG.Decaps i ct) users == KG.cca_step k false (KG.Decaps i ct) users)
  = assert (KG.cca_checked k (KG.Decaps i ct) users == KG.cca_step k false (KG.Decaps i ct) users)
      by (FStar.Tactics.norm [delta_only [`%KG.cca_checked]; iota; zeta]; FStar.Tactics.trefl ())

(* ---------------------------------------------------------------------- *)
(* Winless.                                                                 *)

let bind_normal (#a #b:Type0) (d:D.dist a) (kont:a -> D.dist (E.result b))
  : Lemma (requires forall x. D.supported (kont x) normal)
      (ensures D.supported (D.bind d kont) normal)
      [SMTPat (D.supported (D.bind d kont) normal)]
  = D.supported_all d (fun x -> D.supported (kont x) normal);
    D.supported_bind d kont normal

let step_winless (k:KG.kem) (bit:bool) : Lemma (winless (KG.cca_step k bit)) =
  let aux (x:KG.cca_request) (users:KG.cca_state)
    : Lemma (D.supported (KG.cca_step k bit x users) normal) =
    match x with
    | KG.NewKey ->
      step_newkey k bit users;
      let kont = (fun seed ->
        D.Return #(E.result ((nat & nat) & KG.cca_state))
          (E.Normal ((L.length users, k.KG.encapsulation_key seed),
            L.append users [{KG.seed=seed; KG.challenges=[]}]))) in
      D.supported_all k.KG.keygen (fun seed -> D.supported (kont seed) normal);
      D.supported_bind k.KG.keygen kont normal
    | KG.Challenge i ->
      step_challenge k bit users i;
      (match KG.get users i with
       | Some u ->
         let inner (coins:nat) : Lemma (D.supported (real_k k bit users i u coins) normal) =
           let r = k.KG.encaps (k.KG.encapsulation_key u.KG.seed) coins in
           bind_normal (KG.challenge_key k bit (snd r)) (real_cont users i u (fst r) coins);
           assert (real_k k bit users i u coins ==
             D.bind (KG.challenge_key k bit (snd r)) (real_cont users i u (fst r) coins)) in
         FStar.Classical.forall_intro inner;
         D.supported_all k.KG.coins (fun coins -> D.supported (real_k k bit users i u coins) normal);
         D.supported_bind k.KG.coins (real_k k bit users i u) normal
       | None -> ())
    | KG.Decaps i ct -> step_decaps k bit users i ct
  in
  FStar.Classical.forall_intro_2 aux

(* ---------------------------------------------------------------------- *)
(* Domination of the checked game by the real game, with loss delta.       *)

let chal_pointwise (k:KG.kem) (users:KG.cca_state) (i:nat) (u:KG.user) (coins:nat)
  (f:E.result ((nat & (nat & secret)) & KG.cca_state) -> Tot real)
  : Lemma
      (D.expect (real_k k false users i u coins) f ==
         D.expect (D.Return (E.Normal ((L.length u.KG.challenges,
           k.KG.encaps (k.KG.encapsulation_key u.KG.seed) coins),
           KG.add_challenge users i u
             {KG.cct=fst (k.KG.encaps (k.KG.encapsulation_key u.KG.seed) coins); KG.ccoins=coins}))) f /\
       D.expect (SL.chal_k k users i u coins) f ==
         (if R.decaps_fails k u.KG.seed coins then 0.0R
          else D.expect (real_k k false users i u coins) f))
  = ()

let chal_dominated_at (k:KG.kem) (users:KG.cca_state) (i:nat) (u:KG.user)
  (f:E.result ((nat & (nat & secret)) & KG.cca_state) -> Tot real) (coins:nat)
  : Lemma (requires Dom.nonneg f)
      (ensures D.expect (SL.chal_k k users i u coins) f <=. D.expect (real_k k false users i u coins) f)
  = chal_pointwise k users i u coins f

let chal_dominated (k:KG.kem) (users:KG.cca_state) (i:nat) (u:KG.user)
  (f:E.result ((nat & (nat & secret)) & KG.cca_state) -> Tot real)
  : Lemma (requires Dom.nonneg f)
      (ensures
        D.expect (D.bind k.KG.coins (SL.chal_k k users i u)) f <=.
        D.expect (D.bind k.KG.coins (real_k k false users i u)) f)
  = D.expect_bind k.KG.coins (SL.chal_k k users i u) f;
    D.expect_bind k.KG.coins (real_k k false users i u) f;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (chal_dominated_at k users i u f));
    D.supported_all k.KG.coins (fun coins ->
      D.expect (SL.chal_k k users i u coins) f <=. D.expect (real_k k false users i u coins) f);
    D.expect_mono k.KG.coins
      (fun coins -> D.expect (SL.chal_k k users i u coins) f)
      (fun coins -> D.expect (real_k k false users i u coins) f)

let checked_dominated (k:KG.kem) : Lemma (Dom.handler_dominated (KG.cca_checked k) (KG.cca_step k false)) =
  let aux (x:KG.cca_request) (users:KG.cca_state)
    : Lemma (Dom.dominated (KG.cca_checked k x users) (KG.cca_step k false x users)) =
    match x with
    | KG.NewKey -> checked_newkey k users
    | KG.Decaps i ct -> checked_decaps k users i ct
    | KG.Challenge i ->
      SL.challenge_match k users i;
      step_challenge k false users i;
      (match KG.get users i with
       | Some u ->
         FStar.Classical.forall_intro (FStar.Classical.move_requires (chal_dominated k users i u))
       | None -> ())
  in
  FStar.Classical.forall_intro_2 aux

let fail_ind (k:KG.kem) (seed:nat) (coins:nat) : real =
  D.indicator (R.decaps_fails k seed) coins

let fail_prob (k:KG.kem) (seed:nat)
  : Lemma (D.expect k.KG.coins (fail_ind k seed) == R.failure_probability k seed)
  = assert (D.expect k.KG.coins (fail_ind k seed) == R.failure_probability k seed)
      by (FStar.Tactics.norm [delta_only [`%R.failure_probability; `%fail_ind; `%D.probability;
            `%D.indicator]; iota; zeta];
          FStar.Tactics.trefl ())

let chal_mass_at (k:KG.kem) (users:KG.cca_state) (i:nat) (u:KG.user) (coins:nat)
  : Lemma (D.mass (real_k k false users i u coins) ==
           D.mass (SL.chal_k k users i u coins) +. fail_ind k u.KG.seed coins)
  = chal_pointwise k users i u coins (fun _ -> 1.0R)

let real_mass (k:KG.kem) (users:KG.cca_state) (i:nat) (u:KG.user) (coins:nat) : real =
  D.mass (real_k k false users i u coins)

let chal_mass (k:KG.kem) (users:KG.cca_state) (i:nat) (u:KG.user) (coins:nat) : real =
  D.mass (SL.chal_k k users i u coins)

let chal_plus (k:KG.kem) (users:KG.cca_state) (i:nat) (u:KG.user) (coins:nat) : real =
  chal_mass k users i u coins +. fail_ind k u.KG.seed coins

let add_split (#a:Type0) (d:D.dist a) (f g h:a -> Tot real)
  : Lemma (requires forall x. f x == g x +. h x)
      (ensures D.expect d f == D.expect d g +. D.expect d h)
  = D.expect_add d g h;
    D.expect_ext d f (fun x -> g x +. h x)

#push-options "--fuel 0 --ifuel 0"
let chal_loss (k:KG.kem) (users:KG.cca_state) (i:nat) (u:KG.user) (delta:real)
  : Lemma (requires R.delta_correct k delta)
      (ensures
        D.mass (D.bind k.KG.coins (real_k k false users i u)) <=.
        D.mass (D.bind k.KG.coins (SL.chal_k k users i u)) +. delta)
  = let d = k.KG.coins in
    D.expect_bind d (real_k k false users i u) (fun _ -> 1.0R);
    D.expect_bind d (SL.chal_k k users i u) (fun _ -> 1.0R);
    D.expect_ext d (fun x -> D.expect (real_k k false users i u x) (fun _ -> 1.0R))
      (real_mass k users i u);
    D.expect_ext d (fun x -> D.expect (SL.chal_k k users i u x) (fun _ -> 1.0R))
      (chal_mass k users i u);
    FStar.Classical.forall_intro (chal_mass_at k users i u);
    add_split d (real_mass k users i u) (chal_mass k users i u) (fail_ind k u.KG.seed);
    fail_prob k u.KG.seed;
    assert (R.failure_probability k u.KG.seed <=. delta);
    assert (D.mass (D.bind k.KG.coins (real_k k false users i u)) == D.expect d (real_mass k users i u));
    assert (D.mass (D.bind k.KG.coins (SL.chal_k k users i u)) == D.expect d (chal_mass k users i u));
    assert (D.expect d (real_mass k users i u) ==
      D.expect d (chal_mass k users i u) +. D.expect d (fail_ind k u.KG.seed));
    assert (D.expect d (fail_ind k u.KG.seed) == R.failure_probability k u.KG.seed)
#pop-options

let chal_total (k:KG.kem) (users:KG.cca_state) (i:nat) (delta:real)
  : Lemma (requires R.delta_correct k delta)
      (ensures Dom.total_mass (KG.cca_step k false (KG.Challenge i) users) <=.
               Dom.total_mass (KG.cca_checked k (KG.Challenge i) users) +. delta)
  = HC.delta_nonneg k delta;
    Dom.total_mass_mass (KG.cca_step k false (KG.Challenge i) users);
    Dom.total_mass_mass (KG.cca_checked k (KG.Challenge i) users);
    SL.challenge_match k users i;
    step_challenge k false users i;
    match KG.get users i with
    | Some u -> chal_loss k users i u delta
    | None -> ()

let checked_loss (k:KG.kem) (delta:real)
  : Lemma (requires R.delta_correct k delta)
      (ensures Dom.per_call_loss (KG.cca_checked k) (KG.cca_step k false) delta)
  = HC.delta_nonneg k delta;
    let aux (x:KG.cca_request) (users:KG.cca_state)
      : Lemma (Dom.total_mass (KG.cca_step k false x users) <=.
               Dom.total_mass (KG.cca_checked k x users) +. delta) =
      Dom.total_mass_mass (KG.cca_step k false x users);
      Dom.total_mass_mass (KG.cca_checked k x users);
      match x with
      | KG.NewKey -> checked_newkey k users
      | KG.Decaps i ct -> checked_decaps k users i ct
      | KG.Challenge i -> chal_total k users i delta
    in
    FStar.Classical.forall_intro_2 aux

(* ---------------------------------------------------------------------- *)
(* Query bound: each simulated request makes at most one CCA call.         *)

let rec sample_bounded (#a:Type0) (d:D.dist a) (n:nat)
  : Lemma (ensures QB.bounded (O.sample #KG.cca_request #KG.cca_response d) n) (decreases d)
  = match d with
    | D.Return _ | D.Abort -> ()
    | D.Choice l r | D.Weighted _ l r -> sample_bounded l n; sample_bounded r n

let local_bounded (#a:Type0) (p:C.primitives) (code:O.code B.request B.response a) (l:S.local)
  : Lemma (QB.bounded (S.local_run p code l) 1)
  = sample_bounded (D.map (S.lift l.S.ltable) (E.run code (HC.core_step p) l.S.lst)) 1

let sample_ret_bounded (#a #b:Type0) (d:D.dist a) (k:a -> O.code KG.cca_request KG.cca_response b)
  (n:nat)
  : Lemma (requires forall v. QB.bounded (k v) 0)
      (ensures QB.bounded (O.bind (O.sample #KG.cca_request #KG.cca_response d) k) n)
  = sample_bounded #a d 0;
    QB.bind (O.sample #KG.cca_request #KG.cca_response d) k 0 0;
    QB.monotone (O.bind (O.sample #KG.cca_request #KG.cca_response d) k) 0 n

let init_cont_bounded (h:R.hybrid) (l:S.local) (iek:nat & nat)
  : Lemma (QB.bounded (S.init_cont h l iek) 0)
  = sample_ret_bounded h.R.classical.R.csample
      (fun cs -> O.Ret #KG.cca_request #KG.cca_response (S.init_step h l (fst iek) (snd iek) cs)) 0

let resp_cont_bounded (h:R.hybrid) (g:nat) (l:S.local) (i:nat) (jk:nat & (nat & secret))
  : Lemma (QB.bounded (S.resp_cont h g l i jk) 0)
  = sample_ret_bounded h.R.classical.R.csample
      (fun cs -> O.Ret #KG.cca_request #KG.cca_response
        (S.resp_step h g l i (fst jk) (fst (snd jk)) (snd (snd jk)) cs)) 0

let generate_bounded (h:R.hybrid) (g:nat) (l:S.local)
  : Lemma (QB.bounded (S.sim_generate h g l) 1)
  = if g = h.R.codec.R.init_group then begin
      FStar.Classical.forall_intro (init_cont_bounded h l);
      QB.call KG.NewKey (S.init_cont h l) 0
    end
    else match S.honest_target h g l.S.ltable with
    | Some i ->
      FStar.Classical.forall_intro (resp_cont_bounded h g l i);
      QB.call (KG.Challenge i) (S.resp_cont h g l i) 0
    | None ->
      sample_ret_bounded ((R.record h).TLS.Core.sample_exponent g) (S.plain_step h g l) 1

let value_bounded (h:R.hybrid) (ke:S.kexp) (y:nat) (t:S.ktable)
  : Lemma (QB.bounded (S.sim_value h ke y t) 1)
  = ()

let combine_cont_bounded (p:C.primitives) (h:R.hybrid) (x y:nat) (l:S.local) (v:option secret)
  : Lemma (QB.bounded (S.combine_cont p h x y l v) 0)
  = match v with
    | None -> ()
    | Some value ->
      sample_bounded (D.map (S.lift l.S.ltable)
        (E.run (S.set_dh h x y l.S.ltable value) (HC.core_step p) l.S.lst)) 0

let combine_bounded (p:C.primitives) (h:R.hybrid) (x y:nat) (l:S.local)
  : Lemma (QB.bounded (S.sim_combine p h x y l) 1)
  = if R.group h x <> R.group h y then ()
    else match S.lookup x l.S.ltable with
    | None -> ()
    | Some ke ->
      value_bounded h ke y l.S.ltable;
      FStar.Classical.forall_intro (combine_cont_bounded p h x y l);
      QB.bind (S.sim_value h ke y l.S.ltable) (S.combine_cont p h x y l) 1 0

let sim_bounded (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  (q:PG.sodh_request) (l:S.local)
  : Lemma (QB.bounded (S.sim p h ml bit q l) 1)
  = match q with
    | PG.GenerateDH g ->
      assert (S.sim p h ml bit (PG.GenerateDH g) l == S.sim_generate h g l)
        by (FStar.Tactics.norm [delta_only [`%S.sim]; iota; zeta]; FStar.Tactics.trefl ());
      generate_bounded h g l
    | PG.CombineDH x y ->
      assert (S.sim p h ml bit (PG.CombineDH x y) l == S.sim_combine p h x y l)
        by (FStar.Tactics.norm [delta_only [`%S.sim]; iota; zeta]; FStar.Tactics.trefl ());
      combine_bounded p h x y l
    | _ -> local_bounded p (PG.sodh_implementation (R.record h) ml bit q) l

let reduction_bounded (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool) (n:nat)
  : Lemma (requires QB.bounded adversary n)
      (ensures QB.bounded (reduction p h ml bit adversary on_win) n)
  = FStar.Classical.forall_intro_2 (sim_bounded p h ml bit);
    QB.reduce adversary (S.sim p h ml bit) n 1 S.local_initial;
    let aux (o:E.result (bool & S.local))
      : Lemma (QB.bounded (O.Ret #KG.cca_request #KG.cca_response (E.resolve on_win o)) 0)
      = QB.ret #KG.cca_request #bool #KG.cca_response (E.resolve on_win o) 0 in
    FStar.Classical.forall_intro aux;
    QB.bind (X.reduce adversary (S.sim p h ml bit) S.local_initial)
      (fun outcome -> O.Ret #KG.cca_request #KG.cca_response (E.resolve on_win outcome)) n 0

(* ---------------------------------------------------------------------- *)
(* Exactness: the Checked SODH game is the reduction against cca_checked.  *)

let exact (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool) (test:bool -> Tot real)
  : Lemma (requires R.codec_laws h.R.codec)
      (ensures
        D.expect (HC.checked_observe p h ml bit adversary on_win) test ==
        D.expect (E.observe (reduction p h ml bit adversary on_win) (KG.cca_checked h.R.kem)
          (D.Return KG.cca_initial) on_win) test)
  = let y : S.local & KG.cca_state = (S.local_initial, KG.cca_initial) in
    E.observe_link adversary (HC.checked_implementation h ml bit) (HC.core_step p) B.initial on_win test;
    SL.inv_initial h;
    SL.project_initial h;
    PJ.observe adversary (SL.left p h ml bit) (SL.right p h ml bit) (S.project h) (S.inv h)
      (SL.law p h ml bit) y on_win test;
    E.observe_return adversary (SL.right p h ml bit) y on_win;
    D.expect_map (E.run adversary (SL.right p h ml bit) y) (E.resolve on_win) test;
    X.sound adversary (S.sim p h ml bit) (KG.cca_checked h.R.kem) S.local_initial KG.cca_initial
      (fun x -> test (E.resolve on_win x));
    X.resolve_observe (X.reduce adversary (S.sim p h ml bit) S.local_initial)
      (KG.cca_checked h.R.kem) KG.cca_initial on_win test

(* Removing the decapsulation check from the CCA game. *)
let checked_removal (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool) (delta:real) (n:nat)
  : Lemma (requires R.delta_correct h.R.kem delta /\ QB.bounded adversary n)
      (ensures G.indistinguishable
        (E.observe (reduction p h ml bit adversary on_win) (KG.cca_step h.R.kem false)
          (D.Return KG.cca_initial) on_win)
        (E.observe (reduction p h ml bit adversary on_win) (KG.cca_checked h.R.kem)
          (D.Return KG.cca_initial) on_win)
        (fun b -> b) (of_int n *. delta))
  = let k = h.R.kem in
    let ba = reduction p h ml bit adversary on_win in
    HC.delta_nonneg k delta;
    checked_dominated k;
    checked_loss k delta;
    reduction_bounded p h ml bit adversary on_win n;
    Dom.observe_dominated ba (KG.cca_checked k) (KG.cca_step k false) KG.cca_initial on_win;
    Dom.observe_mass ba (KG.cca_checked k) KG.cca_initial on_win;
    Dom.observe_mass ba (KG.cca_step k false) KG.cca_initial on_win;
    Dom.run_mass_loss ba (KG.cca_checked k) (KG.cca_step k false) delta n KG.cca_initial;
    Dom.gap_of_removal (E.observe ba (KG.cca_checked k) (D.Return KG.cca_initial) on_win)
      (E.observe ba (KG.cca_step k false) (D.Return KG.cca_initial) on_win) (fun b -> b)

(* The CCA hop: the Checked SODH game (with the real KEM) is close to the
   reduction run against the ideal CCA game (uniform challenge keys). *)
let cca_hop (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool)
  (delta epsilon:real) (n:nat)
  : Lemma
      (requires R.codec_laws h.R.codec /\ R.delta_correct h.R.kem delta /\
        QB.bounded adversary n /\
        KG.cca_secure h.R.kem (reduction p h ml bit adversary on_win) epsilon)
      (ensures G.indistinguishable
        (HC.checked_observe p h ml bit adversary on_win)
        (KG.cca_observe h.R.kem true (reduction p h ml bit adversary on_win) false)
        (fun b -> b) (of_int n *. delta +. epsilon))
  = let k = h.R.kem in
    let ba = reduction p h ml bit adversary on_win in
    exact p h ml bit adversary on_win (D.indicator (fun b -> b));
    checked_removal p h ml bit adversary on_win delta n;
    step_winless k false;
    observe_winless ba (KG.cca_step k false) KG.cca_initial on_win false (D.indicator (fun b -> b))
