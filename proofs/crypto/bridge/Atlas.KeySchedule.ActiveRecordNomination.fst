module Atlas.KeySchedule.ActiveRecordNomination

open FStar.Real
module K = Atlas.KeySchedule.ActiveRecordKeys
module P = Atlas.KeySchedule.ActiveTrafficPRF
module T = Atlas.KeySchedule.ActiveTrafficFinished
module N = Atlas.KeySchedule.ActiveHandshake
module C = TLS13.Crypto.Spec
module U = Atlas.KeySchedule.Entropy
module D = SSProve.Distribution
module G = SSProve.Game
module On = Atlas.KeySchedule.ActiveFinishedOnline

// Record-level observers see the BDEFKK reveals: the application secrets of
// every other fresh session that is not the nominee's partner.
type test (a:C.aead_alg) = N.history -> N.sid -> N.reveals -> option (K.material a & K.material a) -> N.law bool
let lift (#a:C.aead_alg) (x:T.expand a) (e:test a) (log:N.history) (i:N.sid) (rv:N.reveals) (ks:option N.app_keys) =
  match ks with | None -> e log i rv None | Some k ->
    e log i rv (Some (K.derived x k.client_app,K.derived x k.server_app))

let trial (#a:C.aead_alg) (e:test a) (log:N.history) (i:N.sid) (rv:N.reveals) : K.joint_trial a =
  fun c s -> e log i rv (Some (c,s))

private let bind_bit (#s:Type0) (d:D.dist s) (f:s -> D.dist bool) (out:D.dist bool{out == D.bind d f}) :
  Lemma (On.bit out == D.expect d (fun v -> On.bit (f v))) =
  D.expect_bind d f (D.indicator (fun (b:bool) -> b));
  D.expect_ext d (fun v -> D.expect (f v) (D.indicator (fun (b:bool) -> b))) (fun v -> On.bit (f v))

private let random (#a:C.aead_alg) (x:T.expand a) (e:test a) (log:N.history) (i:N.sid) (rv:N.reveals) :
  Lemma (On.bit (N.random_pair (lift x e) log i rv) == K.joint (K.real_keys x) (K.real_keys x) (trial e log i rv)) =
  let f = trial e log i rv in let r = K.real_keys x in let t = lift x e in
  let inner (c:C.secret) : Lemma (On.bit (N.random_server t log i rv c) ==
    K.score (K.after_server r f) (K.derived x c)) =
    let row = f (K.derived x c) in
    bind_bit (U.sample 32) (N.supplied_pair t log i rv c) (N.random_server t log i rv c);
    D.expect_map_as (U.sample 32) (K.derived x) (K.score row)
      (fun s -> On.bit (N.supplied_pair t log i rv c s));
    K.server_score r f (K.derived x c) in
  FStar.Classical.forall_intro inner;
  bind_bit (U.sample 32) (N.random_server t log i rv) (N.random_pair t log i rv);
  D.expect_map_as (U.sample 32) (K.derived x) (K.score (K.after_server r f))
    (fun c -> On.bit (N.random_server t log i rv c))

let ideal_answer (#s:Type0) (#a:C.aead_alg) (e:test a) (w:N.world s) (i:N.sid) =
  match N.nominated_keys w i with | None -> On.bit (e w.public_log i (N.revealed w i) None)
  | Some _ -> K.joint (K.ideal a) (K.ideal a) (trial e w.public_log i (N.revealed w i))

let answer (#s:Type0) (a:C.aead_alg) (x:T.expand a{forall s l. x s l == T.native a s l})
  (h:P.hash{P.realizes h}) (e:test a) (w:N.world s) (i:N.sid) (eps:real{P.prf h 2 eps}) :
  Lemma (G.gap_le (On.bit (N.answer (lift x e) true w i)) (ideal_answer e w i)
    (if Some? (N.nominated_keys w i) then eps +. eps else 0.0R)) =
  match N.nominated_keys w i with | None -> () | Some _ ->
    random x e w.public_log i (N.revealed w i); K.joint_security a x h (trial e w.public_log i (N.revealed w i)) eps

private let mix (#s:Type0) (d:N.law s) (f:s -> D.dist bool) (g:s -> Tot real)
  (out:D.dist bool{out == D.bind d f}) (loss:real)
  (each:(v:s -> Lemma (G.gap_le (On.bit (f v)) (g v) loss))) :
  Lemma (G.gap_le (On.bit out) (D.expect d g) loss) =
  bind_bit d f out; FStar.Classical.forall_intro each;
  G.average_gap d (fun v -> On.bit (f v)) g loss

noeq type observer (a:C.aead_alg) = {
  act:N.strategy;
  nominate:N.history -> N.law N.sid;
  observe:test a
}
let adversary (#a:C.aead_alg) (x:T.expand a) (o:observer a) : N.adversary =
  {act=o.act;nominate=o.nominate;distinguish=lift x o.observe}

let terminal (#s:Type0) (#a:C.aead_alg) (o:observer a) (w:N.world s) =
  D.expect (o.nominate w.public_log) (ideal_answer o.observe w)
let run (#s:Type0) (#a:C.aead_alg) (b:N.limits) (k:N.kernel s) (o:observer a) =
  D.expect (N.real b k o.act) (terminal o)
private let played (#s:Type0) (#a:C.aead_alg) (b:N.limits) (x:T.expand a) (k:N.kernel s) (o:observer a) =
  N.challenge b k o.act o.nominate (lift x o.observe) true

private let kernel (#s:Type0) (a:C.aead_alg) (x:T.expand a{forall s l. x s l == T.native a s l})
  (h:P.hash{P.realizes h}) (b:N.limits) (k:N.kernel s) (o:observer a) (eps:real{0.0R <=. eps /\ P.prf h 2 eps}) :
  Lemma (G.gap_le (On.bit (played b x k o)) (run b k o) (eps +. eps)) =
  let t = lift x o.observe in let loss = eps +. eps in
  let one (w:N.world s) : Lemma (G.gap_le (On.bit (N.terminal o.nominate t true w)) (terminal o w) loss) =
    mix (o.nominate w.public_log) (N.answer t true w) (ideal_answer o.observe w) (N.terminal o.nominate t true w) loss
      (fun i -> answer a x h o.observe w i eps; match N.nominated_keys w i with | None | Some _ -> ()) in
  mix (N.real b k o.act) (N.terminal o.nominate t true) (terminal o) (played b x k o) loss one

let at (#s #t:Type0) (#a:C.aead_alg) (b:N.limits) (coins:N.law t)
  (f:N.public_setup -> t -> observer a) (z:N.setup s) =
  let (|pub,k|) = z in D.expect coins (fun rho -> run b k (f pub rho))

private let step (#s #t:Type0) (#a:C.aead_alg) (b:N.limits) (x:T.expand a) (coins:N.law t)
  (f:N.public_setup -> t -> observer a) (z:N.setup s) =
  let (|pub,k|) = z in D.bind coins (fun rho -> played b x k (f pub rho))

let security (#s #t:Type0) (a:C.aead_alg) (x:T.expand a{forall s l. x s l == T.native a s l})
  (h:P.hash{P.realizes h}) (b:N.limits) (setup:N.law (N.setup s)) (coins:N.law t)
  (f:N.public_setup -> t -> observer a) (auth keys:real) (eps:real{0.0R <=. eps /\ P.prf h 2 eps}) :
  Lemma (requires N.meets_budget b setup coins (fun pub rho -> adversary x (f pub rho)) auth keys)
    (ensures G.gap_le (On.bit (N.experiments b setup coins (fun pub rho -> adversary x (f pub rho)) N.App0Real))
      (D.expect setup (at b coins f)) (keys +. (eps +. eps))) =
  let adv pub rho = adversary x (f pub rho) in
  let experiment = N.experiments b setup coins adv in let loss = eps +. eps in
  let each (z:N.setup s) : Lemma (G.gap_le (On.bit (step b x coins f z)) (at b coins f z) loss) =
    let (|pub,k|) = z in
    assert (step b x coins f (|pub,k|) == D.bind coins (fun rho -> played b x k (f pub rho))) by (FStar.Tactics.trefl ());
    assert (at b coins f (|pub,k|) == D.expect coins (fun rho -> run b k (f pub rho))) by (FStar.Tactics.trefl ());
    mix coins (fun rho -> played b x k (f pub rho)) (fun rho -> run b k (f pub rho))
      (step b x coins f z) loss (fun rho -> kernel a x h b k (f pub rho) eps) in
  assert (N.experiments b setup coins (fun pub rho -> adversary x (f pub rho)) N.App0Random ==
    D.bind setup (step b x coins f)) by (FStar.Tactics.trefl ());
  mix setup (step b x coins f) (at b coins f) (experiment N.App0Random) loss each;
  G.triangle (On.bit (experiment N.App0Real)) (On.bit (experiment N.App0Random)) (D.expect setup (at b coins f)) keys loss
