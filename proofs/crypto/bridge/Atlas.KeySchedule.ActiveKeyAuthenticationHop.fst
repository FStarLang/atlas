module Atlas.KeySchedule.ActiveKeyAuthenticationHop

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module G = SSProve.Game
module D = SSProve.Distribution

module Filter = Atlas.KeySchedule.TerminalFilter
unfold let win (d:D.dist bool) = Filter.win d

private let bad (#s:Type0) (w:N.world s) = w.bad

// No early abort: both continuations receive the *terminal* public history,
// including any post-acceptance signing-key disclosures. Bad worlds have
// identical answers in both modified games, without conditioning the law.
let filtered (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (ideal:bool) =
  D.bind (N.real b k a.act) (Filter.drop bad (N.terminal a.nominate a.distinguish ideal))

let security (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (epsilon:real)
  : Lemma (requires G.gap_le (win (filtered b k a false)) (win (filtered b k a true)) epsilon)
    (ensures G.gap_le (win (N.challenge b k a.act a.nominate a.distinguish false))
      (win (N.challenge b k a.act a.nominate a.distinguish true)) (N.auth_probability b k a.act +. epsilon)) =
  let d = N.real b k a.act in
  D.expect_ext d (D.indicator bad) (D.indicator (fun (w:N.world s) -> w.bad));
  Filter.lost d bad (N.terminal a.nominate a.distinguish false);
  Filter.lost d bad (N.terminal a.nominate a.distinguish true)

private let branch (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (g:N.game) =
  match g with
  | N.Authentication -> D.bind (N.real b k a.act) (fun w -> D.Return w.bad)
  | N.App0Real | N.App0Random -> N.challenge b k a.act a.nominate a.distinguish (g = N.App0Random)

private let local_loss (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary)
  (g:N.game{g <> N.Authentication}) : Lemma (Filter.within
    (filtered b k a (g = N.App0Random)) (branch b k a g) (branch b k a N.Authentication)) =
  let d = N.real b k a.act in
  D.expect_map_as d (fun (w:N.world s) -> w.bad) (D.indicator Filter.accepts) (D.indicator bad);
  Filter.lost d bad (N.terminal a.nominate a.distinguish (g = N.App0Random))

private let good_at (#s #t:Type0) (b:N.limits) (coins:N.law t)
  (strategy:N.public_setup -> t -> N.adversary) (ideal:bool) (z:N.setup s) =
  let (|pub,k|) = z in D.bind coins (fun rho -> filtered b k (strategy pub rho) ideal)

private let game_at (#s #t:Type0) (b:N.limits) (coins:N.law t)
  (strategy:N.public_setup -> t -> N.adversary) (mode:N.game) (z:N.setup s) =
  let (|pub,k|) = z in D.bind coins (fun rho -> branch b k (strategy pub rho) mode)

let filtered_experiment (#s #t:Type0) (b:N.limits) (setup:N.law (N.setup s))
  (coins:N.law t) (strategy:N.public_setup -> t -> N.adversary) (ideal:bool) =
  D.bind setup (good_at b coins strategy ideal)

private let averaged (#s #t:Type0) (b:N.limits) (setup:N.law (N.setup s))
  (coins:N.law t) (strategy:N.public_setup -> t -> N.adversary) (g:N.game{g <> N.Authentication})
  : Lemma (Filter.within (filtered_experiment b setup coins strategy (g = N.App0Random))
      (N.experiments b setup coins strategy g) (N.experiments b setup coins strategy N.Authentication)) =
  let one (z:N.setup s) : Lemma (Filter.within (good_at b coins strategy (g = N.App0Random) z)
    (game_at b coins strategy g z) (game_at b coins strategy N.Authentication z)) =
    let (|pub,k|) = z in
    assert (good_at b coins strategy (g = N.App0Random) (|pub,k|) ==
      D.bind coins (fun rho -> filtered b k (strategy pub rho) (g = N.App0Random))) by (FStar.Tactics.trefl ());
    let eq (mode:N.game) : Lemma (game_at b coins strategy mode (|pub,k|) ==
      D.bind coins (fun rho -> branch b k (strategy pub rho) mode)) =
      assert (game_at b coins strategy mode (|pub,k|) == D.bind coins (fun rho -> branch b k (strategy pub rho) mode))
        by (FStar.Tactics.trefl ()) in
    eq g; eq N.Authentication;
    FStar.Classical.forall_intro (fun rho -> local_loss b k (strategy pub rho) g);
    Filter.mix coins (fun rho -> filtered b k (strategy pub rho) (g = N.App0Random))
      (fun rho -> branch b k (strategy pub rho) g) (fun rho -> branch b k (strategy pub rho) N.Authentication) in
  FStar.Classical.forall_intro one;
  Filter.mix setup (good_at b coins strategy (g = N.App0Random))
    (game_at b coins strategy g) (game_at b coins strategy N.Authentication);
  assert (D.bind setup (game_at b coins strategy g) == N.experiments b setup coins strategy g)
    by (FStar.Tactics.trefl ());
  assert (D.bind setup (game_at b coins strategy N.Authentication) == N.experiments b setup coins strategy N.Authentication)
    by (FStar.Tactics.trefl ())

let budget (#s #t:Type0) (b:N.limits) (setup:N.law (N.setup s)) (coins:N.law t)
  (strategy:N.public_setup -> t -> N.adversary) (auth good:real)
  : Lemma (requires win (N.experiments b setup coins strategy N.Authentication) <=. auth /\
      G.gap_le (win (filtered_experiment b setup coins strategy false))
        (win (filtered_experiment b setup coins strategy true)) good)
    (ensures N.meets_budget b setup coins strategy auth (auth +. good)) =
  averaged b setup coins strategy N.App0Real;
  averaged b setup coins strategy N.App0Random;
  let scores (mode:N.game) : Lemma (let d = N.experiments b setup coins strategy mode in
    Filter.win d == D.probability d (fun x -> x)) =
    D.expect_ext (N.experiments b setup coins strategy mode) (D.indicator Filter.accepts)
      (D.indicator (fun (x:bool) -> x)) in
  scores N.Authentication; scores N.App0Real; scores N.App0Random
