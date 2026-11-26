module Atlas.KeySchedule.ActivePairCut

open FStar.Real
module Gate = Atlas.KeySchedule.ActivePairGate
module Pos = Atlas.KeySchedule.ActivePairPositions
module Auth = Atlas.KeySchedule.ActivePairAuthentication
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module H = Atlas.KeySchedule.ActiveCollisionReport
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module L = FStar.List.Tot

// A pending choice is already selected from the public log, but its drive
// has not sampled coins or produced any bytes. The cut itself is total.
noeq type boundary (s:Type0) =
  | Done : T.state s -> boundary s
  | Pending : T.state s -> option N.action -> nat -> boundary s

private let pending (#s:Type0) (st:T.state s) (n:nat) (ch:option N.action) : boundary s = Pending st ch n

private let advance (#s:Type0) (b:N.limits) (k:N.kernel s) (st:T.state s) (cut:T.state s -> D.dist (boundary s))
  (ch:option N.action) : D.dist (boundary s) =
  match ch with | None -> D.Return (Done st) | Some act -> D.bind (T.step b k st act) cut

let rec before (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (skip fuel:nat) (st:T.state s)
  : Tot (D.dist (boundary s)) (decreases fuel) =
  if fuel = 0 then D.Return (Done st) else
  let choices = a st.world.public_log in
  if skip = 0 then D.map (pending st (fuel-1)) choices else
  D.bind choices (advance b k st (before b k a (skip-1) (fuel-1)))

let resume (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (x:boundary s) : D.dist (T.state s) =
  match x with | Done st -> D.Return st | Pending st act fuel -> T.follow b k st (T.run b k a fuel) act

let unfold_before (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (skip:nat) (fuel:pos) (st:T.state s) :
  Lemma (before b k a skip fuel st == (if skip = 0 then D.map (pending st (fuel-1)) (a st.world.public_log)
    else D.bind (a st.world.public_log) (advance b k st (before b k a (skip-1) (fuel-1))))) =
  assert_norm (before b k a skip fuel st == (if fuel = 0 then D.Return (Done st) else
    if skip = 0 then D.map (pending st (fuel-1)) (a st.world.public_log)
    else D.bind (a st.world.public_log) (advance b k st (before b k a (skip-1) (fuel-1)))))

private let rec map_bind (#a #b #c:Type0) (d:D.dist a) (f:a -> b) (k:b -> D.dist c) :
  Lemma (D.bind (D.map f d) k == D.bind d (fun x -> k (f x))) (decreases d) =
  match d with | D.Weighted _ l r | D.Choice l r -> map_bind l f k; map_bind r f k | _ -> ()

let branch (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (skip r:nat) (st:T.state s) (ch:option N.action) =
  if skip = 0 then D.Return (Pending st ch r)
  else advance b k st (before b k a (skip-1) r) ch

let stopped_round (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (skip:nat) (fuel:pos) (st:T.state s) :
  Lemma (before b k a skip fuel st == D.bind (a st.world.public_log) (branch b k a skip (fuel-1) st)) =
  unfold_before b k a skip fuel st;
  let d = a st.world.public_log in let r = fuel-1 in
  if skip = 0 then calc (==) {
    before b k a skip fuel st;
    == {} D.map (pending st (fuel-1)) (a st.world.public_log);
    == {} D.bind (a st.world.public_log) (fun ch -> D.Return (pending st (fuel-1) ch));
    == {D.bind_ext (a st.world.public_log) (fun ch -> D.Return (pending st (fuel-1) ch)) (branch b k a skip (fuel-1) st)}
    D.bind (a st.world.public_log) (branch b k a skip (fuel-1) st);
  }
  else D.bind_ext d (advance b k st (before b k a (skip-1) r)) (branch b k a skip r st)

let rec exact (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (skip fuel:nat) (st:T.state s) :
  Lemma (D.bind (before b k a skip fuel st) (resume b k a) == T.run b k a fuel st) (decreases fuel) =
  if fuel > 0 then (
    let d = a st.world.public_log in let next = T.run b k a (fuel-1) in let follow = T.follow b k st next in
    T.unfold_run b k a fuel st; unfold_before b k a skip fuel st;
    if skip = 0 then (
      map_bind (a st.world.public_log) (pending st (fuel-1)) (resume b k a);
      D.bind_ext (a st.world.public_log) (fun ch -> resume b k a (pending st (fuel-1) ch)) follow)
    else (
      let cut = before b k a (skip-1) (fuel-1) in
      let at = advance b k st cut in
      assert (before b k a skip fuel st == D.bind d at);
      let one (ch:option N.action) : Lemma (D.bind (at ch) (resume b k a) == follow ch) =
        match ch with | None -> () | Some act ->
          let step = T.step b k st act in
          let each (u:T.state s) : Lemma (D.bind (cut u) (resume b k a) == next u) = exact b k a (skip-1) (fuel-1) u in
          FStar.Classical.forall_intro each;
          D.bind_assoc step cut (resume b k a);
          D.bind_ext step (fun u -> D.bind (cut u) (resume b k a)) next in
      FStar.Classical.forall_intro one;
      D.bind_assoc d at (resume b k a); D.bind_ext d (fun ch -> D.bind (at ch) (resume b k a)) follow))

let ordinal (#s:Type0) (j:nat) (x:boundary s) : prop = match x with
  | Done st -> L.length st.past <= j | Pending st _ _ -> L.length st.past == j

private let shift (n m:nat) (skip:pos) (j:nat) :
  Lemma (requires m == n+1 /\ j == n+skip) (ensures m + (skip-1) == j) = ()

let rec counted (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (skip fuel:nat) (st:T.state s) :
  Lemma (D.supported (before b k a skip fuel st) (ordinal (L.length st.past + skip))) (decreases fuel) =
  if fuel > 0 then (
    unfold_before b k a skip fuel st;
    let choices = a st.world.public_log in let j:nat = L.length st.past + skip in let ok = ordinal #s j in
    if skip = 0 then (
      D.supported_all choices (fun ch -> ok (pending st (fuel-1) ch));
      D.supported_map choices (pending st (fuel-1)) ok)
    else (
      let cut = before b k a (skip-1) (fuel-1) in
      let at = advance b k st cut in
      let one (ch:option N.action) : Lemma (D.supported (at ch) ok) =
        match ch with | None -> () | Some act ->
        let step = T.step b k st act in
        let each (u:T.state s) : Lemma (L.length u.past == L.length st.past + 1 ==> D.supported (cut u) ok) =
          if L.length u.past == L.length st.past + 1 then (
            shift (L.length st.past) (L.length u.past) skip j;
            counted b k a (skip-1) (fuel-1) u;
            D.supported_mono (cut u) (ordinal (L.length u.past + (skip-1))) ok) in
        FStar.Classical.forall_intro each;
        D.supported_mono step (fun u -> L.length u.past == 1+L.length st.past) (fun u -> D.supported (cut u) ok);
        D.supported_bind step cut ok in
      FStar.Classical.forall_intro one; D.supported_all choices (fun ch -> D.supported (at ch) ok);
      D.supported_bind choices at ok))

let charged (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (h:H.hash) (i j:nat) (x:boundary E.local) =
  match x with | Done _ -> 0.0R | Pending st ch _ ->
    if Gate.eligible (i,j) st ch then G.probability (resume b k a x) (Auth.hit h (i,j)) else 0.0R

private let rec zero (#s:Type0) (d:D.dist s) (hit:s -> GTot bool) :
  Lemma (requires D.supported d (fun u -> not (hit u))) (ensures G.probability d hit == 0.0R) (decreases d) =
  match d with | D.Weighted _ l r | D.Choice l r -> zero l hit; zero r hit | _ -> ()

private let rec same (#s:Type0) (d:D.dist s) (f g:s -> GTot real) :
  Lemma (requires D.supported d (fun u -> f u == g u)) (ensures G.expect d f == G.expect d g) (decreases d) =
  match d with | D.Weighted _ l r | D.Choice l r -> same l f g; same r f g | _ -> ()

let score (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (h:H.hash) (i j:nat{i < j}) :
  Lemma (let init:T.state E.local = {past=[];world=N.initial b} in
    G.probability (T.experiment b k a) (Auth.hit h (i,j)) ==
    G.expect (before b k a j b.actions init) (charged b k a h i j)) =
  let init:T.state E.local = {past=[];world=N.initial b} in
  let d = before b k a j b.actions init in
  let full (x:boundary E.local) = G.probability (resume b k a x) (Auth.hit h (i,j)) in
  let one (x:boundary E.local) : Lemma (ordinal j x ==> full x == charged b k a h i j x) =
    if ordinal j x then match x with
    | Pending st ch fuel ->
      let law = T.follow b k st (T.run b k a fuel) ch in
      assert (resume b k a x == law);
      if not (Gate.eligible (i,j) st ch) then (
        Gate.negative b k a fuel h i j st ch; zero law (Auth.hit h (i,j));
        assert (charged b k a h i j x == 0.0R))
      else assert (charged b k a h i j x == G.probability (resume b k a x) (Auth.hit h (i,j)))
    | Done st -> if Auth.hit h (i,j) st then (
      let Some (_,sid) = Atlas.KeySchedule.ActiveCutGuess.first_bad st.past in
      let Some raw = Atlas.KeySchedule.ActiveCut.first sid st.past in
      let r = Atlas.KeySchedule.ActiveTraceProjection.cut E.project raw in
      Atlas.KeySchedule.ActiveCutGuess.exact st.past; Atlas.KeySchedule.ActiveTraceProjection.logs E.project raw.prior;
      Pos.within j r.prior; assert (not (Pos.guard r sid i j))) in
  FStar.Classical.forall_intro one;
  exact b k a j b.actions init; counted b k a j b.actions init;
  D.supported_mono d (ordinal j) (fun x -> full x == charged b k a h i j x);
  same d full (charged b k a h i j);
  G.bind d (resume b k a) (G.indicator (Auth.hit h (i,j)));
  D.supported_all d (fun x -> G.expect (resume b k a x) (G.indicator (Auth.hit h (i,j))) == full x);
  same d (fun x -> G.expect (resume b k a x) (G.indicator (Auth.hit h (i,j)))) full;
  assert (T.experiment b k a == T.run b k a b.actions init)
