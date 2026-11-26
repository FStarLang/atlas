module Atlas.KeySchedule.ActiveOfferValidity

module H = Atlas.KeySchedule.ActivePairHelloGame
module X = Atlas.KeySchedule.X25519
module G = Atlas.KeySchedule.X25519CurveGuard
module C = TLS13.Crypto.Spec
module S = Atlas.KeySchedule.ActiveSharedRefresh
module U = Atlas.KeySchedule.Entropy
module R = Atlas.KeySchedule.ActiveOfferRefresh
module A = Atlas.KeySchedule.ActiveSharedOffer
module Init = Atlas.KeySchedule.ActiveClientStart
module RNG = Atlas.KeySchedule.RandomTrace
module D = SSProve.Distribution
open FStar.Real

let disagrees (x:X.functions) (peer:C.x25519_public) (sk:C.x25519_private) =
  H.probe x peer <> Some? (x.shared sk peer)
let risk x peer = D.probability #C.x25519_private (U.sample 32) (disagrees x peer)

let classified (x:X.functions{X.realizes x}) (peer:C.x25519_public{G.classified peer}) :
  Lemma (risk x peer == 0.0R /\ (forall draw. not (H.probe_mismatch x peer draw))) =
  let one (sk:C.x25519_private) : Lemma (not (disagrees x peer sk)) = G.check x sk peer in
  FStar.Classical.forall_intro one;
  D.expect_ext #C.x25519_private (U.sample 32) (D.indicator (disagrees x peer)) (fun _ -> 0.0R);
  Atlas.KeySchedule.EntropyFactor.constant #C.x25519_private (U.sample 32) 0.0R;
  let no (v:S.draw) : Lemma (not (H.probe_mismatch x peer v)) = match v with | None -> () | Some b -> one (H.exponent b) in
  FStar.Classical.forall_intro no

let mismatch (x:X.functions) (peer:C.x25519_public) (v:S.draw) = H.probe_mismatch x peer v

let attempted x peer (w:D.weight) :
  Lemma (D.probability #S.draw (U.attempt 128 w) (mismatch x peer) == (1.0R -. D.weight_value w) *.
    D.probability #C.x25519_private (U.sample 32) (disagrees x peer)) =
  let ok = D.indicator #C.x25519_private (disagrees x peer) in
  S.seed_mean w (D.indicator #C.x25519_private (disagrees x peer));
  let one (v:S.draw) : Lemma (S.observe_seed ok v == D.indicator (mismatch x peer) v) =
    match v with | None | Some _ -> () in
  FStar.Classical.forall_intro one;
  D.expect_ext #S.draw (U.attempt 128 w) (S.observe_seed (D.indicator #C.x25519_private (disagrees x peer)))
    (D.indicator (mismatch x peer))

let event x (path:R.path) = match snd path with
  | R.Skipped -> false | R.Attempt plan v -> H.probe_mismatch x plan.peer v
let charge client blank d f x (policy:RNG.failure_policy) (a:A.path) =
  match R.select client d f (snd (A.report client blank (snd a))) with | None -> 0.0R
  | Some p -> (1.0R -. D.weight_value (policy p.hist 128)) *. risk x p.peer

private let under_policy x peer (policy:RNG.failure_policy) hist :
  Lemma (D.probability #S.draw (RNG.ideal_source policy (Init.representative hist) 128) (mismatch x peer) ==
    (1.0R -. D.weight_value (policy hist 128)) *. risk x peer) =
  assert (RNG.ideal_source policy (Init.representative hist) 128 == U.attempt 128 (policy hist 128));
  attempted x peer (policy hist 128)

let exact client blank d f x (policy:RNG.failure_policy) (prior:D.dist A.path) :
  Lemma (D.probability (R.joint client blank d f policy prior) (event x) ==
    D.expect prior (charge client blank d f x policy)) =
  let visit = R.branch client blank d f policy in let test = D.indicator #R.path (event x) in
  let row a = D.expect (visit a) test in let cost = charge client blank d f x policy in
  let one (a:A.path) : Lemma (row a == cost a) =
    let sel = R.select client d f (snd (A.report client blank (snd a))) in
    let score (v:R.sampled) = test (R.tagged a v) in
    D.expect_map_as #R.sampled #R.path (R.draws sel policy) (R.tagged a) test score;
    match sel with | None -> () | Some p ->
      let base = RNG.ideal_source policy (Init.representative p.hist) 128 in
      under_policy x p.peer policy p.hist;
      D.expect_map_as #S.draw #R.sampled base (R.Attempt p) score (D.indicator #S.draw (mismatch x p.peer));
      assert (R.draws (Some p) policy == D.map #S.draw #R.sampled (R.Attempt p)
        (RNG.ideal_source policy (Init.representative p.hist) 128))
        by (FStar.Tactics.norm [delta_only [`%R.draws];iota;zeta]; FStar.Tactics.trefl ());
      assert (D.expect base (D.indicator #S.draw (mismatch x p.peer)) ==
        (1.0R -. D.weight_value (policy p.hist 128)) *. risk x p.peer);
      assert (D.expect (R.draws sel policy) score == D.expect base (D.indicator #S.draw (mismatch x p.peer)));
      assert (row a == D.expect (R.draws sel policy) score) in
  FStar.Classical.forall_intro one; D.expect_ext prior row cost;
  D.expect_bind #A.path #R.path prior visit test

module Commit = Atlas.KeySchedule.ActiveOfferRefreshCommit
module Native = Atlas.KeySchedule.ActiveOfferRefreshNative
module N = Atlas.KeySchedule.ActiveHandshake
module L = Atlas.KeySchedule.ActiveBufferedEndpoint
module I = Atlas.KeySchedule.ActivePairInterleaving
module J = Atlas.KeySchedule.ActivePairOfferJournal
module F = Atlas.KeySchedule.ActiveClassicalFlight
module St = Atlas.KeySchedule.ActiveOfferRefreshStamp
module P = Atlas.KeySchedule.ClientHelloSampling
module E = SSProve.Stopped

let boundary (native:bool) client blank b k a d f x p db (_:unit{not TLS13.KEX.client_offers_hybrid})
  (accept:I.boundary L.local -> Tot bool) (skip:A.path -> Tot bool) (path:R.path) =
  let prior,sampled = path in match sampled with
  | R.Skipped -> D.indicator skip prior
  | R.Attempt _ draw ->
    match snd (snd prior),St.projection client blank x db () path with
    | J.Guess st (Some (N.Drive i o cap)) rem,E.Normal (out,_) ->
      if native then (match st.world.at i with | Some c ->
        if c.N.live && c.N.side = N.Server && cap <= st.world.output_left && F.selected d c.N.local then
          D.probability (Commit.wait client i blank b k a rem (Native.successor b k d f x p i o cap st c draw).world) accept
        else 0.0R | None -> 0.0R)
      else (match Commit.committed b blank out with | Some (w,r) -> D.probability (Commit.wait client i blank b k a r w) accept
        | None -> 0.0R)
    | _ -> 0.0R

private let bounds native client blank b k a d f x p db (_:unit{not TLS13.KEX.client_offers_hybrid}) accept skip (path:R.path) :
  Lemma (let n = boundary native client blank b k a d f x p db () accept skip path in 0.0R <=. n /\ n <=. 1.0R) =
  let prior,sampled = path in match sampled with
  | R.Skipped -> if skip prior then () else ()
  | R.Attempt _ draw ->
    match snd (snd prior),St.projection client blank x db () path with
    | J.Guess st (Some (N.Drive i o cap)) rem,E.Normal (out,_) ->
      if native then (match st.world.at i with | Some c ->
        if c.N.live && c.N.side = N.Server && cap <= st.world.output_left && F.selected d c.N.local then
          D.probability_bounds (Commit.wait client i blank b k a rem (Native.successor b k d f x p i o cap st c draw).world) accept
        | None -> ())
      else (match Commit.committed b blank out with | Some (w,r) -> D.probability_bounds (Commit.wait client i blank b k a r w) accept | _ -> ())
    | _ -> ()

let difference client blank b k a d f (x:X.functions{X.realizes x}) (p:P.p256_public_function{P.realizes_p256 p}) policy db
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (accept:I.boundary L.local -> Tot bool) skip (prior:D.dist A.path) :
  Lemma (let paths = R.joint client blank d f policy prior in
    let score mode = D.expect paths (boundary mode client blank b k a d f x p db () accept skip) in
    Atlas.KeySchedule.ActiveAppPlanBind.gap (score true) (score false) (D.expect prior (charge client blank d f x policy))) =
  let paths = R.joint client blank d f policy prior in let bad = D.indicator #R.path (event x) in
  let yes = boundary true client blank b k a d f x p db () accept skip in
  let no = boundary false client blank b k a d f x p db () accept skip in
  let ok = Commit.resumes client blank b k a d f x p db () (D.indicator accept) in
  Commit.supported client blank b k a d f x p policy db () prior (D.indicator accept);
  let each (path:R.path{ok path}) : Lemma (yes path <=. no path +. bad path /\ no path <=. yes path +. bad path) =
    if event x path then (
      bounds true client blank b k a d f x p db () accept skip path;
      bounds false client blank b k a d f x p db () accept skip path)
    else match snd path with | R.Skipped -> () | R.Attempt plan draw ->
      let E.Normal (out,_) = St.projection client blank x db () path in
      let J.Guess st (Some (N.Drive i o cap)) rem = snd (snd (fst path)) in
      let Some (w,r) = Commit.committed b blank out in let Some c = st.world.at i in
      assert (yes path == no path) in
  FStar.Classical.forall_intro each;
  D.supported_mono paths ok (fun path -> yes path <=. no path +. bad path);
  D.supported_mono paths ok (fun path -> no path <=. yes path +. bad path);
  D.expect_mono paths yes (fun path -> no path +. bad path);
  D.expect_mono paths no (fun path -> yes path +. bad path);
  D.expect_add paths no bad; D.expect_add paths yes bad;
  exact client blank d f x policy prior
