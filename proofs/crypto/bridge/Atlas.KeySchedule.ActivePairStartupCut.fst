module Atlas.KeySchedule.ActivePairStartupCut

open FStar.Real
module C = Atlas.KeySchedule.ActivePairCut
module Gate = Atlas.KeySchedule.ActivePairGate
module T = Atlas.KeySchedule.ActiveChronology
module Cut = Atlas.KeySchedule.ActiveCut
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module P = Atlas.KeySchedule.ActiveTraceProjection
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Pos = Atlas.KeySchedule.ActivePairPositions
module Guess = Atlas.KeySchedule.ActiveCutGuess
module H = Atlas.KeySchedule.ActiveCollisionReport
module O = Atlas.KeySchedule.ActiveStartupOrigin
module Replay = Atlas.KeySchedule.ActiveStartupReplay
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module B = TLS13.Bytes
module L = FStar.List.Tot

#set-options "--z3rlimit 10"

let installed (t:Cut.tick E.local) = match t with
  | Cut.Quiet _ -> false | Cut.Ran _ c _ _ _ q ->
    c.side = N.Client && None? (O.stored c.local.conn) && Some? (O.stored q.local'.conn)

let required (h:H.hash) (i j:nat) (out:T.state E.local{Hit.hit h (i,j) out})
  (old:list (Cut.tick E.local){L.length old == i}) (t:Cut.tick E.local) (future:list (Cut.tick E.local)) :
  Lemma (requires out.past == L.append future (t::old)) (ensures installed t) =
  let Some (_,sid) = Guess.first_bad out.past in let Some raw = Cut.first sid out.past in
  let r = P.cut E.project raw in
  assert (Pos.guard r sid i j);
  assert (Some? (Pos.start sid i r.prior));
  (match Pos.at i r.prior with | Some (Cut.Ran _ _ _ _ _ _) -> () | _ -> false_elim ());
  Pos.within i r.prior; P.logs E.project raw.prior;
  Gate.report_tick sid out raw old t future;
  match t with | Cut.Ran _ _ _ _ _ _ -> () | Cut.Quiet _ -> false_elim ()

private let rec zero (#s:Type0) (d:D.dist s) (p:s -> GTot bool) :
  Lemma (requires D.supported d (fun x -> not (p x))) (ensures G.probability d p == 0.0R) (decreases d) =
  match d with | D.Weighted _ l r | D.Choice l r -> zero l p; zero r p | _ -> ()

let missed (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (fuel:nat) (h:H.hash) (i j:nat)
  (old:list (Cut.tick E.local){L.length old == i}) (t:Cut.tick E.local{not (installed t)})
  (st:T.state E.local{st.past == t::old}) :
  Lemma (G.probability (T.run b k a fuel st) (Hit.hit h (i,j)) == 0.0R) =
  let law = T.run b k a fuel st in Gate.suffix b k a fuel st;
  let one (out:T.state E.local) : Lemma (Gate.extends st.past out ==> not (Hit.hit h (i,j) out)) =
    if Gate.extends st.past out /\ Hit.hit h (i,j) out then
      eliminate exists future. out.past == L.append future st.past with (required h i j out old t future) in
  FStar.Classical.forall_intro one; D.supported_mono law (Gate.extends st.past) (fun x -> not (Hit.hit h (i,j) x));
  zero law (Hit.hit h (i,j))

let after (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (fuel:nat) (h:H.hash) (i j:nat)
  (st:T.state E.local) (client:N.sid) (offered:nat) (cap:nat{cap <= st.world.output_left})
  (c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client})
  (q:N.quantum E.local N.Client (min offered (B.length c.pending)) cap) =
  let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  if Some? (O.stored c.local.conn) || None? (O.stored q.local'.conn) then 0.0R else
  G.probability (T.run b k a fuel (T.driven k st client c n cap work (N.Drive client offered cap) q)) (Hit.hit h (i,j))

let charged (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (h:H.hash) (i j:nat) (x:C.boundary E.local) =
  match x with | C.Pending st (Some (N.Drive client offered cap)) fuel ->
    (match st.world.at client with | Some c ->
      if c.side = N.Client && c.live && cap <= st.world.output_left && st.world.work_left > 0 then
        let input = B.take (min offered (B.length c.pending)) c.pending in
        G.expect (k.drive N.Client c.local st.world.rng input cap (min b.per_drive st.world.work_left))
          (after b k a fuel h i j st client offered cap c)
      else 0.0R | None -> 0.0R)
  | _ -> 0.0R

private let short (h:H.hash) (i j:nat) (st:T.state E.local{L.length st.past <= i}) :
  Lemma (not (Hit.hit h (i,j) st)) =
  if Hit.hit h (i,j) st then (
    let Some (_,sid) = Guess.first_bad st.past in let Some raw = Cut.first sid st.past in let r = P.cut E.project raw in
    Guess.exact st.past; P.logs E.project raw.prior;
    assert (Some? (Pos.start sid i r.prior));
    match Pos.at i r.prior with | Some _ -> Pos.within i r.prior | None -> false_elim ())

private let rec ext (#s:Type0) (d:D.dist s) (f g:s -> GTot real) :
  Lemma (requires D.supported d (fun x -> f x == g x)) (ensures G.expect d f == G.expect d g) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> ext l f g; ext r f g | _ -> ()

let pending (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (h:H.hash) (i j:nat)
  (x:C.boundary E.local{C.ordinal i x}) :
  Lemma (G.probability (C.resume b k a x) (Hit.hit h (i,j)) == charged b k a h i j x) =
  let test = G.indicator (Hit.hit h (i,j)) in
  match x with | C.Done st | C.Pending st None _ -> short h i j st
  | C.Pending st (Some act) fuel ->
    let law = T.step b k st act in let run = T.run b k a fuel in let value u = G.expect (run u) test in
    G.bind law run test;
    if not (T.enabled b st.world act) then (
      let t = Cut.Quiet (T.disclosure k act) in
      let one (u:T.state E.local) : Lemma (u.past == t::st.past ==> value u == 0.0R) =
        if u.past == t::st.past then missed b k a fuel h i j st.past t u in
      FStar.Classical.forall_intro one;
      D.supported_mono law (fun u -> u.past == t::st.past) (fun u -> value u == 0.0R);
      G.agrees law value (fun _ -> 0.0R);
      D.expect_scale law 0.0R (fun _ -> 1.0R);
      D.expect_ext law (fun _ -> 0.0R) (fun _ -> 0.0R *. 1.0R);
      match act with | N.Drive sid _ _ -> (match st.world.at sid with | Some _ | None -> ()) | _ -> ())
    else match act with | N.Drive sid offered cap ->
      let Some c = st.world.at sid in let n = min offered (B.length c.pending) in let input = B.take n c.pending in
      let work = min b.per_drive st.world.work_left in let d = k.drive c.side c.local st.world.rng input cap work in
      let finish = T.drive_result k st sid c n cap work act in let leaf q = G.expect (finish q) value in
      T.driven_step b k st sid offered cap c;
      assert (law == D.bind d finish);
      assert (C.resume b k a x == D.bind law run);
      calc (==) {
        G.probability (C.resume b k a x) (Hit.hit h (i,j));
        == {} G.expect (D.bind law run) test;
        == {G.bind law run test} G.expect law (fun u -> G.expect (run u) test);
        == {D.supported_all law (fun u -> G.expect (run u) test == value u);
            ext law (fun u -> G.expect (run u) test) value} G.expect law value;
        == {} G.expect (D.bind d finish) value;
        == {G.bind d finish value} G.expect d (fun q -> G.expect (finish q) value);
        == {D.supported_all d (fun q -> G.expect (finish q) value == leaf q);
            ext d (fun q -> G.expect (finish q) value) leaf} G.expect d leaf;
      };
      (match c.side with | N.Client ->
        let score = after b k a fuel h i j st sid offered cap c in
        let one (q:N.quantum E.local N.Client n cap) : Lemma (leaf q == score q) =
          let t = Cut.Ran sid c input cap work q in
          if not (installed t) then missed b k a fuel h i j st.past t (T.driven k st sid c n cap work act q) in
        FStar.Classical.forall_intro one; D.supported_all d (fun q -> leaf q == score q); ext d leaf score;
        assert (charged b k a h i j x == G.expect d score)
       | N.Server ->
        let one (q:N.quantum E.local N.Server n cap) : Lemma (leaf q == 0.0R) =
          missed b k a fuel h i j st.past (Cut.Ran sid c input cap work q) (T.driven k st sid c n cap work act q) in
        FStar.Classical.forall_intro one; D.supported_all d (fun q -> leaf q == 0.0R);
        G.agrees d leaf (fun _ -> 0.0R); D.expect_scale d 0.0R (fun _ -> 1.0R);
        D.expect_ext d (fun _ -> 0.0R) (fun _ -> 0.0R *. 1.0R))
    | _ -> false_elim ()

let score (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (h:H.hash) (i j:nat) :
  Lemma (let init:T.state E.local = {past=[];world=N.initial b} in
    G.probability (T.experiment b k a) (Hit.hit h (i,j)) ==
    G.expect (C.before b k a i b.actions init) (charged b k a h i j)) =
  let init:T.state E.local = {past=[];world=N.initial b} in let d = C.before b k a i b.actions init in
  let full x = G.probability (C.resume b k a x) (Hit.hit h (i,j)) in
  let one x : Lemma (C.ordinal i x ==> full x == charged b k a h i j x) =
    if C.ordinal i x then pending b k a h i j x in
  FStar.Classical.forall_intro one; C.counted b k a i b.actions init;
  D.supported_mono d (C.ordinal i) (fun x -> full x == charged b k a h i j x);
  ext d full (charged b k a h i j); C.exact b k a i b.actions init;
  G.bind d (C.resume b k a) (G.indicator (Hit.hit h (i,j)));
  assert (T.experiment b k a == T.run b k a b.actions init)

module X = Atlas.KeySchedule.X25519
module Hello = Atlas.KeySchedule.ClientHelloSampling
module RNG = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module Client = Atlas.KeySchedule.ActiveClientSession

// The existing setup law permits a no-start dispatch even on a ready
// endpoint. Such a branch scores zero; do not condition it away.
let sampled (b:N.limits) (k:N.kernel E.local{P.implements k E.project Client.contract /\ O.startup_phase k})
  (a:N.strategy) (h:H.hash) (i j:nat) (st:T.state E.local{L.length st.past == i})
  (sid:N.sid) (offered:nat) (cap:nat{cap <= st.world.output_left}) (fuel:nat)
  (c:N.cell E.local{st.world.at sid == Some c /\ c.side == N.Client /\ c.live /\ st.world.work_left > 0}) :
  Lemma (let n = min offered (B.length c.pending) in
    let v = charged b k a h i j (C.Pending st (Some (N.Drive sid offered cap)) fuel) in
    v == 0.0R \/
    (exists (ticks:pos) (ep:E.local{Replay.ready ticks ep}) (f:X.functions) (p:Hello.p256_public_function)
      (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy}) (hist:RT.trace).
      c.local == ep /\ RT.public_history hist == st.world.rng /\
      v == G.expect (E.client_start ep policy st.world.rng f p n cap) (after b k a fuel h i j st sid offered cap c))) =
  let n = min offered (B.length c.pending) in let input = B.take n c.pending in
  let work = min b.per_drive st.world.work_left in let hist = st.world.rng in
  let d = k.drive N.Client c.local hist input cap work in let value = after b k a fuel h i j st sid offered cap c in
  O.dispatch k N.Client c.local hist input cap work;
  let v = charged b k a h i j (C.Pending st (Some (N.Drive sid offered cap)) fuel) in
  assert (v == G.expect d value);
  if D.supported d (Replay.frame N.Client c.local) then (
    let one (q:N.quantum E.local N.Client n cap) : Lemma (Replay.frame N.Client c.local q ==> value q == 0.0R) = () in
    FStar.Classical.forall_intro one; D.supported_mono d (Replay.frame N.Client c.local) (fun q -> value q == 0.0R);
    G.agrees d value (fun _ -> 0.0R); D.expect_scale d 0.0R (fun _ -> 1.0R);
    D.expect_ext d (fun _ -> 0.0R) (fun _ -> 0.0R *. 1.0R))
  else
    eliminate exists (ticks:pos) (ep:E.local{Replay.ready ticks ep}) (f:X.functions) (p:Hello.p256_public_function)
      (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy}) (trace:RT.trace).
      c.local == ep /\ RT.public_history trace == hist /\ d == E.client_start ep policy hist f p n cap with (
        introduce exists (ticks:pos) (ep:E.local{Replay.ready ticks ep}) (f:X.functions) (p:Hello.p256_public_function)
          (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy}) (trace:RT.trace).
          c.local == ep /\ RT.public_history trace == hist /\
          v == G.expect (E.client_start ep policy hist f p n cap) value
        with ticks ep f p rng policy trace and ())
