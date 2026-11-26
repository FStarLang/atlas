module Atlas.KeySchedule.ActivePairNamedStartup

module U = Atlas.KeySchedule.ActivePairOfferCoupling
module Z = Atlas.KeySchedule.ActivePairOfferStartup
module R = Atlas.KeySchedule.ActivePairStartupResidual
module A = Atlas.KeySchedule.ActivePairOfferResidual
module C = Atlas.KeySchedule.ActivePairCut
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Names = Atlas.KeySchedule.ActiveSessionNames
module D = SSProve.Distribution
module L = FStar.List.Tot
module SZ = FStar.SizeT
module B = TLS13.Bytes

#set-options "--z3rlimit 10"

let valid (#s:Type0) (k:N.kernel s) (st:T.state s) =
  T.invariant k st /\ Names.tracks k st.world

let at_cut (#s:Type0) (k:N.kernel s) (cut:C.boundary s) =
  match cut with | C.Done st | C.Pending st _ _ -> valid k st

private let rec pull (#s:Type0) (k:N.kernel s) (d:D.dist (T.state s)) :
  Lemma (requires D.supported (D.map (fun (u:T.state s) -> u.world) d) (Names.tracks k))
    (ensures D.supported d (fun u -> Names.tracks k u.world)) (decreases d) =
  match d with | D.Weighted _ l r | D.Choice l r -> pull k l; pull k r | _ -> ()

let rec cuts (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (st:T.state s{valid k st}) :
  Lemma (D.supported (C.before b k a skip fuel st) (at_cut k)) (decreases fuel) =
  if fuel > 0 then (
    let r = fuel-1 in let branch = C.branch b k a skip r st in
    let one ch : Lemma (D.supported (branch ch) (at_cut k)) =
      if skip > 0 then match ch with | None -> () | Some act ->
        let d = T.step b k st act in let next = C.before b k a (skip-1) r in
        Names.step b k st.world act; pull k d;
        D.supported_mono d (fun u -> T.invariant k st ==> T.invariant k u) (T.invariant k);
        D.supported_conj d (T.invariant k) (fun u -> Names.tracks k u.world);
        let sub (u:T.state s) : Lemma (valid k u ==> D.supported (next u) (at_cut k)) =
          if valid k u then cuts b k a (skip-1) r u in
        FStar.Classical.forall_intro sub;
        D.supported_mono d (fun u -> T.invariant k u /\ Names.tracks k u.world) (fun u -> D.supported (next u) (at_cut k));
        D.supported_bind d next (at_cut k) in
    C.stopped_round b k a skip fuel st;
    FStar.Classical.forall_intro one; D.supported_all (a st.world.public_log) (fun ch -> D.supported (branch ch) (at_cut k));
    D.supported_bind (a st.world.public_log) branch (at_cut k))

let entry (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (i:nat) :
  Lemma (let st:T.state s = {past=[];world=N.initial b} in
    D.supported (C.before b k a i b.actions st) (fun z -> at_cut k z /\ C.ordinal i z)) =
  let st:T.state s = {past=[];world=N.initial b} in
  cuts b k a i b.actions st; C.counted b k a i b.actions st;
  D.supported_conj (C.before b k a i b.actions st) (at_cut k) (C.ordinal #s i)

private let gap (i:nat) (j:nat{i < j}) : n:nat{i+1+n == j} = j-i-1

let first (client:N.sid) (i:nat) (j:nat{i < j}) (p:U.profile) (k:A.kernel p)
  (name:B.bytes) (ticks:SZ.t{SZ.v ticks > 0 /\ not TLS13.KEX.client_offers_hybrid /\
    k.init_client name == E.initial_client p.cfg ticks})
  (st:T.state E.local{valid k st /\ L.length st.past == i /\ st.world.work_left > 0 /\
    Names.name N.Client client st.world.public_log == Some name /\ not (Names.driven client st.world.public_log)})
  (c:N.cell E.local{st.world.at client == Some c /\ c.side == N.Client /\ c.live})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (fuel:nat) :
  z:Z.cut client p{R.viable client i j p k z /\ z.ep == c.local /\ z.st == st /\ z.cell == c /\
    z.ep.physical == B.empty /\ z.ep.ahead == B.empty /\ z.ticks == SZ.v ticks /\
    z.offered == offered /\ z.cap == cap /\ z.fuel == fuel} =
  assert (Names.slot k st.world client);
  let ep = E.initial_client p.cfg ticks in
  let z:Z.cut client p = {st;ticks=SZ.v ticks;ep;cell=c;offered;cap;skip=gap i j;fuel} in
  assert (i+1+z.skip == j); assert (T.invariant k z.st /\ Names.tracks k z.st.world);
  assert (R.viable client i j p k z); z

open FStar.Real
module Realize = Atlas.KeySchedule.ActiveStartupRealization
module Replay = Atlas.KeySchedule.ActiveStartupReplay
module Start = Atlas.KeySchedule.ActiveStartupOrigin
module Cut = Atlas.KeySchedule.ActivePairStartupCut
module X = Atlas.KeySchedule.X25519
module Hello = Atlas.KeySchedule.ClientHelloSampling
module RNG = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module G = Atlas.KeySchedule.ActiveGhostScore
module H = Atlas.KeySchedule.ActiveCollisionReport

private let rec zero (#s:Type0) (d:D.dist s) (score:s -> GTot real) :
  Lemma (requires D.supported d (fun u -> score u == 0.0R)) (ensures G.expect d score == 0.0R) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> zero l score; zero r score | _ -> ()

let scored (client:N.sid) (i j:nat{i < j}) (b:N.limits) (p:U.profile)
  (k:A.kernel p{Start.startup_phase k /\ Atlas.KeySchedule.ActiveTraceProjection.implements k E.project
    Atlas.KeySchedule.ActiveClientSession.contract}) (a:N.strategy) (h:H.hash)
  (z:Z.cut client p{R.viable client i j p k z})
  (actual:X.functions{X.realizes actual}) (pub:Hello.p256_public_function{Hello.realizes_p256 pub}) :
  Lemma (let v = Cut.charged b k a h i j (C.Pending z.st (Some (N.Drive client z.offered z.cap)) z.fuel) in
    v == 0.0R \/ (exists (src:RNG.source) (policy:RNG.failure_policy{RNG.per_call src policy}) (trace:RT.trace).
      RT.public_history trace == z.st.world.rng /\ v == G.expect
        (E.client_start z.ep policy z.st.world.rng actual pub (Z.available z) z.cap) (R.issued client i j b p k a h z))) =
  let hist = z.st.world.rng in let n = Z.available z in let input = B.take n z.cell.pending in
  let work = min b.per_drive z.st.world.work_left in let d = k.drive N.Client z.ep hist input z.cap work in
  let v = Cut.charged b k a h i j (C.Pending z.st (Some (N.Drive client z.offered z.cap)) z.fuel) in
  Realize.dispatch k z.ep hist input z.cap work actual pub;
  if D.supported d (Replay.frame N.Client z.ep) then (
    let value = Cut.after b k a z.fuel h i j z.st client z.offered z.cap z.cell in
    let one (q:N.quantum E.local N.Client n z.cap) : Lemma (Replay.frame N.Client z.ep q ==> value q == 0.0R) = () in
    FStar.Classical.forall_intro one; D.supported_mono d (Replay.frame N.Client z.ep) (fun q -> value q == 0.0R);
    zero d value;
    assert (v == G.expect d value))
  else
    eliminate exists (ticks:pos) (x:E.local{Replay.ready ticks x})
      (src:RNG.source) (policy:RNG.failure_policy{RNG.per_call src policy}) (trace:RT.trace).
      z.ep == x /\ RT.public_history trace == hist /\ d == E.client_start x policy hist actual pub (B.length input) z.cap
    with (R.exact client i j b p k a h z actual pub policy;
      introduce exists (rng:RNG.source) (pol:RNG.failure_policy{RNG.per_call rng pol}) (t:RT.trace).
        RT.public_history t == hist /\ v == G.expect (E.client_start z.ep pol hist actual pub n z.cap)
          (R.issued client i j b p k a h z)
      with src policy trace and ())
