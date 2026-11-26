module Atlas.KeySchedule.ActiveGuardedPairCut

module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module Once = Atlas.KeySchedule.ActiveClientOnce
module Names = Atlas.KeySchedule.ActiveSessionNames
module Cut = Atlas.KeySchedule.ActivePairCut
module Named = Atlas.KeySchedule.ActivePairNamedStartup
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module P = Atlas.KeySchedule.ActiveTraceProjection
module N = Atlas.KeySchedule.ActiveHandshake
module D = SSProve.Distribution
module B = TLS13.Bytes

let local (inv:Guard.domain E.local) (initial x:E.local) =
  inv N.Client x /\ Once.once initial x

private let stable (inv:Guard.domain E.local)
  (k:N.kernel E.local{Guard.implements inv k E.project Check.spec}) (initial:E.local{Once.initial_drive k initial}) :
  Lemma (Names.stable k N.Client (local inv initial)) =
  introduce forall (x:E.local) hist input cap (work:pos). local inv initial x ==>
    D.supported (k.drive N.Client x hist input cap work) (fun q -> q.outcome == N.Running ==> local inv initial q.local')
  with introduce _ ==> _ with (
    let d = k.drive N.Client x hist input cap work in
    let valid (q:N.quantum E.local N.Client (B.length input) cap) = inv N.Client q.local' /\
      Check.spec N.Client (E.project x) hist input cap work (P.quantum E.project q) in
    Guard.at inv E.project Check.spec k N.Client x hist input cap work;
    let cont (q:N.quantum E.local N.Client (B.length input) cap) = q.outcome == N.Running ==> Once.once initial q.local' in
    (if x == initial then (
      eliminate forall h bs c (w:pos). D.supported (k.drive N.Client initial h bs c w)
        (fun q -> q.outcome == N.Running ==> Once.once initial q.local') with hist input cap work)
    else (
      let one (q:N.quantum E.local N.Client (B.length input) cap) : Lemma (valid q ==> cont q) =
        if valid q then Once.stamp x q in
      FStar.Classical.forall_intro one; D.supported_mono d valid cont));
    D.supported_conj d valid cont;
    D.supported_mono d (fun q -> valid q /\ cont q) (fun q -> q.outcome == N.Running ==> local inv initial q.local'));
  assert (Names.stable k N.Client (local inv initial)) by (
    FStar.Tactics.norm [delta_only [`%Names.stable]; iota; zeta]; FStar.Tactics.smt ())

// Recover the initializer for this name, not merely an existential startup.
let client (inv:Guard.domain E.local) (k:N.kernel E.local{Guard.implements inv k E.project Check.spec})
  (w:N.world E.local{Names.tracks k w}) (i:N.sid)
  (c:N.cell E.local{w.at i == Some c /\ c.live /\ c.side == N.Client})
  (name:B.bytes{Names.name N.Client i w.public_log == Some name /\ inv N.Client (k.init_client name) /\
    Once.initial_drive k (k.init_client name)}) :
  Lemma (local inv (k.init_client name) c.local) =
  let p = local inv (k.init_client name) in stable inv k (k.init_client name);
  assert (Names.slot k w i /\ Names.born k N.Client name p);
  eliminate forall (pred:E.local -> prop). Names.born k N.Client name pred /\ Names.stable k N.Client pred ==> pred c.local with p

private let steps = Atlas.KeySchedule.ActivePairClientDomain.steps

let at_boundary (inv:Guard.domain E.local) (cut:Cut.boundary E.local) =
  match cut with | Cut.Done st | Cut.Pending st _ _ -> Guard.holds inv E.project Check.spec st /\ Peer.checked st

let checked (inv:Guard.domain E.local) (st:T.state E.local{Guard.holds inv E.project Check.spec st}) :
  Lemma (Peer.checked st) = steps (P.trace E.project st.past)

let rec before (inv:Guard.domain E.local)
  (k:N.kernel E.local{Guard.initializes inv k /\ Guard.implements inv k E.project Check.spec})
  (b:N.limits) (a:N.strategy) (skip fuel:nat) (st:T.state E.local{Guard.holds inv E.project Check.spec st}) :
  Lemma (D.supported (Cut.before b k a skip fuel st) (at_boundary inv)) (decreases fuel) =
  steps (P.trace E.project st.past);
  if fuel > 0 then (
    let r = fuel-1 in let ok = at_boundary inv in let branch = Cut.branch b k a skip r st in
    let one ch : Lemma (D.supported (branch ch) ok) =
      if skip > 0 then match ch with | None -> () | Some act ->
        let d = T.step b k st act in let next = Cut.before b k a (skip-1) r in
        let valid = Guard.holds inv E.project Check.spec in
        Guard.step inv E.project Check.spec b k st act;
        let sub mid : Lemma (valid mid ==> D.supported (next mid) ok) =
          if valid mid then before inv k b a (skip-1) r mid in
        FStar.Classical.forall_intro sub;
        D.supported_mono d valid (fun mid -> D.supported (next mid) ok); D.supported_bind d next ok in
    Cut.stopped_round b k a skip fuel st;
    FStar.Classical.forall_intro one;
    D.supported_all (a st.world.public_log) (fun ch -> D.supported (branch ch) ok);
    D.supported_bind (a st.world.public_log) branch ok)

let entry (inv:Guard.domain E.local)
  (k:N.kernel E.local{Guard.initializes inv k /\ Guard.implements inv k E.project Check.spec})
  (b:N.limits) (a:N.strategy) (i:nat) :
  Lemma (let st:T.state E.local = {past=[];world=N.initial b} in
    D.supported (Cut.before b k a i b.actions st) (at_boundary inv)) =
  let st:T.state E.local = {past=[];world=N.initial b} in let d = Cut.before b k a i b.actions st in
  Named.entry b k a i;
  let ok (z:Cut.boundary E.local) = Named.at_cut k z /\ Cut.ordinal i z in
  let one (z:Cut.boundary E.local) : Lemma (ok z ==> at_boundary inv z) =
    if ok z then match z with | Cut.Done u | Cut.Pending u _ _ ->
      Guard.from_history inv E.project Check.spec k u; steps (P.trace E.project u.past) in
  FStar.Classical.forall_intro one; D.supported_mono d ok (at_boundary inv)

module Chain = Atlas.KeySchedule.ActiveSessionChain
module Gate = Atlas.KeySchedule.ActivePairGate

private let take_length (b:B.bytes) (n:nat{n <= B.length b}) : Lemma (B.length (B.take n b) == n) =
  FStar.Seq.lemma_len_slice b 0 n

// The challenge may force a sample outside the original drive law. Only
// the replacement quantum's local contract is needed to restart the run.
let substitute (inv:Guard.domain E.local) (k:N.kernel E.local)
  (st:T.state E.local{Guard.holds inv E.project Check.spec st}) (i:N.sid)
  (c:N.cell E.local{st.world.at i == Some c /\ c.live}) (n:nat{n <= B.length c.pending})
  (cap:nat{cap <= st.world.output_left}) (work:nat{work <= st.world.work_left}) (act:N.action)
  (q:N.quantum E.local c.side n cap{inv c.side q.local' /\ Check.spec c.side (E.project c.local)
    st.world.rng (B.take n c.pending) cap work (P.quantum E.project q)}) :
  Lemma (Guard.holds inv E.project Check.spec (T.driven k st i c n cap work act q)) =
  take_length c.pending n;
  let u = T.driven k st i c n cap work act q in
  Chain.drive_table st.world i c n cap work q; P.logs E.project st.past;
  introduce forall j (cell:N.cell E.local). u.world.at j == Some cell ==> inv cell.side cell.local with (
    if u.world.at j == Some cell && j <> i then assert (st.world.at j == Some cell))

let future (inv:Guard.domain E.local)
  (k:N.kernel E.local{Guard.initializes inv k /\ Guard.implements inv k E.project Check.spec})
  (b:N.limits) (a:N.strategy) (fuel:nat) (st:T.state E.local{Guard.holds inv E.project Check.spec st}) :
  Lemma (D.supported (T.run b k a fuel st) (Peer.extends_checked st)) =
  let d = T.run b k a fuel st in let ok = Guard.holds inv E.project Check.spec in
  Guard.run inv E.project Check.spec b k a fuel st; Gate.suffix b k a fuel st;
  D.supported_conj d ok (Gate.extends st.past);
  let one (u:T.state E.local) : Lemma (ok u /\ Gate.extends st.past u ==> Peer.extends_checked st u) =
    if ok u then steps (P.trace E.project u.past) in
  FStar.Classical.forall_intro one;
  D.supported_mono d (fun u -> ok u /\ Gate.extends st.past u) (Peer.extends_checked st)

let forced_future (inv:Guard.domain E.local)
  (k:N.kernel E.local{Guard.initializes inv k /\ Guard.implements inv k E.project Check.spec})
  (b:N.limits) (a:N.strategy) (fuel:nat) (st:T.state E.local{Guard.holds inv E.project Check.spec st}) (act:N.action) :
  Lemma (D.supported (T.follow b k st (T.run b k a fuel) (Some act)) (Peer.extends_checked st)) =
  let d = T.step b k st act in let next = T.run b k a fuel in
  let ok = Guard.holds inv E.project Check.spec in
  Guard.step inv E.project Check.spec b k st act; Gate.suffix_step b k st act;
  D.supported_conj d ok (Gate.extends st.past);
  let sub mid : Lemma (ok mid /\ Gate.extends st.past mid ==> D.supported (next mid) (Peer.extends_checked st)) =
    if ok mid /\ Gate.extends st.past mid then (
      future inv k b a fuel mid;
      let one out : Lemma (Peer.extends_checked mid out ==> Peer.extends_checked st out) =
        if Peer.extends_checked mid out then Gate.link st.past mid out in
      FStar.Classical.forall_intro one;
      D.supported_mono (next mid) (Peer.extends_checked mid) (Peer.extends_checked st)) in
  FStar.Classical.forall_intro sub;
  D.supported_mono d (fun mid -> ok mid /\ Gate.extends st.past mid)
    (fun mid -> D.supported (next mid) (Peer.extends_checked st));
  D.supported_bind d next (Peer.extends_checked st)
