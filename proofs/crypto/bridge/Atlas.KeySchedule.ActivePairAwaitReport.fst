module Atlas.KeySchedule.ActivePairAwaitReport

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module C = Atlas.KeySchedule.ActiveCut
module T = Atlas.KeySchedule.ActiveChronology
module P = Atlas.KeySchedule.ActiveTraceProjection
module J = Atlas.KeySchedule.ActivePairJournalCut
module Gate = Atlas.KeySchedule.ActivePairGate
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module I = Atlas.KeySchedule.ActivePairInterleaving
module H = Atlas.KeySchedule.ActiveCollisionReport
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Guess = Atlas.KeySchedule.ActiveCutGuess
module Pos = Atlas.KeySchedule.ActivePairPositions
module L = FStar.List.Tot
module B = TLS13.Bytes
module D = SSProve.Distribution

// An old report is possible, but it cannot charge the selected refresh.
let waiting (client:N.sid) (i j:nat) (st:T.state E.local) =
  let ts = P.trace E.project st.past in
  i < L.length ts /\ Peer.owner client i ts /\
  (match C.first client ts with | None -> True | Some r -> L.length r.prior <= j)

let excludes (client:N.sid) (i j:nat{i < j}) (hash:H.hash) (st:T.state E.local{waiting client i j st}) :
  Lemma (not (Hit.hit hash (i,j) st)) =
  if Hit.hit hash (i,j) st then (
    let Some (_,sid) = Guess.first_bad st.past in let Some raw = C.first sid st.past in
    let r = P.cut E.project raw in let ts = P.trace E.project st.past in
    assert (Pos.guard r sid i j); P.first E.project sid st.past;
    Peer.report_client client i j ts [] r sid; Pos.within j r.prior)

private let cons (client:N.sid) (i j:nat) (st:T.state E.local{waiting client i j st})
  (t:C.tick E.local) (out:T.state E.local{out.past == t::st.past}) :
  Lemma (requires (match t with | C.Quiet _ -> True | C.Ran sid _ _ _ _ _ -> sid <> client))
    (ensures waiting client i j out) =
  let ts = P.trace E.project st.past in let v = P.tick E.project t in
  Gate.fixed [v] ts i;
  match t with | C.Quiet _ -> () | C.Ran _ c _ _ _ _ -> (match c.side with | N.Client | N.Server -> ())

let silent_client (client:N.sid) (i j:nat{i < j}) (b:N.limits) (k:N.kernel E.local)
  (a:N.strategy) (hash:H.hash) (remaining:nat) (st:T.state E.local{waiting client i j st /\ j < L.length st.past})
  (cell:N.cell E.local{st.world.at client == Some cell /\ cell.live /\ cell.side == N.Client})
  (offered:nat) (cap:nat{cap <= st.world.output_left})
  (q:N.quantum E.local N.Client (min offered (B.length cell.pending)) cap{q.milestones == []}) :
  Lemma (let n = min offered (B.length cell.pending) in let work = min b.per_drive st.world.work_left in
    let post = T.driven k st client cell n cap work (N.Drive client offered cap) q in
    waiting client i j post /\ (q.outcome <> N.Running ==>
      Atlas.KeySchedule.ActiveGhostScore.probability (T.run b k a remaining post) (Hit.hit hash (i,j)) == 0.0R)) =
  let ts = P.trace E.project st.past in let n = min offered (B.length cell.pending) in
  let work = min b.per_drive st.world.work_left in let t = C.Ran client cell (B.take n cell.pending) cap work q in
  let tick = P.tick E.project t in let post = T.driven k st client cell n cap work (N.Drive client offered cap) q in
  P.logs E.project st.past; Gate.fixed [tick] ts i;
  assert (P.trace E.project post.past == tick::ts);
  assert (C.here client tick ts == None /\ C.first client (tick::ts) == C.first client ts);
  if q.outcome <> N.Running then (
    assert (Peer.stopped client (tick::ts));
    Peer.closed client i j hash b k a remaining post)

private let ordinary (client:N.sid) (mask:(N.sid -> bool){mask client}) (i j:nat) (b:N.limits) (k:N.kernel E.local)
  (st:T.state E.local{waiting client i j st}) (act:N.action{not (I.target mask st.world act)}) :
  Lemma (D.supported (T.step b k st act) (waiting client i j)) =
  let ok = waiting client i j in
  if T.enabled b st.world act then (
    let N.Drive sid offered cap = act in let Some c = st.world.at sid in
    let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
    let input = B.take n c.pending in let d = k.drive c.side c.local st.world.rng input cap work in
    let cont = T.drive_result k st sid c n cap work act in
    T.driven_step b k st sid offered cap c;
    let one (q:N.quantum E.local c.side n cap) : Lemma (D.supported (cont q) ok) =
      cons client i j st (C.Ran sid c input cap work q) (T.driven k st sid c n cap work act q) in
    FStar.Classical.forall_intro one;
    D.supported_all d (fun q -> D.supported (cont q) ok); D.supported_bind d cont ok)
  else (
    let t = C.Quiet (T.disclosure k act) in
    let one (u:T.state E.local) : Lemma (u.past == t::st.past ==> ok u) =
      if u.past == t::st.past then cons client i j st t u in
    FStar.Classical.forall_intro one;
    D.supported_mono (T.quiet b k st act) (fun u -> u.past == t::st.past) ok;
    match act with | N.Drive sid _ _ -> (match st.world.at sid with | Some _ | None -> ()) | _ -> ())

let boundary (client:N.sid) (i j:nat) (hash:H.hash) (z:J.boundary E.local) : prop =
  match z with | J.Ended st -> not (Hit.hit hash (i,j) st)
  | J.DriveAt st _ _ _ _ -> waiting client i j st

let rec interleave (client:N.sid) (mask:(N.sid -> bool){mask client}) (i j:nat{i < j}) (hash:H.hash)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (fuel:nat) (st:T.state E.local{waiting client i j st}) :
  Lemma (D.supported (J.until mask b k a fuel st) (boundary client i j hash)) (decreases fuel) =
  excludes client i j hash st;
  if fuel > 0 then (
    let r = fuel-1 in let next = J.until mask b k a r in let ok = boundary client i j hash in
    let at = J.advance mask b k st r next in
    let one (ch:option N.action) : Lemma (D.supported (at ch) ok) =
      match ch with | None -> () | Some act ->
      if I.target mask st.world act then (match act with | N.Drive _ _ _ -> () | _ -> false_elim ()) else (
        ordinary client mask i j b k st act;
        let d = T.step b k st act in
        let sub (u:T.state E.local) : Lemma (waiting client i j u ==> D.supported (next u) ok) =
          if waiting client i j u then interleave client mask i j hash b k a r u in
        FStar.Classical.forall_intro sub;
        D.supported_mono d (waiting client i j) (fun u -> D.supported (next u) ok); D.supported_bind d next ok;
        match act with | N.Drive _ _ _ | _ -> ()) in
    J.unfold_until mask b k a fuel st; FStar.Classical.forall_intro one;
    D.supported_all (a st.world.public_log) (fun c -> D.supported (at c) ok);
    D.supported_bind (a st.world.public_log) at ok)

module U = Atlas.KeySchedule.ActivePairRefresh
module Score = Atlas.KeySchedule.ActivePairJournalScore
module Entry = Atlas.KeySchedule.ActivePairRefreshEntry
module Start = Atlas.KeySchedule.ActivePairStartScore
module Joined = Atlas.KeySchedule.ActivePairFlightBoundary
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module Reader = Atlas.KeySchedule.ActivePairReaderState
module Src = Atlas.KeySchedule.ActiveAuthBranches
module M = Atlas.KeySchedule.ActiveMixedRefresh
module Game = Atlas.KeySchedule.ActivePairHelloGame
module LP = FStar.List.Tot.Properties
open FStar.Real

let drive (client:N.sid) (i j:nat) (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (hash:H.hash)
  (value:I.boundary E.local -> GTot real) (z:J.boundary E.local) : prop =
  match z with | J.Ended _ -> True | J.DriveAt u _ _ _ _ ->
    waiting client i j u ==> Score.continued b k a (Hit.hit hash (i,j)) z <=. value (J.erase z)

private let dominated (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (r:nat) (st:T.state s) (win:T.state s -> GTot bool) (value:I.boundary s -> GTot real) (eps:real) :
  Lemma (requires D.supported (J.until mask b k a r st) (fun z -> Score.continued b k a win z <=. value (J.erase z) +. eps))
    (ensures Score.dominates mask b k a r st win value eps) = ()

let drives (client:N.sid) (mask:(N.sid -> bool){mask client}) (i j:nat{i < j}) (hash:H.hash)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (post:T.state E.local{waiting client i j post})
  (value:I.boundary E.local -> GTot real) :
  Lemma (requires (forall w. 0.0R <=. value (I.Ended w)) /\
    D.supported (J.until mask b k a remaining post) (drive client i j b k a hash value))
    (ensures Atlas.KeySchedule.ActiveGhostScore.probability (T.run b k a remaining post) (Hit.hit hash (i,j)) <=.
      Atlas.KeySchedule.ActiveGhostScore.expect (I.until mask b k a remaining post.world) value) =
  let law = J.until mask b k a remaining post in let hit = Hit.hit hash (i,j) in
  let need = drive client i j b k a hash value in
  interleave client mask i j hash b k a remaining post;
  D.supported_conj law (boundary client i j hash) need;
  let one (z:J.boundary E.local) : Lemma (boundary client i j hash z /\ need z ==>
    Score.continued b k a hit z <=. value (J.erase z) +. 0.0R) =
    match z with | J.Ended u -> assert (0.0R <=. value (I.Ended u.world)) | J.DriveAt _ _ _ _ _ -> () in
  FStar.Classical.forall_intro one;
  D.supported_mono law (fun z -> boundary client i j hash z /\ need z)
    (fun z -> Score.continued b k a (Hit.hit hash (i,j)) z <=. value (J.erase z) +. 0.0R);
  dominated mask b k a remaining post (Hit.hit hash (i,j)) value 0.0R;
  Score.compare mask b k a remaining post (Hit.hit hash (i,j)) value 0.0R

let server_drives (client server:N.sid{client <> server}) (i j:nat{i < j}) (hash:H.hash)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (st:T.state E.local{waiting client i j st})
  (cell:N.cell E.local{st.world.at server == Some cell /\ cell.live /\ cell.side == N.Server})
  (offered:nat) (cap:nat{cap <= st.world.output_left})
  (q:N.quantum E.local N.Server (min offered (B.length cell.pending)) cap)
  (value:I.boundary E.local -> GTot real) :
  Lemma (requires (let n = min offered (B.length cell.pending) in
    let post = T.driven k st server cell n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
    (forall w. 0.0R <=. value (I.Ended w)) /\
    D.supported (J.until (Pair.pair client server) b k a remaining post) (drive client i j b k a hash value)))
    (ensures (let n = min offered (B.length cell.pending) in
    let post = T.driven k st server cell n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
    waiting client i j post /\ Atlas.KeySchedule.ActiveGhostScore.probability (T.run b k a remaining post) (Hit.hit hash (i,j)) <=.
      Atlas.KeySchedule.ActiveGhostScore.expect (I.until (Pair.pair client server) b k a remaining post.world) value)) =
  let n = min offered (B.length cell.pending) in let work = min b.per_drive st.world.work_left in
  let post = T.driven k st server cell n cap work (N.Drive server offered cap) q in
  cons client i j st (C.Ran server cell (B.take n cell.pending) cap work q) post;
  drives client (Pair.pair client server) i j hash b k a remaining post value

private let at_guess (client:N.sid) (i j:nat{i < j})
  (st:T.state E.local{L.length st.past == j /\ Peer.owner client i (P.trace E.project st.past)}) :
  Lemma (waiting client i j st) =
  P.logs E.project st.past; let ts = P.trace E.project st.past in
  match C.first client ts with | None -> () | Some r ->
    C.original client ts r;
    eliminate exists newer acc. ts == L.append newer (acc::r.prior) /\ C.first client r.prior == None /\
      C.here client acc r.prior == Some r with (LP.append_length newer (acc::r.prior))

let server_at_guess (client server:N.sid{client <> server}) (i j:nat{i < j})
  (b:N.limits) (k:N.kernel E.local) (st:T.state E.local{L.length st.past == j /\ Peer.owner client i (P.trace E.project st.past)})
  (c:U.cell st server) (o:nat) (cap:nat{cap <= st.world.output_left})
  (q:N.quantum E.local N.Server (min o (B.length c.pending)) cap) :
  Lemma (let n = min o (B.length c.pending) in waiting client i j (T.driven k st server c n cap
    (min b.per_drive st.world.work_left) (N.Drive server o cap) q)) =
  let n = min o (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  at_guess client i j st;
  cons client i j st (C.Ran server c (B.take n c.pending) cap work q)
    (T.driven k st server c n cap work (N.Drive server o cap) q)

let compare (client server:N.sid{client <> server}) (blank:E.local) (i j:nat{i < j}) (hash:H.hash)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining offered cap:nat)
  (st:T.state E.local{L.length st.past == j /\ Peer.owner client i (P.trace E.project st.past) /\ cap <= st.world.output_left})
  (c:U.cell st server) (src:Src.source) (ticks:pos) (ep:M.endpoint src ticks{ep == c.local})
  (d:Atlas.KeySchedule.ActiveRefreshProgram.draw) (prior:Reader.result) (test:Joined.boundary E.local -> Tot real) :
  Lemma (requires (let n = min offered (B.length c.pending) in let out = Game.native src ticks ep n cap d in
    let q = M.issue src ticks ep n cap d in
    let post = T.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
    not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn) /\ Some? out.issued /\
    (forall z. 0.0R <=. test z) /\
    D.supported (J.until (Pair.pair client server) b k a remaining post)
      (drive client i j b k a hash (Start.score client server blank prior ticks out test))))
    (ensures (let u = Entry.shadow client server blank st.world in Some? (u.at server) /\
      (let n = min offered (B.length c.pending) in let out = Game.native src ticks ep n cap d in
       U.after b k a remaining hash i j server offered cap st c (M.issue src ticks ep n cap d) <=.
       D.expect (Joined.start client server blank b k a prior ticks remaining u (Some?.v (u.at server)) offered cap out) test))) =
  let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  let q = M.issue src ticks ep n cap d in let out = Game.native src ticks ep n cap d in
  let post = T.driven k st server c n cap work (N.Drive server offered cap) q in
  let mask = Pair.pair client server in let value = Start.score client server blank prior ticks out test in
  at_guess client i j st; cons client i j st (C.Ran server c (B.take n c.pending) cap work q) post;
  let positive (w:N.world E.local) : Lemma (0.0R <=. value (I.Ended w)) =
    assert (0.0R <=. test (Joined.initial_boundary client server blank prior ticks out (I.Ended w))) in
  FStar.Classical.forall_intro positive;
  drives client mask i j hash b k a remaining post value;
  Entry.start client server blank b k a st src ticks ep offered cap remaining c prior d test
