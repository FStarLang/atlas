module Atlas.KeySchedule.ActivePairRefreshClient

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Chain = Atlas.KeySchedule.ActiveSessionChain
module C = Atlas.KeySchedule.ActiveCut
module Pair = Atlas.KeySchedule.ActivePairCut
module Gate = Atlas.KeySchedule.ActivePairGate
module H = Atlas.KeySchedule.ActiveCollisionReport
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Pos = Atlas.KeySchedule.ActivePairPositions
module Guess = Atlas.KeySchedule.ActiveCutGuess
module P = Atlas.KeySchedule.ActiveTraceProjection
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module B = TLS13.Bytes

private let bound (#s:Type0) (client:N.sid) (pt:option N.point) (ts:list (C.tick s)) : prop =
  match Chain.last client ts with | Some (N.Client,p,_,_) -> pt == p | _ -> False

private let rec stable (#s:Type0) (client:N.sid) (pt:option N.point) (later past:list (C.tick s)) :
  Lemma (requires bound client pt past /\ Chain.chain (L.append later past))
    (ensures bound client pt (L.append later past)) (decreases later) =
  match later with | [] -> () | t::tail ->
    (match t with | C.Ran _ _ _ _ _ _ | C.Quiet _ -> ()); stable client pt tail past;
    match t with | C.Quiet _ -> () | C.Ran j c _ _ _ _ ->
      if j = client then (let Some (N.Client,_,_,_) = Chain.last client (L.append tail past) in ())

private let rec first (#s:Type0) (client:N.sid) (ts:list (C.tick s)) (r:C.cut s) :
  Lemma (requires C.first client ts == Some r /\ Chain.chain ts)
    (ensures bound client r.intended ts) (decreases ts) =
  match ts with | [] -> false_elim () | t::prior ->
    (match t with | C.Ran _ _ _ _ _ _ | C.Quiet _ -> ());
    match C.first client prior with | Some _ -> first client prior r; stable client r.intended [t] prior
    | None -> match t with | C.Quiet _ -> false_elim () | C.Ran j c _ _ _ q ->
      match c.side with | N.Server -> false_elim () | N.Client ->
        match C.accepts q.milestones with | None -> false_elim () | Some _ -> ()

private let required (client:N.sid) (i j:nat{i < j}) (h:H.hash)
  (st:T.state E.local{i < L.length st.past /\ Peer.owner client i (P.trace E.project st.past)})
  (ep:E.local) (pt:option N.point) (live:bool) (out:T.state E.local) :
  Lemma (requires Chain.last client st.past == Some (N.Client,pt,ep,live) /\ Gate.extends st.past out /\ Hit.hit h (i,j) out)
    (ensures Some? pt) =
  let Some (_,sid) = Guess.first_bad out.past in let Some r = C.first sid out.past in
  P.first E.project sid out.past; P.logs E.project st.past; Guess.exact out.past;
  assert (Pos.guard (P.cut E.project r) sid i j);
  eliminate exists later. out.past == L.append later st.past with (
    LP.map_append (P.tick E.project) later st.past;
    Peer.report_client client i j (P.trace E.project st.past) (P.trace E.project later) (P.cut E.project r) sid;
    stable client pt later st.past; first client out.past r;
    match Chain.last client out.past with | Some (N.Client,_,_,_) -> () | _ -> false_elim ())

private let charged (i j:nat) (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (h:H.hash)
  (st:T.state E.local) (choice:option N.action) (r:nat) :
  Lemma (requires Gate.eligible (i,j) st choice)
    (ensures Pair.charged b k a h i j (Pair.Pending st choice r) ==
      G.probability (T.follow b k st (T.run b k a r) choice) (Hit.hit h (i,j))) = ()

let unprotected_start (client:N.sid) (i j:nat{i < j}) (b:N.limits) (k:N.kernel E.local)
  (a:N.strategy) (h:H.hash) (st:T.state E.local{L.length st.past == i /\ st.world.work_left > 0})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (fuel:nat)
  (cell:N.cell E.local{st.world.at client == Some cell /\ cell.live /\ cell.side == N.Client /\ None? cell.intended}) :
  Lemma (Atlas.KeySchedule.ActivePairStartupCut.charged b k a h i j (Pair.Pending st (Some (N.Drive client offered cap)) fuel) <=. 0.0R) =
  [@@FStar.Attributes.inline_let_vc] let n = min offered (B.length cell.pending) in
  [@@FStar.Attributes.inline_let_vc] let work = min b.per_drive st.world.work_left in
  [@@FStar.Attributes.inline_let_vc] let act = N.Drive client offered cap in
  [@@FStar.Attributes.inline_let_vc] let next = T.run b k a fuel in
  [@@FStar.Attributes.inline_let_vc] let hit = Hit.hit h (i,j) in
  [@@FStar.Attributes.inline_let_vc] let score = Atlas.KeySchedule.ActivePairStartupCut.after b k a fuel h i j st client offered cap cell in
  let law = k.drive N.Client cell.local st.world.rng (B.take n cell.pending) cap work in
  let one (q:N.quantum E.local N.Client n cap) : Lemma (score q <=. 0.0R) =
    [@@FStar.Attributes.inline_let_vc] let post = T.driven k st client cell n cap work act q in let clean out = G.indicator hit out <=. 0.0R in
    P.logs E.project st.past; assert (Peer.owner client i (P.trace E.project post.past));
    assert (Chain.last client post.past == Some (N.Client,None,q.local',q.outcome = N.Running));
    let sub (out:T.state E.local{Gate.extends post.past out}) : Lemma (clean out) =
      if hit out then required client i j h post q.local' None (q.outcome = N.Running) out in
    FStar.Classical.forall_intro sub; Gate.suffix b k a fuel post;
    D.supported_mono (next post) (Gate.extends post.past) clean; G.upper (next post) (G.indicator hit) 0.0R;
    assert (score q == (if Some? (Atlas.KeySchedule.ActiveStartupOrigin.stored cell.local.conn) ||
      None? (Atlas.KeySchedule.ActiveStartupOrigin.stored q.local'.conn) then 0.0R else G.probability (next post) hit))
      by (FStar.Tactics.trefl ()) in
  FStar.Classical.forall_intro one; D.supported_all law (fun q -> score q <=. 0.0R); G.upper law score 0.0R

let protected_client (client:N.sid) (i j:nat{i < j}) (b:N.limits) (k:N.kernel E.local)
  (a:N.strategy) (h:H.hash) (st:T.state E.local{L.length st.past == j /\ Peer.owner client i (P.trace E.project st.past)})
  (ep:E.local) (pt:option N.point) (live:bool) (server offered cap remaining:nat)
  (c:N.cell E.local{st.world.at server == Some c /\ c.side == N.Server /\ c.live}) :
  Lemma (requires Chain.last client st.past == Some (N.Client,pt,ep,live) /\
    0.0R <. Pair.charged b k a h i j (Pair.Pending st (Some (N.Drive server offered cap)) remaining))
    (ensures client <> server /\ Some? pt /\ (match st.world.at client with | None -> False | Some cc ->
      cc.side == N.Client /\ cc.intended == pt /\ cc.local == ep)) =
  assert (Chain.slot st.world st.past client);
  let Some cc = st.world.at client in
  assert (cc.side == N.Client /\ cc.intended == pt /\ cc.local == ep /\ client <> server);
  if None? pt then (
    let act = N.Drive server offered cap in let choice = Some act in
    let d = T.step b k st act in let next = T.run b k a remaining in let hit = Hit.hit h (i,j) in
    let clean (out:T.state E.local) = G.indicator hit out <=. 0.0R in
    let one (mid:T.state E.local) : Lemma (Gate.extends st.past mid ==> D.supported (next mid) clean) =
      if Gate.extends st.past mid then (
        Gate.suffix b k a remaining mid;
        let sub (out:T.state E.local) : Lemma (Gate.extends mid.past out ==> clean out) =
          if Gate.extends mid.past out && hit out then (Gate.link st.past mid out; required client i j h st ep pt live out) in
        FStar.Classical.forall_intro sub; D.supported_mono (next mid) (Gate.extends mid.past) clean) in
    FStar.Classical.forall_intro one; Gate.suffix_step b k st act;
    D.supported_mono d (Gate.extends st.past) (fun mid -> D.supported (next mid) clean);
    D.supported_bind d next clean;
    D.supported_mono (T.follow b k st next choice) clean (fun out -> G.indicator (Hit.hit h (i,j)) out <=. 0.0R);
    G.upper (T.follow b k st (T.run b k a remaining) choice) (G.indicator (Hit.hit h (i,j))) 0.0R;
    assert (Gate.eligible (i,j) st choice);
    charged i j b k a h st choice remaining)
