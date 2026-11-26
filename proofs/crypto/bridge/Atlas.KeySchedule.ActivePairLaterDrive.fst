module Atlas.KeySchedule.ActivePairLaterDrive

module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module J = Atlas.KeySchedule.ActivePairJournalCut
module Fuel = Atlas.KeySchedule.ActivePairJournalFuel
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module I = Atlas.KeySchedule.ActivePairInterleaving
module Gate = Atlas.KeySchedule.ActivePairGate
module Cut = Atlas.KeySchedule.ActiveCut
module Hist = Atlas.KeySchedule.ActivePairControllerHistory
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module H = Atlas.KeySchedule.ActiveFinishedInstall
module P = Atlas.KeySchedule.ActiveTraceProjection
module Mac = Atlas.KeySchedule.ActiveFinished
module Pos = Atlas.KeySchedule.ActivePairPositions
module Wait = Atlas.KeySchedule.ActivePairAwaitReport
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Score = Atlas.KeySchedule.ActivePairJournalScore
module D = SSProve.Distribution
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
open FStar.Real

let at_cut (#s:Type0) (z:J.boundary s) = match z with | J.Ended u | J.DriveAt u _ _ _ _ -> u

let selected (#s:Type0) (mask:N.sid -> bool) (z:J.boundary s) : prop =
  match z with | J.Ended _ -> True | J.DriveAt u id o c _ -> I.target mask u.world (N.Drive id o c)

private let rec suffix (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (fuel:nat) (past:list (Cut.tick s)) (st:T.state s{Gate.extends past st}) :
  Lemma (D.supported (J.until mask b k a fuel st) (fun z -> Gate.extends past (at_cut z) /\ selected mask z)) (decreases fuel) =
  if fuel > 0 then (
    let r = fuel-1 in let next = J.until mask b k a r in let choices = a st.world.public_log in
    let cut = J.advance mask b k st r next in let ok z = Gate.extends past (at_cut z) /\ selected mask z in
    let one (ch:option N.action) : Lemma (D.supported (cut ch) ok) =
      match ch with | None -> () | Some act ->
        if I.target mask st.world act then (match act with | N.Drive _ _ _ -> () | _ -> false_elim ())
        else (
          let d = T.step b k st act in Gate.suffix_step b k st act;
          let sub (u:T.state s) : Lemma (Gate.extends st.past u ==> D.supported (next u) ok) =
            if Gate.extends st.past u then (Gate.link past st u; suffix mask b k a r past u) in
          FStar.Classical.forall_intro sub;
          D.supported_mono d (Gate.extends st.past) (fun u -> D.supported (next u) ok);
          D.supported_bind d next ok; match act with | N.Drive _ _ _ | _ -> ()) in
    J.unfold_until mask b k a fuel st; FStar.Classical.forall_intro one;
    D.supported_all choices (fun ch -> D.supported (cut ch) ok); D.supported_bind choices cut ok)

let position_at (mask:N.sid -> bool) (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (fuel:nat)
  (post:T.state E.local) (z:J.boundary E.local{Cut.branch (J.until mask b k a fuel post) z})
  (i:nat{i < L.length post.past}) :
  Lemma (Pos.at i (P.trace E.project (at_cut z).past) == Pos.at i (P.trace E.project post.past)) =
  introduce exists xs. post.past == L.append xs post.past with [] and ();
  suffix mask b k a fuel post.past post;
  Cut.on_branch (J.until mask b k a fuel post) z (fun v -> Gate.extends post.past (at_cut v) /\ selected mask v);
  eliminate exists later. (at_cut z).past == L.append later post.past with (
    LP.map_append (P.tick E.project) later post.past;
    Gate.fixed (P.trace E.project later) (P.trace E.project post.past) i)

let facts (client server:N.sid) (j:nat) (h:H.handle) (seen:list Mac.word) (fuel:nat)
  (post:T.state E.local) (z:J.boundary E.local) : prop =
  let u = at_cut z in
  selected (Mask.pair client server) z /\ J.last client u == J.last client post /\ J.last server u == J.last server post /\
  Hist.covered h u.past seen /\ Peer.issued server j h (P.trace E.project u.past) /\
  (match z with | J.Ended _ -> True | J.DriveAt _ _ _ _ r ->
    r < fuel /\ L.length u.past + 1 + r == L.length post.past + fuel)

let retained (client server:N.sid) (j:nat) (h:H.handle) (seen:list Mac.word) (b:N.limits)
  (k:N.kernel E.local) (a:N.strategy) (fuel:nat) (post:T.state E.local) :
  Lemma (requires Hist.covered h post.past seen /\ Peer.issued server j h (P.trace E.project post.past))
    (ensures D.supported (J.until (Mask.pair client server) b k a fuel post) (facts client server j h seen fuel post)) =
  let mask = Mask.pair client server in let d = J.until mask b k a fuel post in
  introduce exists xs. post.past == L.append xs post.past with [] and ();
  suffix mask b k a fuel post.past post;
  let ext z = Gate.extends post.past (at_cut z) /\ selected mask z in
  let issued z = Peer.issued server j h (P.trace E.project (at_cut z).past) /\ selected mask z in
  let fixed (z:J.boundary E.local) : Lemma (ext z ==> issued z) =
    if ext z then eliminate exists later. (at_cut z).past == L.append later post.past with (
      let ts = P.trace E.project post.past in Pos.within j ts; Gate.fixed (P.trace E.project later) ts j;
      LP.map_append (P.tick E.project) later post.past) in
  FStar.Classical.forall_intro fixed;
  D.supported_mono d ext issued;
  J.frame mask client b k a fuel post; J.frame mask server b k a fuel post;
  Hist.interleave h mask b k a fuel post seen;
  Fuel.decreases_at_drive mask b k a fuel post; Fuel.accounting mask b k a fuel post;
  let frames z = J.holds client post z /\ J.holds server post z in
  let history z = issued z /\ Hist.boundary h seen z in
  let budget z = Fuel.smaller fuel z /\ Fuel.fits (L.length post.past + fuel) z in
  D.supported_conj d (J.holds client post) (J.holds server post);
  D.supported_conj d issued (Hist.boundary h seen);
  D.supported_conj d (Fuel.smaller fuel) (Fuel.fits (L.length post.past + fuel));
  D.supported_conj d frames history;
  D.supported_conj d (fun z -> frames z /\ history z) budget;
  let one (z:J.boundary E.local) : Lemma ((frames z /\ history z) /\ budget z ==> facts client server j h seen fuel post z) =
    match z with | J.Ended _ | J.DriveAt _ _ _ _ _ -> () in
  FStar.Classical.forall_intro one;
  D.supported_mono d (fun z -> (frames z /\ history z) /\ budget z) (facts client server j h seen fuel post)

let smaller_drives (client server:N.sid) (i j:nat) (h:H.handle) (seen:list Mac.word) (b:N.limits)
  (k:N.kernel E.local) (a:N.strategy) (hash:Hash.hash) (fuel:nat) (post:T.state E.local)
  (value:I.boundary E.local -> GTot real) =
  forall (u:T.state E.local) sid o c (r:nat{r < fuel}).
    Cut.branch (J.until (Mask.pair client server) b k a fuel post) (J.DriveAt u sid o c r) /\
    facts client server j h seen fuel post (J.DriveAt u sid o c r) /\ Wait.waiting client i j u ==>
    Score.continued b k a (Hit.hit hash (i,j)) (J.DriveAt u sid o c r) <=. value (I.DriveAt u.world sid o c r)

let recursive (client server:N.sid) (i j:nat{i < j}) (h:H.handle) (seen:list Mac.word) (b:N.limits)
  (k:N.kernel E.local) (a:N.strategy) (hash:Hash.hash) (fuel:nat) (post:T.state E.local)
  (value:I.boundary E.local -> GTot real) :
  Lemma (requires Hist.covered h post.past seen /\ Peer.issued server j h (P.trace E.project post.past) /\
    smaller_drives client server i j h seen b k a hash fuel post value)
    (ensures D.supported (J.until (Mask.pair client server) b k a fuel post) (Wait.drive client i j b k a hash value)) =
  retained client server j h seen b k a fuel post;
  let d = J.until (Mask.pair client server) b k a fuel post in
  Cut.branches d;
  D.supported_conj d (Cut.branch d) (facts client server j h seen fuel post);
  let ok z = Cut.branch d z /\ facts client server j h seen fuel post z in
  let need = Wait.drive client i j b k a hash value in
  let one (z:J.boundary E.local) : Lemma (ok z ==> need z) =
    match z with | J.Ended _ | J.DriveAt _ _ _ _ _ -> () in
  FStar.Classical.forall_intro one;
  D.supported_mono (J.until (Mask.pair client server) b k a fuel post) ok need

module Cont = Atlas.KeySchedule.ActiveProjectedContinuation
module Client = Atlas.KeySchedule.ActiveClientSession
module Lock = Atlas.KeySchedule.ActivePairClientLock

let rec preserve (#s:Type0) (inv:T.state s -> prop) (mask:N.sid -> bool)
  (b:N.limits) (k:N.kernel s) (a:N.strategy) (fuel:nat) (post:T.state s{inv post}) :
  Lemma (requires forall u act. inv u ==> D.supported (T.step b k u act) inv)
    (ensures D.supported (J.until mask b k a fuel post) (fun z -> inv (at_cut z))) (decreases fuel) =
  if fuel > 0 then (
    let next = J.until mask b k a (fuel-1) in let cut = J.advance mask b k post (fuel-1) next in
    let ok z = inv (at_cut z) in
    let sub (st:T.state s) : Lemma (inv st ==> D.supported (next st) ok) =
      if inv st then preserve inv mask b k a (fuel-1) st in
    FStar.Classical.forall_intro sub;
    let one (ch:option N.action) : Lemma (D.supported (cut ch) ok) =
      match ch with | None -> () | Some act ->
        if I.target mask post.world act then (match act with | N.Drive _ _ _ -> () | _ -> false_elim ())
        else (
          let d = T.step b k post act in
          eliminate forall u e. inv u ==> D.supported (T.step b k u e) inv with post act;
          D.supported_mono d inv (fun st -> D.supported (next st) ok);
          D.supported_bind d next ok; match act with | N.Drive _ _ _ | _ -> ()) in
    J.unfold_until mask b k a fuel post; FStar.Classical.forall_intro one;
    D.supported_all (a post.world.public_log) (fun ch -> D.supported (cut ch) ok);
    D.supported_bind (a post.world.public_log) cut ok)

private let projected (#s #t:Type0) (p:s -> t) (spec:P.contract t) (mask:N.sid -> bool)
  (b:N.limits) (k:N.kernel s{P.implements k p spec}) (a:N.strategy) (fuel:nat)
  (post:T.state s{Cont.holds p spec post}) :
  Lemma (D.supported (J.until mask b k a fuel post) (fun z -> Cont.holds p spec (at_cut z))) =
  introduce forall u act. Cont.holds p spec u ==> D.supported (T.step b k u act) (Cont.holds p spec)
    with introduce _ ==> _ with (Cont.step p spec b k u act);
  preserve (Cont.holds p spec) mask b k a fuel post

let checked_at (mask:N.sid -> bool) (b:N.limits)
  (k:N.kernel E.local{P.implements k E.project Client.contract /\ P.implements k E.project Lock.consistent})
  (a:N.strategy) (fuel:nat) (post:T.state E.local{Peer.checked post}) (z:J.boundary E.local) :
  Lemma (requires Cut.branch (J.until mask b k a fuel post) z) (ensures Peer.checked (at_cut z)) =
  let d = J.until mask b k a fuel post in
  projected E.project Client.contract mask b k a fuel post;
  projected E.project Lock.consistent mask b k a fuel post;
  Cut.on_branch d z (fun z -> Cont.holds E.project Client.contract (at_cut z));
  Cut.on_branch d z (fun z -> Cont.holds E.project Lock.consistent (at_cut z))

module Guard = Atlas.KeySchedule.ActiveInitializedProjection

let guarded_at (#s #t:Type0) (domain:Guard.domain s) (p:s -> t) (spec:P.contract t) (mask:N.sid -> bool)
  (b:N.limits) (k:N.kernel s{Guard.initializes domain k /\ Guard.implements domain k p spec})
  (a:N.strategy) (fuel:nat) (post:T.state s{Guard.holds domain p spec post}) (z:J.boundary s) :
  Lemma (requires Cut.branch (J.until mask b k a fuel post) z) (ensures Guard.holds domain p spec (at_cut z)) =
  introduce forall u act. Guard.holds domain p spec u ==> D.supported (T.step b k u act) (Guard.holds domain p spec)
    with introduce _ ==> _ with (Guard.step domain p spec b k u act);
  preserve (Guard.holds domain p spec) mask b k a fuel post;
  Cut.on_branch (J.until mask b k a fuel post) z (fun cut -> Guard.holds domain p spec (at_cut cut))

let carry (server:N.sid) (j:nat) (h:H.handle) (seen:list Mac.word) (prior:list (Cut.tick E.local))
  (tick:Cut.tick E.local) :
  Lemma (requires Hist.covered h prior seen /\ Peer.issued server j h (P.trace E.project prior))
    (ensures Hist.covered h (tick::prior) seen /\ Peer.issued server j h (P.trace E.project (tick::prior))) =
  let ts = P.trace E.project prior in Pos.within j ts;
  Gate.fixed [P.tick E.project tick] ts j; Hist.unchanged h tick prior seen
