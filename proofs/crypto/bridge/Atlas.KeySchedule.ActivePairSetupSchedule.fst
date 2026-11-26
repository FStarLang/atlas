module Atlas.KeySchedule.ActivePairSetupSchedule

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module S = Atlas.KeySchedule.ActivePairClientSetup
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module V = Atlas.KeySchedule.ActivePairServerTailSchedule
module I = Atlas.KeySchedule.ActivePairInterleaving
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module In = Atlas.KeySchedule.ActivePairClientCommit
module Out = Atlas.KeySchedule.ActivePairInstallCommit
module B = TLS13.Bytes
module D = SSProve.Distribution
module G = Atlas.KeySchedule.ActiveGhostScore
module SZ = FStar.SizeT

private let commit (client:N.sid) (blank:E.local) (b:N.limits) (w:N.world E.local) (cell:N.cell E.local)
  (offered:nat) (cap:nat{cap <= w.output_left})
  (d:S.receipt{d.used <= min offered (B.length cell.pending)}) =
  let N.Output _ status = d.reply in
  if d.used = 0 then Out.output w client cell offered cap (min b.per_drive w.work_left) d.reply blank
  else In.commit b client blank w cell offered cap d.used status

private let frame (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (st:T.state E.local)
  (u:N.world E.local{I.agrees (Pair.pair client server) (Mon.erase st.world) u})
  (c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client})
  (offered:nat) (cap:nat{cap <= st.world.output_left})
  (q:N.quantum E.local N.Client (min offered (B.length c.pending)) cap)
  (d:S.receipt{d.reply == N.Output q.emitted q.outcome /\ d.used == q.consumed /\ q.draws == [] /\
    (q.emitted <> B.empty ==> q.consumed == 0 /\ q.milestones == [])}) :
  Lemma (Some? (u.at client) /\ (Some?.v (u.at client)).pending == c.pending /\
    (let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
     let post = T.driven k st client c n cap work (N.Drive client offered cap) q in
     I.agrees (Pair.pair client server) (Mon.erase post.world) (commit client blank b u (Some?.v (u.at client)) offered cap d))) =
  assert (I.slot true (Some c) (u.at client));
  if q.emitted = B.empty then In.frame client server b k st u blank c offered cap q else (
    let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
    let post = T.driven k st client c n cap work (N.Drive client offered cap) q in
    let shadow = commit client blank b u (Some?.v (u.at client)) offered cap d in
    let mask = Pair.pair client server in
    let each (i:N.sid) : Lemma (I.slot (mask i) ((Mon.erase post.world).at i) (shadow.at i)) =
      if i <> client then assert (I.slot (mask i) (st.world.at i) (u.at i)) in
    FStar.List.Tot.Properties.append_l_nil st.world.rng;
    FStar.Classical.forall_intro each)

private let select (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (p:U.profile) (raw:B.bytes) (pc:S.cursor) (u:N.world E.local{u.work_left > 0})
  (cell:N.cell E.local{u.at client == Some cell /\ cell.live /\ cell.side == N.Client})
  (offered:nat) (cap:nat{cap <= u.output_left}) (remaining:nat) :
  Lemma (let d = S.drive p.cfg p.ser p.clear (SZ.v p.network) cap p.width raw
      (B.take (min offered (B.length cell.pending)) cell.pending) pc in
    let law = S.schedule client server blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width raw pc
      (I.DriveAt u client offered cap remaining) in match d with | None -> None? law | Some d ->
    law == Some (d.post,D.map (V.visible client server blank)
      (I.until (Pair.pair client server) b k a remaining (commit client blank b u cell offered cap d)))) =
  match S.drive p.cfg p.ser p.clear (SZ.v p.network) cap p.width raw
    (B.take (min offered (B.length cell.pending)) cell.pending) pc with | None -> () | Some d ->
    let N.Output _ _ = d.reply in
    assert (S.schedule client server blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width raw pc
      (I.DriveAt u client offered cap remaining) ==
      Some (d.post,D.map (V.visible client server blank)
        (I.until (Pair.pair client server) b k a remaining (commit client blank b u cell offered cap d)))) by
      (FStar.Tactics.norm [delta_only [`%S.schedule;`%V.visible;`%commit];iota;zeta]; FStar.Tactics.smt ())

let scheduled (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (p:U.profile) (raw:B.bytes) (pc:S.cursor) (st:T.state E.local)
  (u:N.world E.local{I.agrees (Pair.pair client server) (Mon.erase st.world) u /\ u.work_left > 0})
  (c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (remaining:nat)
  (q:N.quantum E.local N.Client (min offered (B.length c.pending)) cap) (test:S.cursor -> I.boundary E.local -> Tot real) :
  Lemma (requires (let input = B.take (min offered (B.length c.pending)) c.pending in
    match S.drive p.cfg p.ser p.clear (SZ.v p.network) cap p.width raw input pc with | None -> True | Some d ->
      d.reply == N.Output q.emitted q.outcome /\ d.used == q.consumed /\ q.draws == [] /\
      (q.emitted <> B.empty ==> q.consumed == 0 /\ q.milestones == [])))
    (ensures (let cut = I.DriveAt u client offered cap remaining in
      let law = S.schedule client server blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width raw pc cut in
      let n = min offered (B.length c.pending) in let input = B.take n c.pending in
      let post = T.driven k st client c n cap (min b.per_drive st.world.work_left) (N.Drive client offered cap) q in
      match S.drive p.cfg p.ser p.clear (SZ.v p.network) cap p.width raw input pc,law with
      | None,None -> True | Some d,Some (next,cuts) -> next == d.S.post /\
        D.expect cuts (test next) == G.expect (I.until (Pair.pair client server) b k a remaining post.world)
          (V.score client server blank (test next))
      | _,_ -> False)) =
  assert (I.slot true (Some c) (u.at client));
  let cell = Some?.v (u.at client) in let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  let post = T.driven k st client c n cap work (N.Drive client offered cap) q in
  let run input = S.drive p.cfg p.ser p.clear (SZ.v p.network) cap p.width raw input pc in
  assert (cell.pending == c.pending);
  assert (run (B.take (min offered (B.length cell.pending)) cell.pending) == run (B.take n c.pending));
  select client server blank b k a p raw pc u cell offered cap remaining;
  match run (B.take n c.pending) with
  | None -> ()
  | Some d ->
    frame client server blank b k st u c offered cap q d;
    let shadow = commit client blank b u cell offered cap d in
    V.wait client server blank b k a remaining post.world shadow (test d.post)
