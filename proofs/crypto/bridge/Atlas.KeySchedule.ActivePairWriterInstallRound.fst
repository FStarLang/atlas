module Atlas.KeySchedule.ActivePairWriterInstallRound

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module J = Atlas.KeySchedule.ActivePairJournalCut
module C = Atlas.KeySchedule.ActivePairClientCommit
module IC = Atlas.KeySchedule.ActivePairInstallCommit
module V = Atlas.KeySchedule.ActivePairWriterState
module W = Atlas.KeySchedule.ActivePairWriterSteps
module Src = Atlas.KeySchedule.ActiveAuthBranches
module I = Atlas.KeySchedule.ActivePairInterleaving
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Tail = Atlas.KeySchedule.ActivePairServerTailSchedule
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module B = TLS13.Bytes
module Cr = TLS13.Crypto.Spec

type install = w:V.writer{w.phase == V.InstallWrite \/ w.phase == V.InstallRead}

let successor (w:install) =
  V.advance w (if V.InstallWrite? w.phase then V.InstallRead else V.Extensions) w.transcript
    (if w.ticks = 1 then N.Failure else N.Running)

let after (#s:Type0) (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (w:install) (shadow:N.world E.local) (cell:N.cell E.local) (offered:nat)
  (cap:nat{cap <= shadow.output_left}) (remaining:nat) (resume:V.progress -> I.boundary E.local -> s) : D.dist s =
  V.installation b server blank w shadow cell offered cap
    (fun pc -> V.scheduled client server blank b k a remaining (resume pc))

private let wait (#s:Type0) (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (w:install) (shadow:N.world E.local) (cell:N.cell E.local) (offered:nat)
  (cap:nat{cap <= shadow.output_left}) (remaining:nat) (real_world:N.world E.local)
  (resume:V.progress -> I.boundary E.local -> s) (test:s -> Tot real) :
  Lemma (requires I.agrees (Mask.pair client server) (Mon.erase real_world)
    (IC.commit shadow server cell offered cap (min b.per_drive shadow.work_left) w.ticks blank))
    (ensures D.expect (after client server blank b k a w shadow cell offered cap remaining resume) test ==
      G.expect (I.until (Mask.pair client server) b k a remaining real_world)
        (Tail.score client server blank (fun cut -> test (resume (successor w) cut)))) =
  let u = IC.commit shadow server cell offered cap (min b.per_drive shadow.work_left) w.ticks blank in
  let law = I.until (Mask.pair client server) b k a remaining u in
  let obs cut = test (resume (successor w) cut) in
  calc (==) {
    D.expect (after client server blank b k a w shadow cell offered cap remaining resume) test;
    == { assert (after client server blank b k a w shadow cell offered cap remaining resume ==
           D.map (fun cut -> resume (successor w) (Tail.visible client server blank cut))
             (I.until (Mask.pair client server) b k a remaining
               (IC.commit shadow server cell offered cap (min b.per_drive shadow.work_left) w.ticks blank)))
           by (FStar.Tactics.trefl ()) }
      D.expect (D.map (fun cut -> resume (successor w) (Tail.visible client server blank cut))
        (I.until (Mask.pair client server) b k a remaining u)) test;
    == {D.expect_map_as law (fun cut -> resume (successor w) (Tail.visible client server blank cut)) test
          (Tail.score client server blank obs)} D.expect law (Tail.score client server blank obs);
    == {D.expect_map_as law (Tail.visible client server blank) obs (Tail.score client server blank obs)}
      D.expect (D.map (Tail.visible client server blank) (I.until (Mask.pair client server) b k a remaining u)) obs;
    == {Tail.wait client server blank b k a remaining real_world u obs}
      G.expect (I.until (Mask.pair client server) b k a remaining real_world) (Tail.score client server blank obs);
  }

let coupled (#s:Type0) (client server:N.sid{client <> server}) (blank:E.local) (src:Src.source)
  (alg:Cr.aead_alg) (kc ks:Cr.secret) (w:install) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (st:T.state E.local) (shadow:N.world E.local{I.agrees (Mask.pair client server) (Mon.erase st.world) shadow})
  (cell:N.cell E.local{st.world.at server == Some cell /\ cell.live /\ cell.side == N.Server /\
    W.aligned src alg kc ks w cell.local}) (offered:nat) (cap:nat{cap <= st.world.output_left})
  (remaining:nat) (resume:V.progress -> I.boundary E.local -> s) (test:s -> Tot real) :
  Lemma (Some? (shadow.at server) /\ Atlas.KeySchedule.ActiveServerInstallStep.enabled cell.local.conn /\
    (let n = min offered (B.length cell.pending) in let work = min b.per_drive st.world.work_left in
     let q = E.server_install cell.local n cap in let post = T.driven k st server cell n cap work (N.Drive server offered cap) q in
     W.continues src alg kc ks q (successor w) /\ J.last client post == J.last client st /\
     D.supported (J.until (Mask.pair client server) b k a remaining post) (J.holds client st) /\
     D.expect (after client server blank b k a w shadow (Some?.v (shadow.at server)) offered cap remaining resume) test ==
       G.expect (I.until (Mask.pair client server) b k a remaining post.world)
         (Tail.score client server blank (fun cut -> test (resume (successor w) cut))))) =
  let n = min offered (B.length cell.pending) in let work = min b.per_drive st.world.work_left in
  W.install src alg kc ks w cell.local n cap;
  let q = E.server_install cell.local n cap in let post = T.driven k st server cell n cap work (N.Drive server offered cap) q in
  C.selected_frame client server server b k st shadow blank cell offered cap q;
  assert (q.outcome == (if w.ticks = 1 then N.Failure else N.Running));
  let shadow' = IC.commit shadow server (Some?.v (shadow.at server)) offered cap work w.ticks blank in
  assert (I.agrees (Mask.pair client server) (Mon.erase post.world) shadow');
  let d = J.until (Mask.pair client server) b k a remaining post in
  J.frame (Mask.pair client server) client b k a remaining post;
  let one (cut:J.boundary E.local) : Lemma (J.holds client post cut ==> J.holds client st cut) =
    match cut with | J.Ended _ | J.DriveAt _ _ _ _ _ -> () in
  FStar.Classical.forall_intro one; D.supported_mono d (J.holds client post) (J.holds client st);
  wait client server blank b k a w shadow (Some?.v (shadow.at server)) offered cap remaining post.world resume test

module Await = Atlas.KeySchedule.ActivePairAwaitReport
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Hit = Atlas.KeySchedule.ActivePairAuthentication

private let resumed (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat)
  (st:T.state E.local{st.world.work_left > 0}) (id:N.sid)
  (c:N.cell E.local{st.world.at id == Some c /\ c.live}) (offered:nat) (cap:nat{cap <= st.world.output_left})
  (q:N.quantum E.local c.side (min offered (B.length c.pending)) cap) :
  Lemma (requires k.drive c.side c.local st.world.rng (B.take (min offered (B.length c.pending)) c.pending)
    cap (min b.per_drive st.world.work_left) == D.Return q)
    (ensures (let act = N.Drive id offered cap in
      J.resume b k a (J.DriveAt st id offered cap remaining) == T.run b k a remaining
        (T.driven k st id c (min offered (B.length c.pending)) cap (min b.per_drive st.world.work_left) act q))) =
  let n = min offered (B.length c.pending) in let act = N.Drive id offered cap in
  let next = T.drive_result k st id c n cap (min b.per_drive st.world.work_left) act in
  T.driven_step b k st id offered cap c;
  assert (T.step b k st act == D.bind (D.Return q) next);
  assert (D.bind (D.Return q) next == next q) by (FStar.Tactics.trefl ())

let compare (#s:Type0) (client server:N.sid{client <> server}) (blank:E.local) (src:Src.source)
  (alg:Cr.aead_alg) (kc ks:Cr.secret) (w:install) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (i j:nat{i < j}) (hash:Hash.hash) (st:T.state E.local{Await.waiting client i j st})
  (shadow:N.world E.local{I.agrees (Mask.pair client server) (Mon.erase st.world) shadow})
  (cell:N.cell E.local{st.world.at server == Some cell /\ cell.live /\ cell.side == N.Server /\
    W.aligned src alg kc ks w cell.local}) (offered:nat) (cap:nat{cap <= st.world.output_left})
  (remaining:nat) (resume:V.progress -> I.boundary E.local -> s) (test:s -> Tot real) :
  Lemma (requires (let n = min offered (B.length cell.pending) in let work = min b.per_drive st.world.work_left in
    Atlas.KeySchedule.ActiveServerInstallStep.enabled cell.local.conn /\
    (let post = T.driven k st server cell n cap work (N.Drive server offered cap) (E.server_install cell.local n cap) in
     (forall x. 0.0R <=. test x) /\ D.supported (J.until (Mask.pair client server) b k a remaining post)
       (Await.drive client i j b k a hash (Tail.score client server blank (fun z -> test (resume (successor w) z)))))))
    (ensures (let n = min offered (B.length cell.pending) in let work = min b.per_drive st.world.work_left in
      Some? (shadow.at server) /\ Atlas.KeySchedule.ActiveServerInstallStep.enabled cell.local.conn /\
      (let post = T.driven k st server cell n cap work (N.Drive server offered cap) (E.server_install cell.local n cap) in
       G.probability (T.run b k a remaining post) (Hit.hit hash (i,j)) <=.
       D.expect (after client server blank b k a w shadow (Some?.v (shadow.at server)) offered cap remaining resume) test /\
       (st.world.work_left > 0 /\
        k.drive N.Server cell.local st.world.rng (B.take n cell.pending) cap work ==
          D.Return (E.server_install cell.local n cap) ==>
        J.resume b k a (J.DriveAt st server offered cap remaining) == T.run b k a remaining post)))) =
  let n = min offered (B.length cell.pending) in
  let q = E.server_install cell.local n cap in
  coupled client server blank src alg kc ks w b k a st shadow cell offered cap remaining resume test;
  let obs = Tail.score client server blank (fun z -> test (resume (successor w) z)) in
  let positive (u:N.world E.local) : Lemma (0.0R <=. obs (I.Ended u)) =
    assert (0.0R <=. test (resume (successor w) (Tail.visible client server blank (I.Ended u)))) in
  FStar.Classical.forall_intro positive;
  Await.server_drives client server i j hash b k a remaining st cell offered cap q obs;
  let work = min b.per_drive st.world.work_left in
  if st.world.work_left > 0 /\ k.drive N.Server cell.local st.world.rng (B.take n cell.pending) cap work == D.Return q then
    resumed b k a remaining st server cell offered cap q

