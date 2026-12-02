module Atlas.KeySchedule.ActivePairWriterFinishedRound

#set-options "--z3rlimit_factor 4"

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Src = Atlas.KeySchedule.ActiveAuthBranches
module V = Atlas.KeySchedule.ActivePairWriterState
module W = Atlas.KeySchedule.ActivePairWriterSteps
module Out = Atlas.KeySchedule.ActivePairWriterOutputRound
module F = Atlas.KeySchedule.ActiveServerFinishedWrite
module Tail = Atlas.KeySchedule.ActivePairServerTailSteps
module PC = Atlas.KeySchedule.ActivePairProductionCommit
module Hist = Atlas.KeySchedule.ActivePairControllerHistory
module Addr = Atlas.KeySchedule.ActiveReportHandle
module H = Atlas.KeySchedule.ActiveFinishedInstall
module I = Atlas.KeySchedule.ActivePairInterleaving
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module J = Atlas.KeySchedule.ActivePairJournalCut
module Wait = Atlas.KeySchedule.ActivePairServerTailSchedule
module Await = Atlas.KeySchedule.ActivePairAwaitReport
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes

type writer = w:V.writer{w.phase == V.Finished /\ V.ready w}

let progress (w:writer) (tag:C.digest32) (cap:nat) =
  V.Produced w.transcript tag (if cap < 58 then 0 else w.ticks-1)

let after (#s:Type0) (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (remaining:nat) (w:writer) (u:N.world E.local) (c:N.cell E.local) (offered:nat) (cap:nat{cap <= u.output_left})
  (resume:V.progress -> I.boundary E.local -> s) =
  V.produced b server blank w u c offered cap (fun next -> V.scheduled client server blank b k a remaining (resume next))

let available (offered:nat) (fifo:B.bytes) :
  n:nat{n == min offered (B.length fifo) /\ n <= B.length fifo /\ B.length (B.take n fifo) == n} =
  min offered (B.length fifo)

private let use_support (#t:Type0) (d:D.dist t) (p q:t -> prop) :
  Lemma (requires D.supported d p /\ D.supported d (fun z -> p z ==> q z))
    (ensures D.supported d q) =
  D.supported_conj d p (fun z -> p z ==> q z);
  D.supported_mono d (fun z -> p z /\ (p z ==> q z)) q

let pending (#s:Type0) (client server:N.sid) (blank:E.local) (i j:nat) (hash:Hash.hash)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (post:T.state E.local)
  (h:H.handle) (seen:list C.digest32) (pc:V.progress) (resume:V.progress -> I.boundary E.local -> s)
  (test:list C.digest32 -> s -> Tot real) =
  (forall x. 0.0R <=. test seen x) /\ D.supported (J.until (Mask.pair client server) b k a remaining post)
    (fun z -> Hist.boundary h seen z ==> Await.drive client i j b k a hash
      (Wait.score client server blank (fun cut -> test seen (resume pc cut))) z)

module Later = Atlas.KeySchedule.ActivePairLaterDrive
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module P = Atlas.KeySchedule.ActiveTraceProjection

let pending_at_smaller_drives (#s:Type0) (client server:N.sid) (blank:E.local) (i j:nat{i < j}) (hash:Hash.hash)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (post:T.state E.local)
  (h:H.handle) (seen:list C.digest32) (pc:V.progress) (resume:V.progress -> I.boundary E.local -> s)
  (test:list C.digest32 -> s -> Tot real) :
  Lemma (requires (forall x. 0.0R <=. test seen x) /\ Hist.covered h post.past seen /\
    Peer.issued server j h (P.trace E.project post.past) /\
    Later.smaller_drives client server i j h seen b k a hash remaining post
      (Wait.score client server blank (fun cut -> test seen (resume pc cut))))
    (ensures pending client server blank i j hash b k a remaining post h seen pc resume test) =
  let score = Wait.score client server blank (fun cut -> test seen (resume pc cut)) in
  let drive = Await.drive client i j b k a hash score in
  Later.recursive client server i j h seen b k a hash remaining post score;
  let one (z:J.boundary E.local) : Lemma (drive z ==> (Hist.boundary h seen z ==> drive z)) = () in
  FStar.Classical.forall_intro one;
  D.supported_mono (J.until (Mask.pair client server) b k a remaining post) drive
    (fun z -> Hist.boundary h seen z ==> Await.drive client i j b k a hash
      (Wait.score client server blank (fun cut -> test seen (resume pc cut))) z)

private let next_drives (#s:Type0) (client server:N.sid) (blank:E.local) (i j:nat) (hash:Hash.hash)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (post:T.state E.local)
  (h:H.handle) (seen:list C.digest32) (pc:V.progress) (resume:V.progress -> I.boundary E.local -> s)
  (test:list C.digest32 -> s -> Tot real) :
  Lemma (requires pending client server blank i j hash b k a remaining post h seen pc resume test /\
    D.supported (J.until (Mask.pair client server) b k a remaining post) (Hist.boundary h seen))
    (ensures (forall x. 0.0R <=. test seen x) /\ D.supported (J.until (Mask.pair client server) b k a remaining post)
      (Await.drive client i j b k a hash (Wait.score client server blank (fun cut -> test seen (resume pc cut)))) ) =
  use_support (J.until (Mask.pair client server) b k a remaining post) (Hist.boundary h seen)
    (Await.drive client i j b k a hash (Wait.score client server blank (fun cut -> test seen (resume pc cut))))

let compare (#s:Type0) (client server:N.sid{client <> server}) (blank:E.local)
  (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (w:writer)
  (i j:nat{i < j}) (hash:Hash.hash{Hash.realizes hash}) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (st:T.state E.local{Await.waiting client i j st})
  (u:N.world E.local{I.agrees (Mask.pair client server) (Mon.erase st.world) u})
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server /\ W.aligned src alg kc ks w c.local /\ F.enabled c.local.conn})
  (h:H.handle{Addr.address c.local.conn.cs_model.model_handshake == Some h}) (seen:list C.digest32{Hist.covered h st.past seen})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (remaining:nat) (resume:V.progress -> I.boundary E.local -> s)
  (test:list C.digest32 -> s -> Tot real) :
  Lemma (requires (let n = available offered c.pending in let q = E.server_finished_write src c.local n cap in
    let post = T.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
    let seen' = hash (V.finished_input w)::seen in let pc = progress w (F.tag c.local.conn) cap in
    pending client server blank i j hash b k a remaining post h seen' pc resume test))
    (ensures (Some? (u.at server) /\
      (let n = available offered c.pending in let q = E.server_finished_write src c.local n cap in
       let post = T.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
       let seen' = hash (V.finished_input w)::seen in
       G.probability (T.run b k a remaining post) (Hit.hit hash (i,j)) <=.
       D.expect (after client server blank b k a remaining w u (Some?.v (u.at server)) offered cap resume
         (F.tag c.local.conn) q.emitted) (test seen')))) =
  let n = available offered c.pending in let q = E.server_finished_write src c.local n cap in
  let post = T.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
  W.production client server src alg kc ks b k a st u blank c w offered cap remaining h hash seen;
  let seen' = hash (V.finished_input w)::seen in let pc = progress w (F.tag c.local.conn) cap in
  next_drives client server blank i j hash b k a remaining
    (T.driven k st server c (available offered c.pending) cap (min b.per_drive st.world.work_left) (N.Drive server offered cap)
      (E.server_finished_write src c.local (available offered c.pending) cap))
    h (hash (V.finished_input w)::seen) (progress w (F.tag c.local.conn) cap) resume test;
  let out:Atlas.KeySchedule.ActivePairEncryptedFlight.result = {
    reply=N.Output q.emitted q.outcome;transcript=q.local'.conn.cs_model.model_handshake.hs_transcript;seq=4} in
  Out.compare client server blank i j hash b k a st u c offered cap remaining
    (E.server_finished_write src c.local (available offered c.pending) cap) out
    (resume (progress w (F.tag c.local.conn) cap)) (test (hash (V.finished_input w)::seen));
  let cell = Some?.v (u.at server) in
  assert (PC.public_reply w.ticks cap q.emitted == out.reply);
  assert (PC.shadow b server blank u cell offered cap w.ticks q.emitted ==
    Atlas.KeySchedule.ActivePairEncryptedFlight.committed b server blank u cell offered cap out)
