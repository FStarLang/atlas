module Atlas.KeySchedule.ActivePairTailScore

#set-options "--z3rlimit_factor 4"

open FStar.Real
module Sel = Atlas.KeySchedule.ActivePairWriterSelection
module V = Atlas.KeySchedule.ActivePairWriterState
module M = Atlas.KeySchedule.ActivePairFlightMachine
module J = Atlas.KeySchedule.ActivePairFlightBoundary
module T = Atlas.KeySchedule.ActiveTargetInteraction
module Turns = Atlas.KeySchedule.ActivePairSetupTurns
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module Chron = Atlas.KeySchedule.ActiveChronology
module Await = Atlas.KeySchedule.ActivePairAwaitReport
module Later = Atlas.KeySchedule.ActivePairLaterDrive
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Hist = Atlas.KeySchedule.ActivePairControllerHistory
module Wait = Atlas.KeySchedule.ActivePairServerTailSchedule
module Tail = Atlas.KeySchedule.ActivePairServerTail
module Steps = Atlas.KeySchedule.ActivePairServerTailSteps
module I = Atlas.KeySchedule.ActivePairInterleaving
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Mac = Atlas.KeySchedule.ActiveFinished
module R = Atlas.KeySchedule.ActiveFinishedRouter
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module G = Atlas.KeySchedule.ActiveGhostScore
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module D = SSProve.Distribution
module Rd = Atlas.KeySchedule.RecordRead
module F = Atlas.KeySchedule.Finished
module Enc = Atlas.KeySchedule.Encoding
module SZ = FStar.SizeT
module Draw = Atlas.KeySchedule.ActivePairControllerInterleave
module WT = Atlas.KeySchedule.ActivePairWriterTurns

let resume (#client:N.sid) (z:J.boundary E.local) (pc:V.progress) (cut:I.boundary E.local) : M.state E.local client =
  M.Boundary {z with server_state=pc;cut}

let observe (#db:Type0) (#h:H.handle) (#client:N.sid) (go:M.state E.local client -> R.program h)
  (z:J.boundary E.local) (step:R.handler h db) (store:db) (tag:Mac.word -> Mac.word) (seen:list Mac.word)
  (pc:V.progress) (cut:I.boundary E.local) = R.run (go (resume z pc cut)) step store tag seen

let sampled (#db:Type0) (#h:H.handle) (#alg:C.aead_alg) (client:N.sid) (z:J.boundary E.local)
  (pc:V.progress) (cuts:D.dist (I.boundary E.local)) (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce)
  (go:M.state E.local client -> R.program h) (step:R.handler h db) (store:db) (tag:Mac.word -> Mac.word) (seen:list Mac.word) :
  Lemma (R.run (T.advance hash key iv (Turns.server_tail client z (Some (pc,cuts))) go) step store tag seen ==
    D.expect cuts (fun cut -> R.run (go (resume z pc cut)) step store tag seen)) =
  [@@FStar.Attributes.inline_let_vc] let ds = D.map (resume #client z pc) cuts in
  assert (T.advance hash key iv (Turns.server_tail client z (Some (pc,cuts))) go == Draw.bind_draw ds go)
    by (FStar.Tactics.norm [delta_only [`%T.advance;`%Turns.server_tail;`%resume;`%Draw.bind_draw;`%fst;`%snd]; iota; zeta]; FStar.Tactics.trefl ());
  Draw.sampled ds go step store tag seen;
  D.expect_map_as cuts (resume #client z pc) (fun st -> R.run (go st) step store tag seen)
    (fun cut -> R.run (go (resume z pc cut)) step store tag seen)

let successor (alg:C.aead_alg) (traffic:C.secret) (#n #c:nat) (q:N.quantum E.local N.Server n c) (pc:V.progress) : prop =
  match pc with | V.Closed -> q.outcome <> N.Running
  | V.AwaitClient v -> q.outcome == N.Running /\ Steps.aligned alg traffic v q.local' | _ -> False

let selected (#db:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (x:Sel.config E.local alg h{x.client <> x.server}) (saved:Tail.ingress)
  (fuel:SZ.t{SZ.v fuel > 0}) (traffic:C.secret)
  (rd:Rd.message_decoder{Rd.message_realizes Atlas.KeySchedule.ActiveServerInput.capacity alg 0 rd})
  (fin:F.builder{F.realizes Atlas.KeySchedule.ActiveTranscriptBounds.limit fin})
  (i j:nat{i < j}) (hash:Hash.hash)
  (st:Chron.state E.local{Await.waiting x.client i j st /\ Peer.issued x.server j h (Proj.trace E.project st.past)})
  (c:N.cell E.local{st.world.at x.server == Some c /\ c.live /\ c.side == N.Server})
  (z:J.boundary E.local{not (V.Live? z.server_state)})
  (v:Tail.cursor{V.tail_cursor saved z.server_state == Some v /\ Steps.aligned alg traffic v c.local})
  (u:N.world E.local{u.work_left > 0 /\ I.agrees (Mask.pair x.client x.server) (Mon.erase st.world) u})
  (o:nat) (cap:nat{cap <= st.world.output_left}) (r:nat)
  (history:TLS13.Crypto.RandomTrace.trace) (net app:B.bytes)
  (key:C.aead_key alg) (iv:C.aead_nonce) (step:R.handler h db) (mac:Mac.mac) (fk:Mac.word)
  (store:db) (seen:list Mac.word{Hist.covered h st.past seen})
  (run:WT.single E.local db x.client h alg (Sel.choose x) z hash key iv step mac fk store seen) :
  Lemma (requires (Sel.cut x z == I.DriveAt u x.server o cap r /\
    (forall (z':J.boundary E.local). x.other z' == Turns.server_tail x.client z' (V.tail_schedule x.client x.server x.blank x.b x.k x.a x.width
      (SZ.v fuel) saved rd fin (Enc.encode traffic) z'.server_state z'.cut)) /\
    (let n = min o (B.length c.pending) in let input = B.take n c.pending in
     let q = Steps.native alg traffic v c.local history input cap x.width fuel net app in
     let post = Chron.driven x.k st x.server c n cap (min x.b.per_drive st.world.work_left) (N.Drive x.server o cap) q in
     forall pc. successor alg traffic q pc ==>
       Later.smaller_drives x.client x.server i j h seen x.b x.k x.a hash r post (Wait.score x.client x.server x.blank
         (fun cut -> R.run (run.next (resume z pc cut)) step store (mac fk) seen)))))
    (ensures (let n = min o (B.length c.pending) in let q = Steps.native alg traffic v c.local history (B.take n c.pending) cap x.width fuel net app in
      let post = Chron.driven x.k st x.server c n cap (min x.b.per_drive st.world.work_left) (N.Drive x.server o cap) q in
      G.probability (Chron.run x.b x.k x.a r post) (Hit.hit hash (i,j)) <=.
        R.run run.start step store (mac fk) seen)) =
  let n = min o (B.length c.pending) in let input = B.take n c.pending in let work = min x.b.per_drive st.world.work_left in
  let q = Steps.native alg traffic v c.local history input cap x.width fuel net app in
  let post = Chron.driven x.k st x.server c n cap work (N.Drive x.server o cap) q in
  [@@FStar.Attributes.inline_let_vc] let go = run.next in
  let test = observe go z step store (mac fk) seen in
  let pc,cuts = Wait.sampled_native x.client x.server x.blank x.b x.k x.a r st u c o cap x.width fuel saved z.server_state
    alg traffic v rd fin history net app test in
  assert (u.work_left == st.world.work_left);
  assert (D.expect cuts (test pc) == G.expect (I.until (Mask.pair x.client x.server) x.b x.k x.a r post.world)
    (Wait.score x.client x.server x.blank (test pc)));
  assert (match pc with | V.Closed -> q.outcome <> N.Running
     | V.AwaitClient v' -> q.outcome == N.Running /\ Steps.aligned alg traffic v' q.local' | _ -> False);
  Later.carry x.server j h seen st.past (Atlas.KeySchedule.ActiveCut.Ran x.server c input cap work q);
  let score = Wait.score x.client x.server x.blank (fun cut -> test pc cut) in
  Later.recursive x.client x.server i j h seen x.b x.k x.a hash r post score;
  let pos w : Lemma (0.0R <=. score (I.Ended w)) =
    R.range (go (resume z pc (Wait.visible x.client x.server x.blank (I.Ended w)))) step store (mac fk) seen in
  FStar.Classical.forall_intro pos;
  Await.server_drives x.client x.server i j hash x.b x.k x.a r st c o cap q score;
  let d = I.until (Mask.pair x.client x.server) x.b x.k x.a r post.world in
  let same_score cut : Lemma (score cut == Wait.score x.client x.server x.blank (test pc) cut) = () in
  FStar.Classical.forall_intro same_score;
  D.supported_all d (fun cut -> score cut == Wait.score x.client x.server x.blank (test pc) cut);
  G.agrees d score (Wait.score x.client x.server x.blank (test pc));
  let obs = Wait.score x.client x.server x.blank (test pc) in
  D.supported_all d (fun cut -> obs cut == obs cut);
  G.agrees d obs obs;
  assert (G.probability (Chron.run x.b x.k x.a r post) (Hit.hit hash (i,j)) <=. G.expect d score);
  assert (G.expect d score == D.expect cuts (test pc));
  Sel.tail x z ();
  let red = {z with J.cut=Sel.cut x z} in
  assert (Sel.choose x (M.Boundary z) == Turns.server_tail x.client red (Some (pc,cuts)));
  sampled x.client red pc cuts hash key iv go step store (mac fk) seen;
  let same cut : Lemma (test pc cut == R.run (go (resume red pc cut)) step store (mac fk) seen) = () in
  FStar.Classical.forall_intro same;
  D.expect_ext cuts (test pc) (fun cut -> R.run (go (resume red pc cut)) step store (mac fk) seen);
  assert (G.probability (Chron.run x.b x.k x.a r post) (Hit.hit hash (i,j)) <=. D.expect cuts (test pc));
  assert (D.expect cuts (test pc) == R.run (T.advance hash key iv (Sel.choose x (M.Boundary z)) go) step store (mac fk) seen);
  run.advance ()
