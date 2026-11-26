module Atlas.KeySchedule.ActivePairSetupRound

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveTargetInteraction
module Turns = Atlas.KeySchedule.ActivePairSetupTurns
module M = Atlas.KeySchedule.ActivePairFlightMachine
module J = Atlas.KeySchedule.ActivePairFlightBoundary
module I = Atlas.KeySchedule.ActivePairInterleaving
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module V = Atlas.KeySchedule.ActivePairServerTailSchedule
module S = Atlas.KeySchedule.ActivePairClientSetup
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Mac = Atlas.KeySchedule.ActiveFinished
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module R = Atlas.KeySchedule.ActiveFinishedRouter
module Cr = TLS13.Crypto.Spec
module B = TLS13.Bytes
module D = SSProve.Distribution
module C = Atlas.KeySchedule.ActiveChronology
module G = Atlas.KeySchedule.ActiveGhostScore
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module Install = Atlas.KeySchedule.ActivePairSetupInstall
module Reader = Atlas.KeySchedule.ActivePairReaderState
module SZ = FStar.SizeT

type state (a:Type0) (client:N.sid) = option S.cursor & (a & M.state E.local client)

let value (#client:N.sid) (#a #db:Type0) (#h:H.handle) (z:J.boundary E.local) (kc:a)
  (go:state a client -> R.program h) (handler:R.handler h db) (store:db) (tag:Mac.word -> Mac.word)
  (seen:list Mac.word) (pc:S.cursor) (cut:I.boundary E.local) =
  R.run (go (Turns.resume z kc pc cut)) handler store tag seen

let draw (#client:N.sid) (#a #db:Type0) (#h:H.handle) (#alg:Cr.aead_alg)
  (z:J.boundary E.local) (kc:a) (pc:S.cursor) (cuts:D.dist (I.boundary E.local))
  (hash:Hash.hash) (key:Cr.aead_key alg) (iv:Cr.aead_nonce) (go:state a client -> R.program h)
  (handler:R.handler h db) (store:db) (tag:Mac.word -> Mac.word) (seen:list Mac.word) :
  Lemma (R.run (T.advance hash key iv (Turns.scheduled z kc (Some (pc,cuts))) go) handler store tag seen ==
      D.expect cuts (value z kc go handler store tag seen pc)) =
  let ds = D.map (Turns.resume #E.local #a #client z kc pc) cuts in
  assert (T.advance hash key iv (Turns.scheduled z kc (Some (pc,cuts))) go ==
    Wait.bind_draw (D.map (Turns.resume z kc pc) cuts) go) by (FStar.Tactics.trefl ());
  assert (T.advance hash key iv (T.Draw ds) go == Wait.bind_draw ds go) by (FStar.Tactics.trefl ());
  Wait.sampled ds go handler store tag seen;
  D.expect_map_as cuts (Turns.resume #E.local #a #client z kc pc) (fun v -> R.run (go v) handler store tag seen)
    (value z kc go handler store tag seen pc)

let keys (#a #db:Type0) (#h:H.handle) (#alg:Cr.aead_alg)
  (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (adv:N.strategy)
  (p:U.profile) (raw:B.bytes)
  (phase:S.phase) (ticks:pos) (physical:B.bytes) (ahead:Reader.pending) (st:C.state E.local)
  (shadow:N.world E.local{I.agrees (Pair.pair client server) (Mon.erase st.world) shadow /\ shadow.work_left > 0})
  (cell:N.cell E.local{st.world.at client == Some cell /\ cell.live /\ cell.side == N.Client})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (remaining:nat)
  (z:J.boundary E.local{z.cut == I.DriveAt shadow client offered cap remaining}) (kc:a)
  (q:N.quantum E.local N.Client (min offered (B.length cell.pending)) cap{q.draws == [] /\
    q.emitted == B.empty /\ q.consumed == 0 /\ q.outcome == snd (S.key_next p.cfg raw phase ticks physical ahead)})
  (hash:Hash.hash) (key:Cr.aead_key alg) (iv:Cr.aead_nonce) (go:state a client -> R.program h)
  (handler:R.handler h db) (store:db) (tag:Mac.word -> Mac.word) (seen:list Mac.word) :
  Lemma (let pc = S.Keys phase ticks physical ahead in
    let schedule = S.schedule client server blank b k adv (SZ.v p.network) p.ser p.clear p.cfg p.width in
    let turn = Turns.scheduled z kc (schedule raw pc z.cut) in
    let test = value z kc go handler store tag seen in let n = min offered (B.length cell.pending) in
    let post = C.driven k st client cell n cap (min b.per_drive st.world.work_left) (N.Drive client offered cap) q in
    let next = fst (S.key_next p.cfg raw phase ticks physical ahead) in
    R.run (T.advance hash key iv turn go) handler store tag seen ==
      G.expect (I.until (Pair.pair client server) b k adv remaining post.world) (V.score client server blank (test next))) =
  let pc = S.Keys phase ticks physical ahead in let test = value z kc go handler store tag seen in
  let schedule = S.schedule client server blank b k adv (SZ.v p.network) p.ser p.clear p.cfg p.width in
  Install.scheduled client server blank b k adv p raw phase ticks physical ahead st shadow cell offered cap remaining q test;
  let Some v = schedule raw pc z.cut in
  assert (Turns.scheduled #E.local #a #client #h #alg z kc (Some v) ==
    T.Draw (D.map (Turns.resume z kc (fst v)) (snd v))) by (FStar.Tactics.trefl ());
  assert (fst v == fst (S.key_next p.cfg raw phase ticks physical ahead));
  draw z kc (fst v) (snd v) hash key iv go handler store tag seen;
  let post = C.driven k st client cell (min offered (B.length cell.pending)) cap
    (min b.per_drive st.world.work_left) (N.Drive client offered cap) q in
  assert (D.expect (snd v) (test (fst v)) == G.expect (I.until (Pair.pair client server) b k adv remaining post.world)
    (V.score client server blank (test (fst v))));
  assert (v == (fst v,snd v))

module Await = Atlas.KeySchedule.ActivePairAwaitReport
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Journal = Atlas.KeySchedule.ActivePairJournalCut
module P = Atlas.KeySchedule.ClientInstallationPrefix
module CS = TLS13.Spec.StateMachine
module RT = TLS13.Crypto.RandomTrace
module L = FStar.List.Tot

let silent (#a #db:Type0) (#h:H.handle) (#alg:Cr.aead_alg)
  (client server:N.sid) (blank:E.local) (i j:nat{i < j}) (b:N.limits) (k:N.kernel E.local) (adv:N.strategy)
  (p:U.profile) (raw:B.bytes)
  (phase:S.phase) (ticks:pos) (physical:B.bytes) (ahead:Reader.pending)
  (st:C.state E.local{Await.waiting client i j st /\ j < L.length st.past})
  (shadow:N.world E.local{I.agrees (Pair.pair client server) (Mon.erase st.world) shadow /\ shadow.work_left > 0})
  (cell:N.cell E.local{st.world.at client == Some cell /\ cell.live /\ cell.side == N.Client})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (remaining:nat)
  (z:J.boundary E.local{z.cut == I.DriveAt shadow client offered cap remaining}) (kc:a)
  (q:N.quantum E.local N.Client (min offered (B.length cell.pending)) cap{q.draws == [] /\ q.milestones == [] /\
    q.emitted == B.empty /\ q.consumed == 0 /\ q.outcome == snd (S.key_next p.cfg raw phase ticks physical ahead)})
  (hash:Hash.hash) (key:Cr.aead_key alg) (iv:Cr.aead_nonce)
  (go:state a client -> R.program h) (handler:R.handler h db) (store:db) (tag:Mac.word -> Mac.word) (seen:list Mac.word) :
  Lemma (requires (let n = min offered (B.length cell.pending) in let work = min b.per_drive st.world.work_left in
    let post = C.driven k st client cell n cap work (N.Drive client offered cap) q in
    let next = fst (S.key_next p.cfg raw phase ticks physical ahead) in
    let test = V.score client server blank (value z kc go handler store tag seen next) in
    q.outcome == N.Running ==>
      D.supported (Journal.until (Pair.pair client server) b k adv remaining post) (Await.drive client i j b k adv hash test)))
    (ensures (let n = min offered (B.length cell.pending) in let work = min b.per_drive st.world.work_left in
      let post = C.driven k st client cell n cap work (N.Drive client offered cap) q in
      let pc = S.Keys phase ticks physical ahead in let next,status = S.key_next p.cfg raw phase ticks physical ahead in
      let schedule = S.schedule client server blank b k adv (SZ.v p.network) p.ser p.clear p.cfg p.width in
      let turn = Turns.scheduled z kc (schedule raw pc z.cut) in
      Await.waiting client i j post /\
      G.probability (C.run b k adv remaining post) (Hit.hit hash (i,j)) <=.
        R.run (T.advance hash key iv turn go) handler store tag seen)) =
  let n = min offered (B.length cell.pending) in let work = min b.per_drive st.world.work_left in
  let post = C.driven k st client cell n cap work (N.Drive client offered cap) q in
  let next = fst (S.key_next p.cfg raw phase ticks physical ahead) in
  let test = V.score client server blank (value z kc go handler store tag seen next) in
  Await.silent_client client i j b k adv hash remaining st cell offered cap q;
  keys client server blank b k adv p raw phase ticks physical ahead st shadow cell offered cap remaining z kc
    q hash key iv go handler store tag seen;
  if q.outcome = N.Running then (
    introduce forall w. 0.0R <=. test (I.Ended w) with (
      R.range (go (Turns.resume z kc next (V.visible client server blank (I.Ended w)))) handler store tag seen);
    Await.drives client (Pair.pair client server) i j hash b k adv remaining post test)
  else (
    let schedule = S.schedule client server blank b k adv (SZ.v p.network) p.ser p.clear p.cfg p.width in
    let turn = Turns.scheduled z kc (schedule raw (S.Keys phase ticks physical ahead) z.cut) in
    R.range (T.advance hash key iv turn go) handler store tag seen)
