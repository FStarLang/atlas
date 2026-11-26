module Atlas.KeySchedule.ActivePairLocalRound

open FStar.Real
module Native = Atlas.KeySchedule.ActivePairLocalDrive
module Turns = Atlas.KeySchedule.ActivePairReaderTurns
module Reader = Atlas.KeySchedule.ActivePairReaderState
module Frame = Atlas.KeySchedule.ActivePairReaderFrame
module M = Atlas.KeySchedule.ActivePairFlightMachine
module J = Atlas.KeySchedule.ActivePairFlightBoundary
module W = Atlas.KeySchedule.ActivePairWriterState
module N = Atlas.KeySchedule.ActiveHandshake
module Chron = Atlas.KeySchedule.ActiveChronology
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module I = Atlas.KeySchedule.ActivePairInterleaving
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module K = Atlas.KeySchedule.ActiveClientClock
module C = TLS13.Crypto.Spec
module H = Atlas.KeySchedule.ActiveFinishedInstall
module T = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module S = Atlas.KeySchedule.ActiveSiblingRecords
module Rd = Atlas.KeySchedule.ActiveClientRecord
module G = Atlas.KeySchedule.ActiveFragment
module Checks = Atlas.KeySchedule.ActivePairClientChecks
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module B = TLS13.Bytes
module Later = Atlas.KeySchedule.ActivePairLaterDrive
module Await = Atlas.KeySchedule.ActivePairAwaitReport
module Hist = Atlas.KeySchedule.ActivePairControllerHistory
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Score = Atlas.KeySchedule.ActiveGhostScore
module L = FStar.List.Tot

let round (#db:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (client server:N.sid{client <> server}) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (i j:nat{i < j}) (st:Chron.state E.local{Await.waiting client i j st /\ j < L.length st.past})
  (cell:N.cell E.local{st.world.at client == Some cell /\ cell.live /\ cell.side == N.Client})
  (width:nat -> nat) (p:G.parser) (checks:Checks.checks) (op:nat -> S.operation alg (option Rd.opened))
  (tools:W.tools alg) (other:J.boundary E.local -> T.turn h alg (M.state E.local client))
  (z:J.boundary E.local) (f:Frame.frame E.local client{I.agrees (Mask.pair client server) (Mon.erase st.world) f.world /\
    f.cap <= st.world.output_left})
  (r:Reader.reader{r.operation <> Reader.NetworkRead}) (post:Reader.bounded_result r{Reader.local_post r checks == Some post})
  (q:N.quantum E.local N.Client (min f.offered (B.length cell.pending)) f.cap{Native.matches q post})
  (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (pad:nat) (turns:nat{pad+3 <= turns})
  (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word) (store:db) (seen:list Mac.word) :
  Lemma (requires (let cut = Mon.boundary (Mask.redact client server blank z.cut) in
    (match cut with | I.DriveAt _ sid _ _ _ -> sid == client | _ -> False) /\
    (match z.client_state.projection with | None -> False | Some pre ->
      Reader.prepare z.client_state.pc pre z.client_state.physical' z.client_state.ahead' == Some r) /\
    Frame.select client server blank cut == Some f /\
    Hist.covered h st.past seen /\ Peer.issued server j h (Proj.trace E.project st.past) /\
    (let choose = M.choose client server blank b k a width p checks op tools other in
     let next (z:J.boundary E.local) = T.run choose hash key iv pad (M.Boundary z) in
     let native = Chron.driven k st client cell (min f.offered (B.length cell.pending)) f.cap
       (min b.per_drive st.world.work_left) (N.Drive client f.offered f.cap) q in
     q.outcome == N.Running ==> Later.smaller_drives client server i j h seen b k a hash f.remaining native
       (Wait.score client server blank (Wait.clean (J.client_next z.server_state post)) (fun v -> next v) step store (mac fin) seen))))
    (ensures (let choose = M.choose client server blank b k a width p checks op tools other in
      let native = Chron.driven k st client cell (min f.offered (B.length cell.pending)) f.cap
        (min b.per_drive st.world.work_left) (N.Drive client f.offered f.cap) q in
      Score.probability (Chron.run b k a f.remaining native) (Hit.hit hash (i,j)) <=.
        R.run (T.run choose hash key iv turns (M.Boundary z)) step store (mac fin) seen)) =
  let choose = M.choose client server blank b k a width p checks op tools other in
  let next (z:J.boundary E.local) = T.run choose hash key iv pad (M.Boundary z) in
  let resume = J.client_next z.server_state in
  Native.compare client server blank b k a i j f.remaining st f.world cell f.offered f.cap r checks q post
    resume hash key iv (fun v -> next v) step store (mac fin) seen;
  Turns.local client server blank b k a width p checks op resume f r post hash key iv next;
  let padded (z:J.boundary E.local) (n:nat{pad <= n}) (st:db) (seen:list Mac.word) :
    Lemma (R.run (next z) step st (mac fin) seen <=. R.run (T.run choose hash key iv n (M.Boundary z)) step st (mac fin) seen) =
    Atlas.KeySchedule.ActivePairTurnScore.monotone choose hash key iv pad n step mac fin (M.Boundary z) st seen in
  FStar.Classical.forall_intro_4 padded;
  Turns.selected client server blank b k a width p checks op tools other z f r hash key iv next pad turns step mac fin store seen

module Fuel = Atlas.KeySchedule.ActivePairRoundFuel

module Journal = Atlas.KeySchedule.ActivePairJournalCut
module JS = Atlas.KeySchedule.ActivePairJournalScore
module ClockPad = Atlas.KeySchedule.ActivePairTurnScore

let recursive (#db:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (client server:N.sid) (blank:E.local) (i j:nat) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (remaining:nat) (native:Chron.state E.local) (choose:M.state E.local client -> T.turn h alg (M.state E.local client))
  (resume:I.boundary E.local -> J.boundary E.local) (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce)
  (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word) (store:db) (seen:list Mac.word) :
  Lemma (requires (forall (u:Chron.state E.local) sid o c (r:nat{r < remaining}).
    Atlas.KeySchedule.ActiveCut.branch (Journal.until (Mask.pair client server) b k a remaining native) (Journal.DriveAt u sid o c r) /\
    Later.facts client server j h seen remaining native (Journal.DriveAt u sid o c r) /\ Await.waiting client i j u ==>
    (let cut = I.DriveAt u.world sid o c r in
     JS.continued b k a (Hit.hit hash (i,j)) (Journal.DriveAt u sid o c r) <=.
       R.run (T.run choose hash key iv (Fuel.reader r) (M.Boundary (Wait.red client server blank (Wait.clean resume) cut)))
         step store (mac fin) seen)))
    (ensures (let next (z:J.boundary E.local) = T.run choose hash key iv (Fuel.reader remaining - 3) (M.Boundary z) in
      Later.smaller_drives client server i j h seen b k a hash remaining native
        (Wait.score client server blank (Wait.clean resume) (fun v -> next v) step store (mac fin) seen))) =
  let next (z:J.boundary E.local) = T.run choose hash key iv (Fuel.reader remaining - 3) (M.Boundary z) in
  let value = Wait.score client server blank (Wait.clean resume) (fun v -> next v) step store (mac fin) seen in
  introduce forall (u:Chron.state E.local) sid o c (r:nat{r < remaining}).
    Atlas.KeySchedule.ActiveCut.branch (Journal.until (Mask.pair client server) b k a remaining native) (Journal.DriveAt u sid o c r) /\
    Later.facts client server j h seen remaining native (Journal.DriveAt u sid o c r) /\ Await.waiting client i j u ==>
    JS.continued b k a (Hit.hit hash (i,j)) (Journal.DriveAt u sid o c r) <=. value (I.DriveAt u.world sid o c r)
    with (let cut = I.DriveAt u.world sid o c r in let z = Wait.red client server blank (Wait.clean resume) cut in
      Fuel.reader_next remaining r;
      ClockPad.monotone choose hash key iv (Fuel.reader r) (Fuel.reader remaining - 3) step mac fin (M.Boundary z) store seen)
