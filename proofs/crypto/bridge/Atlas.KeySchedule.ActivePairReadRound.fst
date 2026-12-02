module Atlas.KeySchedule.ActivePairReadRound

#set-options "--z3rlimit_factor 4"

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module P = Atlas.KeySchedule.ActiveTraceProjection
module J = Atlas.KeySchedule.ActivePairJournalCut
module I = Atlas.KeySchedule.ActivePairInterleaving
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Sched = Atlas.KeySchedule.ActivePairControllerInterleave
module R = Atlas.KeySchedule.ActiveFinishedRouter
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Wait = Atlas.KeySchedule.ActivePairAwaitReport
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Hist = Atlas.KeySchedule.ActivePairControllerHistory
module Charge = Atlas.KeySchedule.ActivePairReceiptCharge
module RR = Atlas.KeySchedule.ActivePairReadResume
module Commit = Atlas.KeySchedule.ActivePairReadCommit
module K = Atlas.KeySchedule.ActiveClientClock
module W = Atlas.KeySchedule.ActiveWaitingFinished
module Ingress = Atlas.KeySchedule.ActiveClientIngress
module FIFO = Atlas.KeySchedule.ActiveReadSchedule
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module S = Atlas.KeySchedule.ActiveSiblingRecords
module A = Atlas.KeySchedule.ActiveReceiveDrive
module CI = Atlas.KeySchedule.ClientInput
module Frag = Atlas.KeySchedule.ActiveFragment
module Enc = Atlas.KeySchedule.Encoding
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module SZ = FStar.SizeT
module L = FStar.List.Tot
module Later = Atlas.KeySchedule.ActivePairLaterDrive

let round (#h:H.handle) (#s #db:Type0) (client server:N.sid{client <> server}) (blank:E.local) (i j:nat{i < j})
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat)
  (st:T.state E.local{Wait.waiting client i j st /\ Peer.issued server j h (P.trace E.project st.past)})
  (u:N.world E.local{I.agrees (Pair.pair client server) (Mon.erase st.world) u})
  (c:N.cell E.local{st.world.at client == Some c /\ c.side == N.Client /\ c.live /\ E.reads c.local /\
    c.local.conn.cs_model.model_control == W.waiting /\ c.local.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\
    c.local.conn.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake /\
    Some? c.local.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic})
  (ticks:pos{c.local.pc == E.Client (K.Read ticks)}) (offer:nat) (cap:nat{cap <= st.world.output_left})
  (history:TLS13.Crypto.RandomTrace.trace) (width:nat -> nat) (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes)
  (msg:Hash.input{msg == c.local.conn.cs_model.model_handshake.hs_transcript}) (p:Frag.parser{Frag.parses 16640 p})
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac})
  (resume:RR.result -> I.boundary E.local -> s) (go:s -> R.program h) (handler:R.handler h db)
  (store:db) (seen:list Mac.word{Hist.covered h st.past seen}) :
  Lemma (requires (let x = c.local in let cs = x.conn in let rd = cs.cs_model.model_record.record_read in
    let n = min offer (B.length c.pending) in let input = B.take n c.pending in
    let q = E.read x history input cap width fuel net app in
    let post = T.driven k st client c n cap (min b.per_drive st.world.work_left) (N.Drive client offer cap) q in
    let f = FIFO.receive input x.physical x.ahead Ingress.capacity ticks width in
    let keys = Tr.native rd.alg (Some?.v cs.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
    let v = RR.observed f.left (CI.structural cs) rd.seq (B.length msg) (Frag.project cs.cs_model) p
      (S.open_record rd.alg rd.seq Ingress.capacity (keys Tr.RecordKey) (keys Tr.RecordIV)) (Enc.from_bytes f.buffered) (A.test hash mac cs) in
    q.milestones == [] /\ q.outcome == N.Running ==>
      Later.smaller_drives client server i j h seen b k a hash remaining post
        (Sched.score client server blank (Sched.clean (resume v)) go handler store (mac (keys Tr.Finished)) seen)))
    (ensures (Some? (u.at client) /\ (Some?.v (u.at client)).pending == c.pending /\
      (let x = c.local in let cs = x.conn in let rd = cs.cs_model.model_record.record_read in
       let n = min offer (B.length c.pending) in let input = B.take n c.pending in
       let q = E.read x history input cap width fuel net app in
       let post = T.driven k st client c n cap (min b.per_drive st.world.work_left) (N.Drive client offer cap) q in
       let f = FIFO.receive input x.physical x.ahead Ingress.capacity ticks width in
       let keys = Tr.native rd.alg (Some?.v cs.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
       let wait = RR.next #s #h #rd.alg client server blank b k a remaining u (Some?.v (u.at client)) offer cap f.used ticks resume in
       let code = RR.route hash (keys Tr.RecordKey) (keys Tr.RecordIV) msg (CI.structural cs) rd.seq (Frag.project cs.cs_model) p
         f.left (Enc.from_bytes f.buffered) (S.open_record rd.alg rd.seq Ingress.capacity) wait go in
       G.probability (T.run b k a remaining post) (Hit.hit hash (i,j)) <=. R.run code handler store (mac (keys Tr.Finished)) seen))) =
  let x = c.local in let cs = x.conn in let rd = cs.cs_model.model_record.record_read in
  let n = min offer (B.length c.pending) in let input = B.take n c.pending in let q = E.read x history input cap width fuel net app in
  let post = T.driven k st client c n cap (min b.per_drive st.world.work_left) (N.Drive client offer cap) q in
  let f = FIFO.receive input x.physical x.ahead Ingress.capacity ticks width in
  let keys = Tr.native rd.alg (Some?.v cs.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let key,iv,fin = keys Tr.RecordKey,keys Tr.RecordIV,keys Tr.Finished in
  let m = CI.structural cs in let buf = Frag.project cs.cs_model in let op = S.open_record rd.alg rd.seq Ingress.capacity in
  let bytes = Enc.from_bytes f.buffered in let v = RR.observed f.left m rd.seq (B.length msg) buf p (op key iv) bytes (A.test hash mac cs) in
  RR.exact client server blank b k a remaining st u c ticks offer cap history width fuel net app msg p hash mac resume go handler store seen;
  let wait = RR.next #s #h #rd.alg client server blank b k a remaining u (Some?.v (u.at client)) offer cap f.used ticks resume in
  let code = RR.route hash key iv msg m rd.seq buf p f.left bytes op wait go in
  R.range code handler store (mac fin) seen;
  let score = R.run code handler store (mac fin) seen in
  assert (Commit.fresh v (hash msg) seen ==> score == 1.0R);
  if q.milestones <> [] then (
    Atlas.KeySchedule.ActivePairNativeReadScore.receipt x ticks history input cap width fuel net app hash mac msg p
      (fun _ -> SSProve.Oracle.Ret ()) handler store seen;
    let cont = RR.follow hash key iv wait go in
    Atlas.KeySchedule.ActivePairWaitingTurn.endpoint x ticks history input cap width fuel net app msg hash mac p cont handler store seen;
    assert (q.local'.conn.cs_model.model_control == W.accepted /\ f.left > 0);
    eliminate exists resp. Atlas.KeySchedule.ActivePairWaitingTurn.receipt cs q ticks f.used msg f.buffered hash mac p cont handler store seen resp with
      (RR.conclusive cs q ticks f.used msg f.buffered f.left hash mac p go handler store seen wait resp);
    assert (not (L.mem (hash msg) seen) ==> Commit.fresh v (hash msg) seen);
    Charge.driven client server i j hash h b k a remaining st c offer cap q seen msg;
    let prob = G.probability (T.run b k a remaining post) (Hit.hit hash (i,j)) in
    if L.mem (hash msg) seen then assert (prob <=. 0.0R /\ 0.0R <=. score)
    else assert (prob <=. 1.0R /\ score == 1.0R))
  else (
    P.logs E.project st.past; Atlas.KeySchedule.ActivePairPositions.within j (P.trace E.project st.past);
    Wait.silent_client client i j b k a hash remaining st c offer cap q;
    if Commit.fresh v (hash msg) seen then (
      D.supported_all (T.run b k a remaining post) (fun out -> G.indicator (Hit.hit hash (i,j)) out <=. 1.0R);
      G.upper (T.run b k a remaining post) (G.indicator (Hit.hit hash (i,j))) 1.0R)
    else if q.outcome == N.Running then (
      let cont = Sched.clean (resume v) in let value = Sched.score client server blank cont go handler store (mac fin) seen in
      let nonneg (w:N.world E.local) : Lemma (0.0R <=. value (I.Ended w)) =
        R.range (go (Sched.red client server blank cont (I.Ended w))) handler store (mac fin) seen in
      FStar.Classical.forall_intro nonneg;
      Later.carry server j h seen st.past (Atlas.KeySchedule.ActiveCut.Ran client c input cap (min b.per_drive st.world.work_left) q);
      Later.recursive client server i j h seen b k a hash remaining post value;
      Wait.drives client (Pair.pair client server) i j hash b k a remaining post value))
