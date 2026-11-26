module Atlas.KeySchedule.ActivePairDrainResume

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module C = Atlas.KeySchedule.ActiveChronology
module K = Atlas.KeySchedule.ActiveClientClock
module Commit = Atlas.KeySchedule.ActivePairClientCommit
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module I = Atlas.KeySchedule.ActivePairInterleaving
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module Op = Atlas.KeySchedule.ActivePairControllerDrain
module State = Atlas.KeySchedule.ActivePairDrainState
module Drain = Atlas.KeySchedule.ActiveClientDrain
module T = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module Rx = Atlas.KeySchedule.ActiveReceiveRouter
module A = Atlas.KeySchedule.ActiveReceiveCheck
module D = Atlas.KeySchedule.ActiveReceiveDrive
module G = Atlas.KeySchedule.ActiveFragment
module CI = Atlas.KeySchedule.ClientInput
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module GhostScore = Atlas.KeySchedule.ActiveGhostScore
module Cr = TLS13.Crypto.Spec
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module DR = TLS13.Impl.Client.DrainReplay
module Reach = TLS13.Spec.StateMachine.Reachability
module L = FStar.List.Tot

#set-options "--z3rlimit 10"

let cursor (remaining:nat) (m:CI.metadata) (b:G.buffer) (a:G.attempt) =
  State.boundary remaining (State.control m.control a) (G.residual b a)

let next (#s:Type0) (#h:H.handle) (#alg:Cr.aead_alg) (client server:N.sid) (blank:E.local) (b:N.limits)
  (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (u:N.world E.local) (cell:N.cell E.local)
  (offered:nat) (cap:nat{cap <= u.output_left}) (ticks:nat) (m:CI.metadata) (buf:G.buffer)
  (resume:G.attempt -> I.boundary E.local -> s) (v:G.attempt) : T.turn h alg s =
  let shadow = Commit.drained b client blank u cell offered cap (cursor ticks m buf v) in
  Wait.turn client server blank b k a remaining shadow (Wait.clean (resume v))

let score (#s:Type0) (#h:H.handle) (#alg:Cr.aead_alg) (hash:Hash.hash) (key:Cr.aead_key alg)
  (iv:Cr.aead_nonce) (msg:Hash.input) (m:CI.metadata) (seq:nat) (buf:G.buffer) (p:G.parser)
  (go:G.attempt -> R.program h) (handler:R.handler h s) (store:s) (mac:Mac.mac) (fin:Mac.word) (seen:list Mac.word) :
  Lemma (let d = A.drain p m seq (B.length msg) buf in let test = A.verified mac fin (hash msg) in
    R.run (T.advance hash key iv (Op.turn msg m seq buf p) go) handler store (mac fin) seen ==
      (if State.wins d test (hash msg) seen then 1.0R else R.run (go (A.eval d test)) handler store (mac fin) seen)) =
  let d = A.drain p m seq (B.length msg) buf in
  assert (T.advance hash key iv (Op.turn msg m seq buf p) go ==
    Rx.issue hash msg (A.drain p m seq (B.length msg) buf) (fun r -> go r))
    by (FStar.Tactics.norm [delta_only [`%T.advance;`%Op.turn]; iota; zeta]; FStar.Tactics.trefl ());
  Rx.score hash msg d (fun r -> go r) handler store mac fin seen;
  match d with | A.Done _ | A.Check _ _ -> ()

let follow (#s:Type0) (#h:H.handle) (#alg:Cr.aead_alg) (hash:Hash.hash) (key:Cr.aead_key alg)
  (iv:Cr.aead_nonce) (wait:G.attempt -> T.turn h alg s) (go:s -> R.program h) (v:G.attempt) =
  T.advance hash key iv (wait v) go

let exact (#s #db:Type0) (#h:H.handle) (#alg:Cr.aead_alg) (client server:N.sid) (blank:E.local) (b:N.limits)
  (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (st:C.state E.local)
  (u:N.world E.local{I.agrees (Pair.pair client server) (Mon.erase st.world) u})
  (c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client /\ E.synchronized c.local /\
    Reach.connection_state_consistent c.local.conn /\ Some? c.local.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic})
  (ticks:pos{c.local.pc == E.Client (K.Drain ticks)}) (offered:nat) (cap:nat{cap <= st.world.output_left})
  (history:TLS13.Crypto.RandomTrace.trace) (p:G.parser{G.parses 16640 p})
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac})
  (msg:Hash.input{msg == c.local.conn.cs_model.model_handshake.hs_transcript}) (key:Cr.aead_key alg) (iv:Cr.aead_nonce)
  (resume:G.attempt -> I.boundary E.local -> s) (go:s -> R.program h) (handler:R.handler h db) (store:db) (seen:list Mac.word) :
  Lemma (Some? (u.at client) /\
    (let x = c.local in let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
     let q = E.client_drain x history n cap in let cs = x.conn in let hs = cs.cs_model.model_handshake in
     let seq = cs.cs_model.model_record.record_read.seq in let buf = G.project cs.cs_model in let m = CI.structural cs in
     let fin = TLS13.Keys.finished_key (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
     let d = A.pending p cs in let test = A.verified mac fin (hash msg) in let v = A.eval d test in
     let wait = next #s #h #alg client server blank b k a remaining u (Some?.v (u.at client)) offered cap (ticks-1) m buf resume in
     let code = T.advance hash key iv (Op.turn msg m seq buf p) (follow hash key iv wait go) in
     let native = (C.driven k st client c n cap work (N.Drive client offered cap) q).world in
     let post = q.local'.conn.cs_model in
     post.model_control == State.control m.control v /\ G.project post == G.residual buf v /\
     post.model_handshake.hs_transcript == State.transcript msg buf v /\ post.model_record.record_read.seq == State.sequence seq v /\
     q.local'.pc == E.Client (cursor (ticks-1) m buf v) /\
     R.run code handler store (mac fin) seen == (if State.wins d test (hash msg) seen then 1.0R else
       GhostScore.expect (I.until (Pair.pair client server) b k a remaining native)
         (Wait.score client server blank (Wait.clean (resume v)) go handler store (mac fin) seen)))) =
  let x = c.local in let cs = x.conn in let hs = cs.cs_model.model_handshake in
  let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in let q = E.client_drain x history n cap in
  let seq = cs.cs_model.model_record.record_read.seq in let buf = G.project cs.cs_model in let m = CI.structural cs in
  let traffic = (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in let fin = TLS13.Keys.finished_key traffic in
  let test = A.verified mac fin (hash msg) in let d = A.pending p cs in let v = A.eval d test in
  A.agrees cs hash mac traffic;
  Drain.generates cs history ticks; assert (DR.completed cs q.local'.conn);
  State.exact p cs q.local'.conn test (ticks-1);
  Commit.frame client server b k st u blank c offered cap q;
  let cell = Some?.v (u.at client) in let pc = cursor (ticks-1) m buf v in
  let wait = next #s #h #alg client server blank b k a remaining u cell offered cap (ticks-1) m buf resume in
  assert (d == A.drain p m seq (B.length msg) buf);
  score hash key iv msg m seq buf p (follow hash key iv wait go) handler store mac fin seen;
  let run = R.run (T.advance hash key iv (Op.turn msg m seq buf p) (follow hash key iv wait go)) handler store (mac fin) seen in
  if State.wins d test (hash msg) seen then assert (run == 1.0R)
  else (
    assert (run == R.run (follow hash key iv wait go v) handler store (mac fin) seen);
    let native = (C.driven k st client c n cap work (N.Drive client offered cap) q).world in
    let shadow = Commit.drained b client blank u cell offered cap pc in
    assert (follow hash key iv wait go v == T.advance hash key iv
      (Wait.turn client server blank b k a remaining shadow (Wait.clean (resume v))) go);
    Wait.clean_exact client server blank b k a remaining native shadow
      (resume v) hash key iv go handler store (mac fin) seen)
