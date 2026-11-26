module Atlas.KeySchedule.ActivePairControllerWrite

open FStar.Real
module W = Atlas.KeySchedule.ActivePairEncryptedFlight
module I = Atlas.KeySchedule.ActivePairInterleaving
module S = Atlas.KeySchedule.ActivePairFlightSuffix
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module Commit = Atlas.KeySchedule.ActivePairInstallCommit
module T = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module N = Atlas.KeySchedule.ActiveHandshake
module H = Atlas.KeySchedule.ActiveFinishedInstall
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveServerClock
module Src = Atlas.KeySchedule.ActiveAuthBranches
module Step = Atlas.KeySchedule.ActiveServerFlightStep
module Chron = Atlas.KeySchedule.ActiveChronology
module Traffic = Atlas.KeySchedule.ActiveTrafficFinished
module Mac = Atlas.KeySchedule.ActiveFinished
module G = Atlas.KeySchedule.ActiveGhostScore

#set-options "--z3rlimit 10"

let seal (#h:H.handle) (#alg:C.aead_alg) (fmt:W.format alg) (prior:B.bytes) (ticks:pos) (cap:nat) : T.turn h alg W.result =
  T.Seal fmt.seal (Atlas.KeySchedule.Encoding.from_bytes fmt.bytes) (W.written fmt prior ticks cap)

let after (#local #state:Type0) (#h:H.handle) (#alg:C.aead_alg) (client server:N.sid) (blank:local)
  (b:N.limits) (k:N.kernel local) (a:N.strategy) (remaining:nat) (u:N.world local) (cell:N.cell local)
  (offered:nat) (cap:nat{cap <= u.output_left}) (resume:W.result -> I.boundary local -> state) (v:W.result) : T.turn h alg state =
  Wait.turn client server blank b k a remaining (W.committed b server blank u cell offered cap v) (resume v)

let route (#h:H.handle) (#alg:C.aead_alg) (#state:Type0) (hash:Atlas.KeySchedule.ActiveCollisionReport.hash)
  (key:C.aead_key alg) (iv:C.aead_nonce) (fmt:W.format alg) (prior:B.bytes) (ticks:pos) (cap:nat)
  (wait:W.result -> T.turn h alg state) (go:state -> R.program h) : R.program h =
  T.advance hash key iv (seal #h fmt prior ticks cap) (fun v -> T.advance hash key iv (wait v) go)

let unroll (#h:H.handle) (#alg:C.aead_alg) (#state:Type0) (hash:Atlas.KeySchedule.ActiveCollisionReport.hash)
  (key:C.aead_key alg) (iv:C.aead_nonce) (fmt:W.format alg) (prior:B.bytes) (ticks:pos) (cap:nat)
  (wait:W.result -> T.turn h alg state) (go:state -> R.program h) :
  Lemma (route hash key iv fmt prior ticks cap wait go == T.advance hash key iv (wait (W.write fmt prior ticks cap key iv)) go) =
  assert (route hash key iv fmt prior ticks cap wait go == T.advance hash key iv (wait (W.write fmt prior ticks cap key iv)) go)
    by (FStar.Tactics.norm [delta_only [`%route;`%seal;`%T.advance;`%W.write]; iota; zeta]; FStar.Tactics.trefl ())

let emitted (#state #store:Type0) (#h:H.handle) (#alg:C.aead_alg) (client server:N.sid) (blank:E.local)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (st:Chron.state E.local)
  (u:N.world E.local{I.agrees (S.pair client server) st.world u}) (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (fmt:W.format alg) (prior:B.bytes) (ticks:pos)
  (q:N.quantum E.local N.Server (min offered (B.length c.pending)) cap)
  (resume:W.result -> I.boundary E.local -> state) (hash:Atlas.KeySchedule.ActiveCollisionReport.hash)
  (key:C.aead_key alg) (iv:C.aead_nonce) (go:state -> R.program h) (step:R.handler h store) (s:store)
  (tag:Mac.word -> Mac.word) (seen:list Mac.word) :
  Lemma (requires (W.write fmt prior ticks cap key iv).reply == N.Output q.emitted q.outcome /\
      q.consumed == 0 /\ q.attempts == [] /\ q.milestones == [] /\ q.draws == [])
    (ensures (Some? (u.at server) /\ (let n = min offered (B.length c.pending) in
      let native = (Chron.driven k st server c n cap (min b.per_drive u.work_left) (N.Drive server offered cap) q).world in
      let v = W.write fmt prior ticks cap key iv in
      let wait = after #E.local #state #h #alg client server blank b k a remaining u (Some?.v (u.at server)) offered cap resume in
      R.run (route hash key iv fmt prior ticks cap wait go) step s tag seen == G.expect (I.until (S.pair client server) b k a remaining native)
        (Wait.score client server blank (resume v) go step s tag seen)))) =
  let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
  Commit.emitted client server b k st u blank c offered cap q;
  let native = (Chron.driven k st server c n cap work (N.Drive server offered cap) q).world in
  let v = W.write fmt prior ticks cap key iv in let cell = Some?.v (u.at server) in
  unroll hash key iv fmt prior ticks cap (after #E.local #state #h #alg client server blank b k a remaining u cell offered cap resume) go;
  Wait.exact client server blank b k a remaining native (W.committed b server blank u cell offered cap v)
    (resume v) hash key iv go step s tag seen

let exact (#state #store:Type0) (#h:H.handle) (alg:C.aead_alg) (client server:N.sid) (blank:E.local)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (st:Chron.state E.local)
  (u:N.world E.local{I.agrees (S.pair client server) st.world u}) (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (src:Src.source) (p:W.unsigned) (traffic:C.secret)
  (chain:Atlas.KeySchedule.ServerFlight.chain) (prior:B.bytes) (ticks:pos) (resume:W.result -> I.boundary E.local -> state)
  (hash:Atlas.KeySchedule.ActiveCollisionReport.hash) (go:state -> R.program h) (step:R.handler h store) (s:store)
  (tag:Mac.word -> Mac.word) (seen:list Mac.word) :
  Lemma (requires (let x = c.local in E.synchronized x /\ x.pc == E.Server (K.Tick ticks) /\ Step.enabled p x.conn /\
    x.conn.cs_model.model_config == src.cfg /\ chain == Step.chain #p x.conn /\ Step.traffic #p x.conn == traffic /\
    x.conn.cs_model.model_handshake.hs_transcript == prior /\ x.conn.cs_model.model_record.record_write ==
      Atlas.KeySchedule.Records.traffic_state TLS13.Record.Spec.Handshake alg p traffic))
    (ensures (Some? (u.at server) /\ (let n = min offered (B.length c.pending) in
      let q = E.server_flight_write src p c.local n cap in
      let native = (Chron.driven k st server c n cap (min b.per_drive u.work_left) (N.Drive server offered cap) q).world in
      let fmt = W.formatter p alg chain in let key = Traffic.native alg traffic Traffic.RecordKey in let iv = Traffic.native alg traffic Traffic.RecordIV in
      let v = W.write fmt prior ticks cap key iv in
      let wait = after #E.local #state #h #alg client server blank b k a remaining u (Some?.v (u.at server)) offered cap resume in
      let code = route hash key iv fmt prior ticks cap wait go in
      R.run code step s tag seen == G.expect (I.until (S.pair client server) b k a remaining native)
        (Wait.score client server blank (resume v) go step s tag seen)))) =
  let n = min offered (B.length c.pending) in
  let q = E.server_flight_write src p c.local n cap in
  W.exact src p alg traffic chain c.local ticks n cap;
  let key = Traffic.native alg traffic Traffic.RecordKey in let iv = Traffic.native alg traffic Traffic.RecordIV in
  emitted client server blank b k a remaining st u c offered cap (W.formatter p alg chain) prior ticks q resume hash key iv go step s tag seen
