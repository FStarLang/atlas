module Atlas.KeySchedule.ActivePairControllerProduction

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActivePairInterleaving
module S = Atlas.KeySchedule.ActivePairFlightSuffix
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module Prod = Atlas.KeySchedule.ActivePairProductionCommit
module Commit = Atlas.KeySchedule.ActivePairInstallCommit
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module SF = Atlas.KeySchedule.ActiveServerFinishedWrite
module C = Atlas.KeySchedule.ActiveChronology
module Src = Atlas.KeySchedule.ActiveAuthBranches
module K = Atlas.KeySchedule.ActiveServerClock
module T = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module M = Atlas.KeySchedule.ActiveMixedFinishedStep
module W = Atlas.KeySchedule.ActiveTrafficWriter
module Mac = Atlas.KeySchedule.ActiveFinished
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Alg = TLS13.Crypto.Spec
module B = TLS13.Bytes
module G = Atlas.KeySchedule.ActiveGhostScore

#set-options "--z3rlimit 10"

let sent (#h:H.handle) (#alg:Alg.aead_alg) (t:Hash.input) (fmt:W.format alg) (cap:nat) : T.turn h alg (Mac.word & B.bytes) =
  T.Send t fmt cap (fun tag prefix -> tag,prefix)

let next (#state:Type0) (#h:H.handle) (#alg:Alg.aead_alg) (client server:N.sid) (blank:E.local)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (u:N.world E.local)
  (cell:N.cell E.local) (offered:nat) (cap:nat{cap <= u.output_left}) (ticks:pos)
  (resume:Mac.word -> B.bytes -> I.boundary E.local -> state) (v:Mac.word & B.bytes) : T.turn h alg state =
  let tag,prefix = v in
  let shadow = Prod.shadow b server blank u cell offered cap ticks prefix in
  Wait.turn client server blank b k a remaining shadow (Wait.clean (resume tag prefix))

let routed (#state:Type0) (#h:H.handle) (#alg:Alg.aead_alg) (t:Hash.input) (fmt:W.format alg)
  (cap:nat) (hash:Hash.hash) (key:Alg.aead_key alg) (iv:Alg.aead_nonce)
  (wait:(Mac.word & B.bytes) -> T.turn h alg state) (go:state -> R.program h) =
  T.advance hash key iv (sent #h t fmt cap) (fun v -> T.advance hash key iv (wait v) go)

let produced (#state #s:Type0) (#h:H.handle) (x:E.local{SF.enabled x.conn})
  (t:Hash.input{t == x.conn.cs_model.model_handshake.hs_transcript}) (fmt:W.format (SF.writer x.conn).alg{W.correct (SF.writer x.conn).alg (SF.writer x.conn).seq fmt})
  (cap:nat) (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac})
  (expand:Tr.expand (SF.writer x.conn).alg{forall sht l. expand sht l == Tr.native (SF.writer x.conn).alg sht l})
  (wait:(Mac.word & B.bytes) -> T.turn h (SF.writer x.conn).alg state) (go:state -> R.program h)
  (step:R.handler h s) (store:s) (seen:list Mac.word) :
  Lemma (let sht = (Some?.v x.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
    let key = expand sht Tr.RecordKey in let iv = expand sht Tr.RecordIV in let tag = mac (expand sht Tr.Finished) in
    R.run (routed t fmt cap hash key iv wait go) step store tag seen ==
      R.run (T.advance hash key iv (wait (SF.tag x.conn,B.take (min cap 58) (SF.wire x.conn))) go) step store tag (hash t::seen)) =
  let sht = (Some?.v x.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let key = expand sht Tr.RecordKey in let iv = expand sht Tr.RecordIV in
  let sub v bs = T.advance hash key iv (wait (v,bs)) go in
  assert (routed t fmt cap hash key iv wait go == M.write hash t fmt cap (fun v bs -> T.advance hash key iv (wait (v,bs)) go) key iv)
    by (FStar.Tactics.norm [delta_only [`%routed;`%T.advance;`%sent;`%M.write]; iota; zeta]; FStar.Tactics.trefl ());
  M.server step store x.conn hash mac fmt expand cap sub seen

let exact (#state #s:Type0) (#h:H.handle) (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local)
  (a:N.strategy) (remaining:nat) (st:C.state E.local) (u:N.world E.local{I.agrees (S.pair client server) (Mon.erase st.world) u})
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server /\ SF.enabled c.local.conn})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (ticks:pos) (src:Src.source)
  (t:Hash.input{t == c.local.conn.cs_model.model_handshake.hs_transcript})
  (fmt:W.format (SF.writer c.local.conn).alg{W.correct (SF.writer c.local.conn).alg (SF.writer c.local.conn).seq fmt})
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac})
  (expand:Tr.expand (SF.writer c.local.conn).alg{forall sht l. expand sht l == Tr.native (SF.writer c.local.conn).alg sht l})
  (resume:Mac.word -> B.bytes -> I.boundary E.local -> state) (go:state -> R.program h)
  (step:R.handler h s) (store:s) (seen:list Mac.word) :
  Lemma (requires c.local.pc == E.Server (K.Tick ticks) /\ E.synchronized c.local /\ c.local.conn.cs_model.model_config == src.cfg)
    (ensures (Some? (u.at server) /\ (let x = c.local in let n = min offered (B.length c.pending) in
      let q = E.server_finished_write src x n cap in let work = min b.per_drive u.work_left in
      let native = (C.driven k st server c n cap work (N.Drive server offered cap) q).world in
      let sht = (Some?.v x.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
      let key = expand sht Tr.RecordKey in let iv = expand sht Tr.RecordIV in let tag = mac (expand sht Tr.Finished) in
      let wait = next #state #h #(SF.writer x.conn).alg client server blank b k a remaining u (Some?.v (u.at server)) offered cap ticks resume in
      R.run (routed t fmt cap hash key iv wait go) step store tag seen ==
        G.expect (I.until (S.pair client server) b k a remaining native)
          (Wait.score client server blank (Wait.clean (resume (SF.tag x.conn) q.emitted)) go step store tag (hash t::seen))))) =
  Prod.production client server b k st u blank c offered cap ticks src;
  let x = c.local in let n = min offered (B.length c.pending) in let q = E.server_finished_write src x n cap in
  let native = (C.driven k st server c n cap (min b.per_drive u.work_left) (N.Drive server offered cap) q).world in
  let cell = Some?.v (u.at server) in let wait = next #state #h #(SF.writer x.conn).alg client server blank b k a remaining u cell offered cap ticks resume in
  let prefix = B.take (min cap 58) (SF.wire x.conn) in let erased = Prod.shadow b server blank u cell offered cap ticks prefix in
  let sht = (Some?.v x.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let key = expand sht Tr.RecordKey in let iv = expand sht Tr.RecordIV in let tag = mac (expand sht Tr.Finished) in
  produced x t fmt cap hash mac expand wait go step store seen;
  Wait.clean_exact client server blank b k a remaining native erased (resume (SF.tag x.conn) prefix) hash key iv go step store tag (hash t::seen)
