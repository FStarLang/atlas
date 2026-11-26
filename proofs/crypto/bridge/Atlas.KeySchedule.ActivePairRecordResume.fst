module Atlas.KeySchedule.ActivePairRecordResume

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module C = Atlas.KeySchedule.ActiveChronology
module I = Atlas.KeySchedule.ActivePairInterleaving
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Frame = Atlas.KeySchedule.ActivePairClientCommit
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module Op = Atlas.KeySchedule.ActivePairRecordTurn
module State = Atlas.KeySchedule.ActivePairReceiveState
module W = Atlas.KeySchedule.ActiveWaitingFinished
module T = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module Cr = TLS13.Crypto.Spec
module B = TLS13.Bytes
module K = Atlas.KeySchedule.ActiveClientClock
module G = Atlas.KeySchedule.ActiveFragment
module CI = Atlas.KeySchedule.ClientInput
module S = Atlas.KeySchedule.ActiveSiblingRecords
module Rd = Atlas.KeySchedule.ActiveClientRecord
module GhostScore = Atlas.KeySchedule.ActiveGhostScore
module F = Atlas.KeySchedule.ActiveReadSchedule
module Ingress = Atlas.KeySchedule.ActiveClientIngress
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module Enc = Atlas.KeySchedule.Encoding
module D = Atlas.KeySchedule.ActiveDirect
module Stage = Atlas.KeySchedule.ActiveReceiveStage
module CS = TLS13.Spec.StateMachine
module SZ = FStar.SizeT

#set-options "--z3rlimit 10"

let next (#s:Type0) (#h:H.handle) (#alg:Cr.aead_alg) (client server:N.sid) (blank:E.local) (b:N.limits)
  (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (u:N.world E.local) (cell:N.cell E.local)
  (offered:nat) (cap:nat{cap <= u.output_left}) (used:nat{used <= min offered (B.length cell.pending)})
  (ticks:nat) (p:G.parser) (pre:State.projection) (resume:option Op.result -> I.boundary E.local -> s) (v:option Op.result) : T.turn h alg s =
  let status = K.public_status (State.clock ticks p pre v) in
  let shadow = Frame.commit b client blank u cell offered cap used status in
  Wait.turn client server blank b k a remaining shadow (Wait.clean (resume v))

let follow (#s:Type0) (#h:H.handle) (#alg:Cr.aead_alg) (hash:Hash.hash) (key:Cr.aead_key alg) (iv:Cr.aead_nonce)
  (wait:option Op.result -> T.turn h alg s) (go:s -> R.program h) (v:option Op.result) =
  T.advance hash key iv (wait v) go

let exact (#s #db:Type0) (#h:H.handle) (client server:N.sid) (blank:E.local) (b:N.limits)
  (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (st:C.state E.local)
  (u:N.world E.local{I.agrees (Pair.pair client server) (Mon.erase st.world) u})
  (c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client /\ E.reads c.local /\
    c.local.conn.cs_model.model_control <> W.waiting /\ c.local.conn.cs_model.model_control <> CS.ControlHandshaking CS.HsClientHelloSent /\
    c.local.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\ c.local.conn.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake})
  (ticks:pos{c.local.pc == E.Client (K.Read ticks)}) (offered:nat) (cap:nat{cap <= st.world.output_left})
  (history:TLS13.Crypto.RandomTrace.trace) (width:nat -> nat) (server_fuel:SZ.t{SZ.v server_fuel > 0}) (net app:B.bytes)
  (p:G.parser{G.parses 16640 p}) (hash:Hash.hash)
  (resume:option Op.result -> I.boundary E.local -> s) (go:s -> R.program h) (handler:R.handler h db)
  (store:db) (tag:Mac.word -> Mac.word) (seen:list Mac.word) :
  Lemma (let x = c.local in let cs = x.conn in let rd = cs.cs_model.model_record.record_read in let hs = cs.cs_model.model_handshake in
    Some? (u.at client) /\ (Some?.v (u.at client)).pending == c.pending /\ Some? hs.hs_keys.ks_server_handshake_traffic /\
    (let n = min offered (B.length c.pending) in let input = B.take n c.pending in let work = min b.per_drive u.work_left in
     let q = E.read x history input cap width server_fuel net app in
     let native = (C.driven k st client c n cap work (N.Drive client offered cap) q).world in
     let f = F.receive input x.physical x.ahead Ingress.capacity ticks width in let bytes = Enc.from_bytes f.buffered in
     let keys = Tr.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
     let key,iv = keys Tr.RecordKey,keys Tr.RecordIV in let op = S.open_record rd.alg rd.seq Ingress.capacity in
     let pre = State.view cs in let how = Rd.choose (op key iv) (Stage.structural_gate cs) pre.meta rd.seq pre.buf bytes in
     let reply = Rd.outcome pre.meta (Stage.structural_gate cs) State.no_hello how in
     let v = if f.left = 0 then None else Some (how,reply) in
     let wait = next #s #h #rd.alg client server blank b k a remaining u (Some?.v (u.at client)) offered cap f.used (ticks-1) p pre resume in
     let code = T.advance hash key iv (Op.scheduled pre.meta rd.seq (B.length pre.transcript) pre.buf State.no_hello f.left bytes op)
       (follow hash key iv wait go) in
     q.milestones == [] /\ R.run code handler store tag seen ==
       GhostScore.expect (I.until (Pair.pair client server) b k a remaining native)
         (Wait.score client server blank (Wait.clean (resume v)) go handler store tag seen))) =
  let x = c.local in let cs = x.conn in let rd = cs.cs_model.model_record.record_read in let hs = cs.cs_model.model_handshake in
  let n = min offered (B.length c.pending) in let input = B.take n c.pending in let work = min b.per_drive u.work_left in
  let q = E.read x history input cap width server_fuel net app in
  Frame.frame client server b k st u blank c offered cap q;
  S.client_reader cs;
  let keys = Tr.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let key,iv = keys Tr.RecordKey,keys Tr.RecordIV in let op = S.open_record rd.alg rd.seq Ingress.capacity in
  let f = F.receive input x.physical x.ahead Ingress.capacity ticks width in let bytes = Enc.from_bytes f.buffered in
  let pre = State.view cs in let how = Rd.choose (op key iv) (Stage.structural_gate cs) pre.meta rd.seq pre.buf bytes in
  let reply = Rd.outcome pre.meta (Stage.structural_gate cs) (D.hello cs) how in
  let v = if f.left = 0 then None else Some (how,reply) in
  let cell = Some?.v (u.at client) in let wait = next #s #h #rd.alg client server blank b k a remaining u cell offered cap f.used (ticks-1) p pre resume in
  let cont = follow hash key iv wait go in
  State.post_hello cs how;
  Op.unfold_scheduled hash key iv pre.meta rd.seq (B.length pre.transcript) pre.buf State.no_hello f.left bytes op cont;
  Op.replay x ticks history input cap width server_fuel net app hash p cont;
  assert (q.consumed == f.used /\ q.outcome == K.public_status (State.clock (ticks-1) p pre v));
  let native = (C.driven k st client c n cap work (N.Drive client offered cap) q).world in
  let shadow = Frame.commit b client blank u cell offered cap f.used (K.public_status (State.clock (ticks-1) p pre v)) in
  Wait.clean_exact client server blank b k a remaining native shadow (resume v) hash key iv go handler store tag seen
