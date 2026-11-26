module Atlas.KeySchedule.ActivePairReadResume

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module C = Atlas.KeySchedule.ActiveChronology
module I = Atlas.KeySchedule.ActivePairInterleaving
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Frame = Atlas.KeySchedule.ActivePairClientCommit
module Commit = Atlas.KeySchedule.ActivePairReadCommit
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module Turn = Atlas.KeySchedule.ActivePairWaitingTurn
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
module D = Atlas.KeySchedule.ActiveReceiveDrive
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module L = FStar.List.Tot
module SZ = FStar.SizeT

#set-options "--z3rlimit 10"

type result = option Commit.opened_reply

let next (#s:Type0) (#h:H.handle) (#alg:Cr.aead_alg) (client server:N.sid) (blank:E.local) (b:N.limits)
  (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (u:N.world E.local) (cell:N.cell E.local)
  (offered:nat) (cap:nat{cap <= u.output_left}) (used:nat{used <= min offered (B.length cell.pending)})
  (ticks:pos) (resume:result -> I.boundary E.local -> s) (v:result) : T.turn h alg s =
  Wait.turn client server blank b k a remaining (Commit.shadow b client blank u cell offered cap used ticks v)
    (Wait.clean (resume v))

let resumed (#s #db:Type0) (#h:H.handle) (#alg:Cr.aead_alg) (client server:N.sid) (blank:E.local) (b:N.limits)
  (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (st:C.state E.local)
  (u:N.world E.local{I.agrees (Pair.pair client server) (Mon.erase st.world) u})
  (c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (ticks:pos) (v:result)
  (q:N.quantum E.local N.Client (min offered (B.length c.pending)) cap)
  (hash:Hash.hash) (key:Cr.aead_key alg) (iv:Cr.aead_nonce)
  (resume:result -> I.boundary E.local -> s) (go:s -> R.program h) (handler:R.handler h db)
  (store:db) (tag:Mac.word -> Mac.word) (seen:list Mac.word) :
  Lemma (requires q.emitted == B.empty /\ q.draws == [] /\ K.public_status (Commit.clock ticks v) == q.outcome)
    (ensures (Some? (u.at client) /\ (Some?.v (u.at client)).pending == c.pending /\
      (let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
       let native = (C.driven k st client c n cap work (N.Drive client offered cap) q).world in
       let wait = next #s #h #alg client server blank b k a remaining u (Some?.v (u.at client)) offered cap q.consumed ticks resume v in
       R.run (T.advance hash key iv wait go) handler store tag seen ==
       GhostScore.expect (I.until (Pair.pair client server) b k a remaining native)
         (Wait.score client server blank (Wait.clean (resume v)) go handler store tag seen)))) =
  Frame.frame client server b k st u blank c offered cap q;
  let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
  let native = (C.driven k st client c n cap work (N.Drive client offered cap) q).world in
  let shadow = Commit.shadow b client blank u (Some?.v (u.at client)) offered cap q.consumed ticks v in
  Wait.clean_exact client server blank b k a remaining native shadow (resume v) hash key iv go handler store tag seen

let follow (#s:Type0) (#h:H.handle) (#alg:Cr.aead_alg) (hash:Hash.hash) (key:Cr.aead_key alg) (iv:Cr.aead_nonce)
  (wait:result -> T.turn h alg s) (go:s -> R.program h) (v:Commit.opened_reply) =
  T.advance hash key iv (wait (Some v)) go

let route (#s:Type0) (#h:H.handle) (#alg:Cr.aead_alg) (hash:Hash.hash) (key:Cr.aead_key alg) (iv:Cr.aead_nonce)
  (msg:Hash.input) (m:CI.metadata{m.control == W.waiting}) (seq:nat) (buf:G.buffer) (p:G.parser)
  (left:nat) (bytes:TLS.Types.bytes) (op:S.operation alg (option Rd.opened)) (wait:result -> T.turn h alg s) (go:s -> R.program h) =
  if left = 0 then T.advance hash key iv (wait None) go else
    T.advance hash key iv (Turn.opened m seq (B.length msg) buf bytes op)
      (Turn.follow hash key iv msg m seq buf p (follow hash key iv wait go))

let observed (left:nat) (m:CI.metadata{m.control == W.waiting}) (seq len:nat) (buf:G.buffer) (p:G.parser)
  (open_:Rd.opener) (bytes:TLS.Types.bytes) (test:Mac.word -> bool) : result =
  if left = 0 then None else Some (Turn.observation m seq len buf p (Turn.decision m seq len buf open_ bytes) test)

let conclusive (#s #db:Type0) (#h:H.handle) (cs:CS.connection_state{cs.cs_model.model_control == W.waiting /\
    TLS13.Spec.StateMachine.Reachability.connection_state_consistent cs /\ cs.cs_model.model_config.config_role == CS.ClientEndpoint /\
    cs.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake}) (#n #cap:nat)
  (q:N.quantum E.local N.Client n cap) (ticks:pos) (used:nat) (msg:Hash.input{msg == cs.cs_model.model_handshake.hs_transcript})
  (wire:B.bytes{B.length wire <= Ingress.capacity}) (left:pos) (hash:Hash.hash{Hash.realizes hash})
  (mac:Mac.mac{Mac.realizes mac}) (p:G.parser{G.parses 16640 p}) (go:s -> R.program h)
  (handler:R.handler h db) (store:db) (seen:list Mac.word)
  (wait:result -> T.turn h cs.cs_model.model_record.record_read.alg s) (resp:CT.client_buffer_response) :
  Lemma (requires (let hs = cs.cs_model.model_handshake in let rd = cs.cs_model.model_record.record_read in
    Some? hs.hs_keys.ks_server_handshake_traffic /\ (let keys = Tr.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
      Turn.receipt cs q ticks used msg wire hash mac p (follow hash (keys Tr.RecordKey) (keys Tr.RecordIV) wait go) handler store seen resp)))
    (ensures (let hs = cs.cs_model.model_handshake in let rd = cs.cs_model.model_record.record_read in
      Some? hs.hs_keys.ks_server_handshake_traffic /\ (let keys = Tr.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
      let key,iv,fin = keys Tr.RecordKey,keys Tr.RecordIV,keys Tr.Finished in let op = S.open_record rd.alg rd.seq Ingress.capacity in
      let m = CI.structural cs in let buf = G.project cs.cs_model in let bytes = Enc.from_bytes wire in
      let v = observed left m rd.seq (B.length msg) buf p (op key iv) bytes (D.test hash mac cs) in
      q.consumed == used /\ q.local'.pc == E.Client (Commit.clock ticks v) /\ q.local'.ahead == Commit.pending wire v /\
      (Commit.fresh v (hash msg) seen <==> q.local'.conn.cs_model.model_control == W.accepted /\ not (L.mem (hash msg) seen)) /\
      (let value = R.run (route hash key iv msg m rd.seq buf p left bytes op wait go) handler store (mac fin) seen in
       if Commit.fresh v (hash msg) seen then value == 1.0R else value == R.run (T.advance hash key iv (wait v) go) handler store (mac fin) seen)))) =
  let hs = cs.cs_model.model_handshake in let rd = cs.cs_model.model_record.record_read in
  let keys = Tr.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let key,iv = keys Tr.RecordKey,keys Tr.RecordIV in let cont = follow hash key iv wait go in
  Turn.recorded cs q.local'.conn msg Ingress.capacity wire resp hash mac p cont handler store seen ticks;
  let m = CI.structural cs in let buf = G.project cs.cs_model in let bytes = Enc.from_bytes wire in
  let op = S.open_record rd.alg rd.seq Ingress.capacity in
  let how = Turn.decision m rd.seq (B.length msg) buf (op key iv) bytes in
  let r,attempt,tag = Atlas.KeySchedule.ActiveReceiveCheck.eval (W.decide p m rd.seq (B.length msg) buf how) (D.test hash mac cs) in
  match tag with | None | Some _ -> ()

let exact (#s #db:Type0) (#h:H.handle) (client server:N.sid) (blank:E.local) (b:N.limits)
  (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (st:C.state E.local)
  (u:N.world E.local{I.agrees (Pair.pair client server) (Mon.erase st.world) u})
  (c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client /\ E.reads c.local /\
    c.local.conn.cs_model.model_control == W.waiting /\ c.local.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\
    c.local.conn.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake})
  (ticks:pos{c.local.pc == E.Client (K.Read ticks)}) (offered:nat) (cap:nat{cap <= st.world.output_left})
  (history:TLS13.Crypto.RandomTrace.trace) (width:nat -> nat) (server_fuel:SZ.t{SZ.v server_fuel > 0}) (net app:B.bytes)
  (msg:Hash.input{msg == c.local.conn.cs_model.model_handshake.hs_transcript}) (p:G.parser{G.parses 16640 p})
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac})
  (resume:result -> I.boundary E.local -> s) (go:s -> R.program h) (handler:R.handler h db) (store:db) (seen:list Mac.word) :
  Lemma (let x = c.local in let cs = x.conn in let rd = cs.cs_model.model_record.record_read in let hs = cs.cs_model.model_handshake in
    Some? (u.at client) /\ (Some?.v (u.at client)).pending == c.pending /\ Some? hs.hs_keys.ks_server_handshake_traffic /\
    (let n = min offered (B.length c.pending) in let input = B.take n c.pending in let work = min b.per_drive u.work_left in
     let q = E.read x history input cap width server_fuel net app in
     let native = (C.driven k st client c n cap work (N.Drive client offered cap) q).world in
     let f = F.receive input x.physical x.ahead Ingress.capacity ticks width in let bytes = Enc.from_bytes f.buffered in
     let keys = Tr.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
     let key,iv,fin = keys Tr.RecordKey,keys Tr.RecordIV,keys Tr.Finished in let op = S.open_record rd.alg rd.seq Ingress.capacity in
     let m = CI.structural cs in let buf = G.project cs.cs_model in
     let v = observed f.left m rd.seq (B.length msg) buf p (op key iv) bytes (D.test hash mac cs) in
     let wait = next #s #h #rd.alg client server blank b k a remaining u (Some?.v (u.at client)) offered cap f.used ticks resume in
     let code = route hash key iv msg m rd.seq buf p f.left bytes op wait go in
     q.consumed == f.used /\ q.outcome == K.public_status (Commit.clock ticks v) /\ q.local'.ahead == Commit.pending f.buffered v /\
     R.run code handler store (mac fin) seen == (if Commit.fresh v (hash msg) seen then 1.0R else
       GhostScore.expect (I.until (Pair.pair client server) b k a remaining native)
         (Wait.score client server blank (Wait.clean (resume v)) go handler store (mac fin) seen)))) =
  let x = c.local in let cs = x.conn in let rd = cs.cs_model.model_record.record_read in let hs = cs.cs_model.model_handshake in
  let n = min offered (B.length c.pending) in let input = B.take n c.pending in
  let q = E.read x history input cap width server_fuel net app in
  Frame.frame client server b k st u blank c offered cap q;
  S.client_reader cs;
  let keys = Tr.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let key,iv,fin = keys Tr.RecordKey,keys Tr.RecordIV,keys Tr.Finished in let op = S.open_record rd.alg rd.seq Ingress.capacity in
  let f = F.receive input x.physical x.ahead Ingress.capacity ticks width in let bytes = Enc.from_bytes f.buffered in
  let m = CI.structural cs in let buf = G.project cs.cs_model in
  let v = observed f.left m rd.seq (B.length msg) buf p (op key iv) bytes (D.test hash mac cs) in
  let cell = Some?.v (u.at client) in
  let wait = next #s #h #rd.alg client server blank b k a remaining u cell offered cap f.used ticks resume in
  let cont = follow hash key iv wait go in
  Turn.endpoint x ticks history input cap width server_fuel net app msg hash mac p cont handler store seen;
  if f.left = 0 then (
    Commit.exhausted ticks;
    resumed client server blank b k a remaining st u c offered cap ticks None q hash key iv resume go handler store (mac fin) seen)
  else (
    let after = q.local'.conn in
    eliminate exists resp. Turn.receipt cs q ticks f.used msg f.buffered hash mac p cont handler store seen resp with (
        conclusive cs q ticks f.used msg f.buffered f.left hash mac p go handler store seen wait resp;
        assert (q.outcome == E.status q.local'.pc);
        let code = route hash key iv msg m rd.seq buf p f.left bytes op wait go in
        let actual = R.run code handler store (mac fin) seen in
        if Commit.fresh v (hash msg) seen then assert (actual == 1.0R)
        else (
          assert (actual == R.run (T.advance hash key iv (wait v) go) handler store (mac fin) seen);
          resumed client server blank b k a remaining st u c offered cap ticks v q hash key iv resume go handler store (mac fin) seen;
          let work = min b.per_drive u.work_left in
          let native = (C.driven k st client c n cap work (N.Drive client offered cap) q).world in
          assert (actual == GhostScore.expect (I.until (Pair.pair client server) b k a remaining native)
            (Wait.score client server blank (Wait.clean (resume v)) go handler store (mac fin) seen)))))
