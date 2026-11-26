module Atlas.KeySchedule.ActivePairVerifyResume

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module C = Atlas.KeySchedule.ActiveChronology
module Commit = Atlas.KeySchedule.ActivePairClientCommit
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module I = Atlas.KeySchedule.ActivePairInterleaving
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module Verify = Atlas.KeySchedule.ActivePairControllerVerify
module T = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module Clock = Atlas.KeySchedule.ActiveClientClock
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module G = Atlas.KeySchedule.ActiveGhostScore
module Cr = TLS13.Crypto.Spec
module B = TLS13.Bytes
module CT = TLS13.Impl.Client.Types
module Reach = TLS13.Spec.StateMachine.Reachability
module L = FStar.List.Tot

#set-options "--z3rlimit 10"

let next (#s:Type0) (#h:H.handle) (#alg:Cr.aead_alg) (client server:N.sid) (blank:E.local) (b:N.limits)
  (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (u:N.world E.local) (cell:N.cell E.local)
  (offered:nat) (cap:nat{cap <= u.output_left}) (resume:bool -> I.boundary E.local -> s) (ok:bool) : T.turn h alg s =
  let shadow = Commit.verified b client blank u cell offered cap ok in
  Wait.turn client server blank b k a remaining shadow (Wait.clean (resume ok))

let routed (#s:Type0) (#h:H.handle) (#alg:Cr.aead_alg) (hash:Hash.hash) (key:Cr.aead_key alg)
  (iv:Cr.aead_nonce) (msg:Hash.input) (tag:Mac.word) (wait:bool -> T.turn h alg s) (go:s -> R.program h) =
  T.advance hash key iv (T.Verify msg tag (fun v -> v)) (fun v -> T.advance hash key iv (wait v) go)

let exact (#s #db:Type0) (#h:H.handle) (#alg:Cr.aead_alg) (client server:N.sid) (blank:E.local) (b:N.limits)
  (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (st:C.state E.local)
  (u:N.world E.local{I.agrees (Pair.pair client server) (Mon.erase st.world) u})
  (c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client /\ E.synchronized c.local /\
    Reach.connection_state_consistent c.local.conn})
  (ticks:pos{c.local.pc == E.Client (Clock.Tick ticks)}) (offered:nat) (cap:nat{cap <= st.world.output_left})
  (history:TLS13.Crypto.RandomTrace.trace) (network:B.bytes{TLS13.Impl.Client.local_action_enabled c.local.conn (B.length network) 0 CT.LocalVerifyFinished})
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac})
  (msg:Hash.input{msg == c.local.conn.cs_model.model_handshake.hs_transcript}) (key:Cr.aead_key alg) (iv:Cr.aead_nonce)
  (resume:bool -> I.boundary E.local -> s) (go:s -> R.program h) (handler:R.handler h db) (store:db) (seen:list Mac.word) :
  Lemma (Some? (u.at client) /\
    (let x = c.local in let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
     let q = E.client_finished x history network n cap in let hs = x.conn.cs_model.model_handshake in
     let tag = Some?.v hs.hs_server_finished in let fin = TLS13.Keys.finished_key (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
     let wait = next #s #h #alg client server blank b k a remaining u (Some?.v (u.at client)) offered cap resume in
     let code = routed hash key iv msg tag wait go in
     let native = (C.driven k st client c n cap work (N.Drive client offered cap) q).world in
     let ok = q.outcome = N.Running in
     R.run code handler store (mac fin) seen ==
       (if ok && not (L.mem (hash msg) seen) then 1.0R else
          G.expect (I.until (Pair.pair client server) b k a remaining native)
            (Wait.score client server blank (Wait.clean (resume ok)) go handler store (mac fin) seen)))) =
  let x = c.local in let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
  let q = E.client_finished x history network n cap in let ok = q.outcome = N.Running in
  Commit.frame client server b k st u blank c offered cap q;
  Atlas.KeySchedule.ActiveClientFinishedStep.generates x.conn history network ticks;
  assert (q.outcome == (if ok then N.Running else N.Failure));
  let cell = Some?.v (u.at client) in
  let wait = next #s #h #alg client server blank b k a remaining u cell offered cap resume in
  let hs = x.conn.cs_model.model_handshake in let tag = Some?.v hs.hs_server_finished in
  let fin = TLS13.Keys.finished_key (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let follow v = T.advance hash key iv (wait v) go in
  Verify.exact x network history n cap hash mac msg key iv follow handler store seen;
  assert (R.run (routed hash key iv msg tag wait go) handler store (mac fin) seen ==
    (if ok && not (L.mem (hash msg) seen) then 1.0R else R.run (follow ok) handler store (mac fin) seen));
  if not (ok && not (L.mem (hash msg) seen)) then (
    let native = (C.driven k st client c n cap work (N.Drive client offered cap) q).world in
    Wait.clean_exact client server blank b k a remaining native (Commit.verified b client blank u cell offered cap ok)
      (resume ok) hash key iv go handler store (mac fin) seen)
