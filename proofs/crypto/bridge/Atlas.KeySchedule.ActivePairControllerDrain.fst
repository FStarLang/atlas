module Atlas.KeySchedule.ActivePairControllerDrain

open FStar.Real
module T = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module Rx = Atlas.KeySchedule.ActiveReceiveRouter
module A = Atlas.KeySchedule.ActiveReceiveCheck
module G = Atlas.KeySchedule.ActiveFragment
module W = Atlas.KeySchedule.ActiveWaitingFinished
module D = Atlas.KeySchedule.ActiveReceiveDrive
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Drain = Atlas.KeySchedule.ActiveClientDrain
module Clock = Atlas.KeySchedule.ActiveClientClock
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module CI = Atlas.KeySchedule.ClientInput
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module M = TLS13.Messages
module DR = TLS13.Impl.Client.DrainReplay
module Reach = TLS13.Spec.StateMachine.Reachability
module L = FStar.List.Tot

#set-options "--z3rlimit 10"

let turn (#h:H.handle) (#alg:C.aead_alg) (t:Hash.input) (meta:CI.metadata) (seq:nat) (b:G.buffer) (p:G.parser) :
  T.turn h alg G.attempt = T.Drain t meta seq b p (fun r -> r)

let wins (#h:H.handle) (#alg:C.aead_alg) (#s:Type0) (hash:Hash.hash) (t:Hash.input) (meta:CI.metadata)
  (seq:nat) (b:G.buffer) (p:G.parser) (tag:Mac.word) (n:nat) (go:G.attempt -> R.program h)
  (handler:R.handler h s) (store:s) (mac:Mac.mac) (fin:Mac.word) (seen:list Mac.word)
  (key:C.aead_key alg) (iv:C.aead_nonce) :
  Lemma (requires A.eval (A.drain p meta seq (B.length t) b) (A.verified mac fin (hash t)) == G.Deliver (M.Finished tag) n /\
      not (L.mem (hash t) seen))
    (ensures R.run (T.advance hash key iv (turn #h #alg t meta seq b p) go) handler store (mac fin) seen == 1.0R) =
  assert (T.advance hash key iv (turn #h #alg t meta seq b p) go ==
    Rx.issue hash t (A.drain p meta seq (B.length t) b) (fun r -> go r))
    by (FStar.Tactics.norm [delta_only [`%T.advance;`%turn]; iota; zeta]; FStar.Tactics.trefl ());
  Rx.drain_win hash t p meta seq b tag n (fun r -> go r) handler store mac fin seen

let accepted (#h:H.handle) (#alg:C.aead_alg) (#s:Type0) (x:E.local{E.synchronized x /\ Reach.connection_state_consistent x.conn})
  (ticks:pos{x.pc == E.Client (Clock.Drain ticks)}) (history:TLS13.Crypto.RandomTrace.trace) (av cap:nat)
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) (p:G.parser{G.parses 16640 p})
  (t:Hash.input{t == x.conn.cs_model.model_handshake.hs_transcript}) (go:G.attempt -> R.program h)
  (handler:R.handler h s) (store:s) (seen:list Mac.word) (key:C.aead_key alg) (iv:C.aead_nonce) :
  Lemma (requires (E.client_drain x history av cap).milestones <> [] /\
      Some? x.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic /\ not (L.mem (hash t) seen))
    (ensures (let st = x.conn in let fin = TLS13.Keys.finished_key (Some?.v st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
      let op = turn #h #alg t (CI.structural st) st.cs_model.model_record.record_read.seq (G.project st.cs_model) p in
      R.run (T.advance hash key iv op go) handler store (mac fin) seen == 1.0R)) =
  let st = x.conn in let after = Drain.next st in
  let q = E.client_drain x history av cap in
  Atlas.KeySchedule.ActiveClientSession.first_journal st
    (Atlas.KeySchedule.ActiveTraceProjection.quantum E.project q);
  Drain.first st;
  let fin = TLS13.Keys.finished_key (Some?.v st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
  Drain.generates st history ticks;
  assert (DR.completed st after);
  D.accepts_drain hash mac p st after;
  let test = D.test hash mac st in
  assert (test == A.verified mac fin (hash t));
  eliminate exists tag n. TLS13.Impl.Client.pending_prefix st == Some (M.Finished tag,n) /\
    A.eval (A.pending p st) test == G.Deliver (M.Finished tag) n /\ A.asked (A.pending p st) == Some tag /\
    B.length t + 36 <= TLS13.Impl.ConnectionState.Bounds.max_transcript_len /\
    after.cs_model.model_handshake.hs_transcript == B.append t (TLS13.Wire.Spec.serialize_handshake (M.Finished tag))
  with (wins hash t (CI.structural st) st.cs_model.model_record.record_read.seq (G.project st.cs_model) p tag n go handler store mac fin seen key iv)
