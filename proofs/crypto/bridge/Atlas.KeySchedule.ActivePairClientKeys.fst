module Atlas.KeySchedule.ActivePairClientKeys

module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveClientClock
module DH = Atlas.KeySchedule.ActiveClientDHStep
module X = Atlas.KeySchedule.X25519
module D = Atlas.KeySchedule.DH
module H = Atlas.KeySchedule.ActivePairHandshakeKeys
module S = Atlas.KeySchedule.ActivePairServerInstall
module P = Atlas.KeySchedule.ClientInstallationPrefix
module I = Atlas.KeySchedule.ActiveClientInstallStep
module CS = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module RT = TLS13.Crypto.RandomTrace
module R = TLS13.Spec.StateMachine.Reachability
module Enc = Atlas.KeySchedule.Encoding
module Plan = Atlas.KeySchedule.NoPSKExecution
module Mat = Atlas.KeySchedule.Derivations
module CK = TLS13.Keys
module Client = TLS13.Impl.Client

#set-options "--z3rlimit 10"

let material (st:CS.connection_state{P.pending st}) (dir:CS.traffic_direction) =
  (P.handshake_install st dir).CS.install_material.traffic_secret

let derive (f:X.functions{X.realizes f}) (ticks:pos)
  (ep:E.local{E.synchronized ep /\ R.connection_state_consistent ep.conn /\ DH.enabled ep.conn /\ ep.pc == E.Client (K.Tick ticks)})
  (x y:C.x25519_private) (raw:B.bytes) (h:RT.trace) (net:B.bytes) (av cap:nat) :
  Lemma (requires (let hs = ep.conn.cs_model.model_handshake in hs.hs_transcript == raw /\
    (Some?.v hs.hs_start).start_client_key_share_private == Some x /\
    CS.server_hello_kex (Some?.v hs.hs_server_hello) == Some (|C.KexX25519,f.public y|)))
    (ensures (let q = E.client_dh f ep h net av cap in
      q.local'.pc == E.Client (K.Drain ticks) /\ q.outcome == N.Running /\ P.pending q.local'.conn /\
      q.local'.conn.cs_model.model_handshake.hs_transcript == raw /\ Some? (f.shared x (f.public y)) /\
      (let t = Enc.from_bytes raw in let r = Plan.make_nodes (D.encode (f.public x)) (D.encode (f.public y)) t t in
       let kc,ks = H.answers r (Mat.atlas (Some?.v (f.shared x (f.public y))) raw raw) in
       material q.local'.conn CS.TrafficWrite == S.decode kc /\ material q.local'.conn CS.TrafficRead == S.decode ks))) =
  X.accepts f x y;
  let ss = Some?.v (f.shared x (f.public y)) in
  assert (DH.shared f ep.conn == Some ss);
  Atlas.KeySchedule.ClientDerivationPrefix.derived ep.conn ss;
  let base = CK.handshake_secret (CK.early_secret B.empty) ss in
  Enc.decode_encode (CK.client_handshake_traffic_secret base (C.sha256 raw));
  Enc.decode_encode (CK.server_handshake_traffic_secret base (C.sha256 raw))

let direction (phase:nat{phase < 2}) = if phase = 0 then CS.TrafficWrite else CS.TrafficRead

let install (origin:CS.connection_state{P.pending origin}) (phase:nat{phase < 2}) (ticks:pos)
  (ep:E.local{ep.conn == P.state origin phase /\ E.synchronized ep /\ R.connection_state_consistent ep.conn /\
    ep.pc == E.Client (K.Tick ticks)}) (h:RT.trace) (net:B.bytes) (av cap:nat) :
  Lemma (Client.local_action_enabled ep.conn (B.length net) 0 (I.kind CS.TrafficHandshake (direction phase)) /\
    (let q = E.client_install ep CS.TrafficHandshake (direction phase) h net av cap in
     q.local'.pc == E.Client (K.Drain ticks) /\ q.local'.conn == P.state origin (phase+1) /\
     q.outcome == N.Running /\
     (let alg = CS.negotiated_aead_alg origin.cs_model.model_handshake in
      q.local'.conn.cs_model.model_record.record_write == S.record alg (material origin CS.TrafficWrite) /\
      (phase = 1 ==> q.local'.conn.cs_model.model_record.record_read == S.record alg (material origin CS.TrafficRead))))) =
  P.phase_ready origin phase (B.length net);
  (if phase = 0 then assert (P.next_kind phase == I.kind CS.TrafficHandshake CS.TrafficWrite)
   else assert (P.next_kind phase == I.kind CS.TrafficHandshake CS.TrafficRead));
  let dir = direction phase in
  I.generates ep.conn CS.TrafficHandshake dir h net ticks;
  P.selected origin phase (I.step ep.conn CS.TrafficHandshake dir h net);
  if phase = 1 then P.completed_keys origin else reveal_opaque (`%P.state) P.state
