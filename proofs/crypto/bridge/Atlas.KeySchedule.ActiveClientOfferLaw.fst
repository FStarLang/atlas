module Atlas.KeySchedule.ActiveClientOfferLaw

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveClientClock
module DS = TLS13.Impl.Client.Driver.State
module S = TLS13.Spec.StateMachine
module M = TLS13.Impl.ConnectionState.Model
module Reach = TLS13.Spec.StateMachine.Reachability
module LH = TLS13.Impl.ConnectionState.LocalHandshake
module Bounds = TLS13.Impl.ConnectionState.Bounds
module Client = TLS13.Impl.Client
module CT = TLS13.Impl.Client.Types
module RT = TLS13.Crypto.RandomTrace
module Msg = TLS13.Messages
module W = TLS13.Wire.Spec
module B = TLS13.Bytes
module CL = TLS13.ConnectionLog
module Ser = Atlas.KeySchedule.HelloSerializer
module Sample = Atlas.KeySchedule.ClientHelloSampling
module Hello = Atlas.KeySchedule.ClientHello
module Prod = Atlas.KeySchedule.ClientHelloProduction
module Payload = Atlas.KeySchedule.ClientHelloTranscript
module Enc = Atlas.KeySchedule.Encoding
module Write = Atlas.KeySchedule.ActiveClientHelloWrite
module Drain = Atlas.KeySchedule.ActiveClientDrain
module Probe = Atlas.KeySchedule.ActiveClientProbe
module D = SSProve.Distribution
module L = FStar.List.Tot
module SZ = FStar.SizeT

type serializer (cfg:S.connection_config) = f:Ser.client_serializer{Ser.client_agrees cfg f}

let bytes (cfg:S.connection_config{Sample.metadata_ready cfg}) (f:serializer cfg)
  (s:S.handshake_start{s.start_server_name == cfg.config_server_name /\ s.start_cipher_suites == cfg.config_cipher_suites /\
    s.start_signature_schemes == cfg.config_signature_schemes /\ s.start_client_hybrid_private == None /\ s.start_client_hybrid_public == S.start_hybrid_absent}) :
  p:(B.bytes & B.bytes){fst p == W.serialize_handshake (Msg.ClientHello (M.client_hello_of_start s)) /\ snd p == Prod.packet s} =
  let i = Sample.public_inputs cfg s.start_client_random s.start_client_p256_public in assert (Ser.client_canonical cfg i);
  assert (Ser.client_realizes f i s.start_client_key_share_public); assert (i == Hello.of_start s);
  Hello.actual s;
  W.lemma_serialize_tls_message_handshake (Msg.ClientHello (M.client_hello_of_start s));
  let packet = f i s.start_client_key_share_public in assert (packet == Enc.from_bytes (Prod.packet s));
  Payload.packet s; Enc.bytes_inverse (Prod.packet s); Enc.bytes_inverse (W.serialize_handshake (Msg.ClientHello (M.client_hello_of_start s)));
  Enc.to_bytes (Payload.payload packet),Enc.to_bytes packet

let sent (st:S.connection_state) (ch:TLS13.Wire.Generated.ClientHello.clientHello)
  (body:B.bytes{body == W.serialize_handshake (Msg.ClientHello ch)}) (wire:B.bytes) :
  out:S.connection_state{out == M.sent_client_hello_state st ch wire} =
  let m = st.cs_model in let h = m.model_handshake in
  let hs = {h with S.hs_client_hello=Some ch;hs_buffers={h.hs_buffers with S.hb_client_hello_bytes=body};
    hs_transcript=B.append h.hs_transcript body} in
  {S.cs_model=S.with_handshake_stage m hs S.HsClientHelloSent;
   cs_event_log=st.cs_event_log @ [S.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=Msg.TlsHandshake (Msg.ClientHello ch)}];
   cs_wire_log={CL.raw_sent=B.append st.cs_wire_log.raw_sent wire;raw_received=B.append st.cs_wire_log.raw_received B.empty}}

let selected (cfg:S.connection_config) (net:nat) (ep:E.local) =
  let m = ep.conn.cs_model in let h = m.model_handshake in
  (match ep.pc with | E.Client (K.Tick _) -> true | _ -> false) && cfg = m.model_config && cfg.config_role = S.ClientEndpoint &&
  m.model_control = S.ControlHandshaking S.HsStarted && None? h.hs_client_hello && net >= 1766 &&
  B.length h.hs_transcript <= Bounds.max_transcript_len - Bounds.max_client_hello_len &&
  (match h.hs_start with | None -> false | Some s -> s.start_server_name = cfg.config_server_name &&
    s.start_cipher_suites = cfg.config_cipher_suites && s.start_signature_schemes = cfg.config_signature_schemes &&
    None? s.start_client_hybrid_private && s.start_client_hybrid_public = S.start_hybrid_absent)

let offer (cfg:S.connection_config) (f:serializer cfg) (net:nat) (ep:E.local{selected cfg net ep}) (av cap:nat) :
  N.quantum E.local N.Client av cap =
  let E.Client (K.Tick ticks) = ep.pc in let Some s = ep.conn.cs_model.model_handshake.hs_start in
  let after,wire,ok = if Sample.metadata_ready cfg then
    let body,wire = bytes cfg f s in sent ep.conn (M.client_hello_of_start s) body wire,wire,true
    else M.local_fail_state ep.conn M.tls_unexpected_message_error,B.empty,false in
  let pc = if ok && B.length wire <= cap then K.Drain ticks else K.Stop DS.DriverWorkflowStepFailed in
  E.retain ep #av #cap (pc,{N.local'=after;attempts=[];consumed=0;emitted=B.take (min cap (B.length wire)) wire;
    draws=[];milestones=[];outcome=K.public_status pc})

let native (cfg:S.connection_config) (f:serializer cfg) (net:SZ.t) (ep:E.local{selected cfg (SZ.v net) ep /\
  E.synchronized ep /\ Reach.connection_state_consistent ep.conn}) (h:RT.trace) (av cap:nat) :
  Lemma (Client.local_action_enabled ep.conn (SZ.v net) 0 CT.LocalSendClientHello /\
    offer cfg f (SZ.v net) ep av cap == E.client_hello ep h net av cap) =
  let Some s = ep.conn.cs_model.model_handshake.hs_start in
  assert (LH.client_hello_ready ep.conn (SZ.v net) <==> Sample.metadata_ready cfg);
  let E.Client (K.Tick ticks) = ep.pc in let pc,q = Write.issue ep.conn (SZ.v net) ticks av cap in
  let z = offer cfg f (SZ.v net) ep av cap in
  if Sample.metadata_ready cfg then (
    let body,wire = bytes cfg f s in assert (q.local' == sent ep.conn (M.client_hello_of_start s) body wire);
    if B.length wire <= cap then () else ())
  else ()

let quiet_drain (ep:E.local) =
  let b = ep.conn.cs_model.model_handshake.hs_buffers in
  (match ep.pc with | E.Client (K.Drain _) -> true | _ -> false) &&
  (b.hb_encrypted_server_handshake_parsed >= B.length b.hb_encrypted_server_handshake_bytes ||
    (match ep.conn.cs_model.model_control with | S.ControlHandshaking S.HsStarted | S.ControlHandshaking S.HsClientHelloSent
      | S.ControlHandshaking S.HsServerHelloReceived -> true | _ -> false))

let drained (ep:E.local{quiet_drain ep}) (av cap:nat) : N.quantum E.local N.Client av cap =
  let E.Client (K.Drain fuel) = ep.pc in let pc = K.boundary (fuel-1) ep.conn in
  E.retain ep #av #cap (pc,{N.local'=ep.conn;consumed=0;emitted=B.empty;attempts=[];draws=[];milestones=[];outcome=K.public_status pc})

let drain_exact (ep:E.local{quiet_drain ep /\ E.synchronized ep /\ Reach.connection_state_consistent ep.conn})
  (h:RT.trace) (av cap:nat) : Lemma (drained ep av cap == E.client_drain ep h av cap) =
  let E.Client (K.Drain fuel) = ep.pc in
  (match Client.pending_prefix ep.conn with | None -> () | Some (m,k) -> assert (~(Client.protected_drain_ready ep.conn m k)));
  assert (Drain.next ep.conn == ep.conn);
  let q = E.client_drain ep h av cap in assert (q.milestones == [])

let idle (net:nat) (ep:E.local) =
  (match ep.pc with | E.Client (K.Tick _) -> true | _ -> false) &&
  ep.conn.cs_model.model_config.config_role = S.ClientEndpoint &&
  (match ep.conn.cs_model.model_control with | S.ControlHandshaking S.HsClientHelloSent -> true
    | S.ControlHandshaking S.HsStarted -> net < 1766
    | S.ControlHandshaking S.HsServerHelloReceived ->
      let keys = ep.conn.cs_model.model_handshake.hs_keys in Some? keys.ks_handshake_secret &&
      Some? keys.ks_client_handshake_traffic && Some? keys.ks_server_handshake_traffic
    | _ -> false)

let probed (ep:E.local{match ep.pc with | E.Client (K.Tick _) -> True | _ -> False}) (av cap:nat) : N.quantum E.local N.Client av cap =
  let E.Client (K.Tick fuel) = ep.pc in let pc = K.Read fuel in
  E.retain ep #av #cap (pc,{N.local'=ep.conn;consumed=0;emitted=B.empty;attempts=[];draws=[];milestones=[];outcome=N.Running})

let probe_exact (net:nat) (ep:E.local{idle net ep /\ E.synchronized ep /\ Reach.connection_state_consistent ep.conn /\
    (match ep.pc with | E.Client (K.Tick n) -> SZ.fits n | _ -> False)})
  (h:RT.trace) (av cap:nat) : Lemma (Probe.idle ep.conn net /\ probed ep av cap == E.client_probe ep h net av cap) =
  let E.Client (K.Tick ticks) = ep.pc in
  introduce forall kind. ~(Client.local_action_enabled ep.conn net 0 kind) with
    (match kind with | CT.LocalStartHandshake | CT.LocalSendClientHello | CT.LocalDeriveSharedSecret
     | CT.LocalInstallClientHandshakeTrafficKeys | CT.LocalInstallServerHandshakeTrafficKeys
     | CT.LocalValidateCertificate | CT.LocalVerifyCertificateSignature | CT.LocalVerifyFinished
     | CT.LocalInstallClientApplicationTrafficKeys | CT.LocalInstallServerApplicationTrafficKeys
     | CT.LocalSendClientFinished | CT.LocalSendKeyUpdate | _ -> ());
  assert (TLS13.Impl.Client.HandshakeTrace.Workflow.handshake_read_allowed ep.conn)

let kernel (cfg:S.connection_config) (f:serializer cfg) (net:SZ.t) (tail:N.kernel E.local) =
  let drive (role:N.role) (ep:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (d:N.law (N.quantum E.local role (B.length input) cap){D.supported d (fun q -> L.length q.attempts <= work)}) =
    match role as r returns (d:N.law (N.quantum E.local r (B.length input) cap){D.supported d (fun q -> L.length q.attempts <= work)}) with
    | N.Server -> tail.drive N.Server ep hist input cap work
    | N.Client ->
      if work > 0 && quiet_drain ep then D.Return (drained ep (B.length input) cap)
      else if work > 0 && idle (SZ.v net) ep then D.Return (probed ep (B.length input) cap)
      else if work > 0 && selected cfg (SZ.v net) ep then D.Return (offer cfg f (SZ.v net) ep (B.length input) cap)
      else tail.drive N.Client ep hist input cap work in
  {tail with N.drive=drive}

module U = Atlas.KeySchedule.ActivePairOfferCoupling
module P = Atlas.KeySchedule.ActivePairOfferSteps
module O = Atlas.KeySchedule.ActivePairOfferCursor
module Prefix = Atlas.KeySchedule.ActiveClientPrefixDispatch
module Peer = Atlas.KeySchedule.ActiveClientPeerLaw

let aligned (#p:U.profile) (tail:N.kernel E.local) (phase:O.phase) (ticks:pos) (start:S.handshake_start)
  (ep:E.local{U.aligned p (P.live phase ticks start ep) ep}) (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (let k = kernel p.cfg p.ser p.network tail in
    let q = P.native p.cfg p.ser p.network phase ticks start ep p.parser p.clear [] input cap p.width p.other p.net p.app in
    (match phase with | O.ReadHello _ | O.ReadBeforeOffer -> k.drive N.Client ep hist input cap work == tail.drive N.Client ep hist input cap work
      | _ -> k.drive N.Client ep hist input cap work == D.Return q)) =
  let av = B.length input in let net = SZ.v p.network in
  Prefix.exact p phase ticks start ep [] input cap;
  match phase with
  | O.StartupDrain | O.OfferDrain _ -> drain_exact ep [] av cap
  | O.Probe _ -> probe_exact net ep [] av cap
  | O.OfferWrite -> if net < 1766 then probe_exact net ep [] av cap
    else (assert (selected p.cfg net ep); native p.cfg p.ser p.network ep [] av cap)
  | O.ReadHello _ | O.ReadBeforeOffer -> ()

let prefix (p:U.profile) (tail:N.kernel E.local) =
  kernel p.cfg p.ser p.network (Peer.kernel p.clear p.width tail)

let dispatch (p:U.profile) (tail:N.kernel E.local) : Lemma (U.dispatch p (prefix p tail)) =
  let rest = Peer.kernel p.clear p.width tail in
  introduce forall (phase:O.phase) (ticks:pos) (start:S.handshake_start) (ep:E.local)
    (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos). U.aligned p (P.live phase ticks start ep) ep ==>
    (let q = P.native p.cfg p.ser p.network phase ticks start ep p.parser p.clear [] input cap p.width p.other p.net p.app in
    (prefix p tail).drive N.Client ep hist input cap work == D.Return q)
  with (if U.aligned p (P.live phase ticks start ep) ep then (
    aligned #p rest phase ticks start ep hist input cap work;
    match phase with
    | O.ReadHello _ | O.ReadBeforeOffer ->
      Prefix.exact p phase ticks start ep [] input cap;
      assert (Peer.selected ep);
      Peer.native p.clear p.parser p.width ep [] input cap p.other p.net p.app
    | _ -> ()))
