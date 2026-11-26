module Atlas.KeySchedule.ActivePairOfferCursor

module O = Atlas.KeySchedule.ActivePairOfferWrite
module Start = Atlas.KeySchedule.ActivePairStartupGame
module K = Atlas.KeySchedule.ActiveClientClock
module DS = TLS13.Impl.Client.Driver.State
module N = Atlas.KeySchedule.ActiveHandshake
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Ser = Atlas.KeySchedule.HelloSerializer
module B = TLS13.Bytes
module Native = Atlas.KeySchedule.ActiveClientHelloWrite
module Drain = Atlas.KeySchedule.ActiveClientDrain
module RT = TLS13.Crypto.RandomTrace
module C = TLS13.Impl.Client
module CT = TLS13.Impl.Client.Types
module SZ = FStar.SizeT
module Reach = TLS13.Spec.StateMachine.Reachability

#set-options "--z3rlimit 10"

type phase = | StartupDrain | OfferWrite | OfferDrain : B.bytes -> phase | Probe : B.bytes -> phase
           | ReadHello : B.bytes -> phase | ReadBeforeOffer
type state = | Live : phase -> pos -> CS.handshake_start -> state | Closed
type result = {post:state; reply:r:N.reply{N.Output? r}}

let rank = function
  | Live StartupDrain _ _ -> 4
  | Live OfferWrite _ _ -> 3
  | Live (OfferDrain _) _ _ -> 2
  | Live (Probe _) _ _ -> 1
  | _ -> 0

let ticks_left = function | Live _ ticks _ -> ticks | Closed -> 0

let start (o:Start.receipt) (ticks:pos) =
  match o.offer with | None -> Closed | Some offer -> Live StartupDrain ticks offer

let drained (after:phase) (ticks:pos) (offer:CS.handshake_start) =
  if ticks = 1 then {post=Closed;reply=N.Output B.empty N.Failure}
  else {post=Live after (ticks-1) offer;reply=N.Output B.empty N.Running}

let drive (cfg:CS.connection_config) (serialize:Ser.client_serializer) (network cap:nat) (s:state)
  : option (v:result{rank v.post < rank s /\ ticks_left v.post <= ticks_left s}) =
  match s with | Closed | Live (ReadHello _) _ _ | Live ReadBeforeOffer _ _ -> None
  | Live phase ticks offer -> match phase with
    | StartupDrain -> Some (drained OfferWrite ticks offer)
    | OfferDrain raw -> Some (drained (Probe raw) ticks offer)
    | Probe raw -> Some {post=Live (ReadHello raw) ticks offer;reply=N.Output B.empty N.Running}
    | OfferWrite ->
      if network < 1766 then Some {post=Live ReadBeforeOffer ticks offer;reply=N.Output B.empty N.Running}
      else let v = O.send cfg serialize offer ticks network cap in
      let next = match v.pc,v.transcript with | K.Drain _,Some raw -> Live (OfferDrain raw) ticks offer | _ -> Closed in
      Some {post=next;reply=v.reply}
    | ReadHello _ | ReadBeforeOffer -> None

let cursor (s:state) (x:E.local) = match s with
  | Closed -> E.status x.pc == N.Failure
  | Live phase ticks offer ->
    (match x.conn.cs_model.model_handshake.hs_start with | Some s -> Start.erase s == offer | None -> False) /\
    x.pc == E.Client (match phase with | StartupDrain | OfferDrain _ -> K.Drain ticks
      | ReadHello _ | ReadBeforeOffer -> K.Read ticks | _ -> K.Tick ticks) /\
    (match phase with | StartupDrain | OfferWrite | ReadBeforeOffer -> x.conn.cs_model.model_control == CS.ControlHandshaking CS.HsStarted
     | OfferDrain raw | Probe raw | ReadHello raw ->
       x.conn.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloSent /\
       x.conn.cs_model.model_handshake.hs_transcript == raw)

let drained_exact (x:E.local{E.synchronized x /\ Reach.connection_state_consistent x.conn}) (h:RT.trace)
  (ticks:pos) (offer:CS.handshake_start) (phase:phase{phase == StartupDrain \/ OfferDrain? phase})
  (av cap:nat) :
  Lemma (requires cursor (Live phase ticks offer) x)
    (ensures (let q = E.client_drain x h av cap in
      let d = drained (match phase with | OfferDrain raw -> Probe raw | _ -> OfferWrite) ticks offer in
      q.local'.conn == x.conn /\ cursor d.post q.local' /\ d.reply == N.Output q.emitted q.outcome /\
      q.local'.ahead == x.ahead /\ q.local'.physical == x.physical /\ q.consumed == 0)) =
  let st = x.conn in
  (match phase with | StartupDrain | OfferDrain _ -> (match C.pending_prefix st with
    | Some (m,n) -> assert (~(C.protected_drain_ready st m n)) | None -> ()));
  assert (Drain.next st == st);
  let q = E.client_drain x h av cap in
  if ticks = 1 then assert (q.outcome == N.Failure)
  else (match phase with | StartupDrain | OfferDrain _ -> assert (q.local'.pc == E.Client (K.Tick (ticks-1))))

let probe_exact (x:E.local{E.synchronized x /\ Reach.connection_state_consistent x.conn}) (h:RT.trace)
  (ticks:pos{SZ.fits ticks}) (offer:CS.handshake_start) (raw:B.bytes) (network av cap:nat) :
  Lemma (requires cursor (Live (Probe raw) ticks offer) x)
    (ensures (Atlas.KeySchedule.ActiveClientProbe.idle x.conn network /\
      (let q = E.client_probe x h network av cap in
       cursor (Live (ReadHello raw) ticks offer) q.local' /\ N.Output B.empty N.Running == N.Output q.emitted q.outcome /\
       q.local'.ahead == x.ahead /\ q.local'.physical == x.physical /\ q.consumed == 0))) =
  introduce forall kind. ~(C.local_action_enabled x.conn network 0 kind) with
    (match kind with
     | CT.LocalStartHandshake | CT.LocalSendClientHello | CT.LocalDeriveSharedSecret
     | CT.LocalInstallClientHandshakeTrafficKeys | CT.LocalInstallServerHandshakeTrafficKeys
     | CT.LocalValidateCertificate | CT.LocalVerifyCertificateSignature | CT.LocalVerifyFinished
     | CT.LocalInstallClientApplicationTrafficKeys | CT.LocalInstallServerApplicationTrafficKeys
     | CT.LocalSendClientFinished | CT.LocalSendKeyUpdate | _ -> ());
  assert (TLS13.Impl.Client.HandshakeTrace.Workflow.handshake_read_allowed x.conn)

module X = Atlas.KeySchedule.X25519
module Focus = Atlas.KeySchedule.ActiveFocusedStartup
module P = Atlas.KeySchedule.ClientHelloSampling
module Init = Atlas.KeySchedule.ActiveClientStart

let started (ticks:pos) (ep:Start.endpoint ticks) (f:X.functions) (p:P.p256_public_function)
  (random seed aux:Focus.draw) (av cap:nat) :
  Lemma (let o = Start.issued p ep.conn.cs_model.model_config random (Focus.pk f seed) aux in
    let q = E.retain ep (Init.issue f p ep.conn ticks av cap random seed aux) in
    cursor (start o ticks) q.local' /\ q.local'.ahead == ep.ahead /\ q.local'.physical == ep.physical) =
  Start.agrees ticks ep f p av cap random seed aux;
  match random,seed,aux with | Some _,Some _,Some _ -> () | _,_,_ -> ()

let written (cfg:CS.connection_config{cfg.config_role == CS.ClientEndpoint})
  (serialize:Ser.client_serializer{Ser.client_agrees cfg serialize})
  (s:CS.handshake_start{s.start_server_name == cfg.config_server_name /\ s.start_cipher_suites == cfg.config_cipher_suites /\
    s.start_signature_schemes == cfg.config_signature_schemes /\ s.start_client_hybrid_private == None /\
    s.start_client_hybrid_public == CS.start_hybrid_absent}) (ticks:pos)
  (x:E.local{E.synchronized x /\ Reach.connection_state_consistent x.conn /\ x.pc == E.Client (K.Tick ticks) /\
    x.conn == CM.started_handshake_state (CS.initial cfg) s})
  (h:RT.trace) (network:SZ.t{1766 <= SZ.v network}) (av cap:nat) :
  Lemma (C.local_action_enabled x.conn (SZ.v network) 0 CT.LocalSendClientHello /\
    (let q = E.client_hello x h network av cap in
     match drive cfg serialize (SZ.v network) cap (Live OfferWrite ticks (Start.erase s)) with | None -> False | Some d ->
     d.reply == N.Output q.emitted q.outcome /\ cursor d.post q.local' /\ q.consumed == 0 /\
     q.local'.ahead == x.ahead /\ q.local'.physical == x.physical)) =
  let len = SZ.v network in let offer = Start.erase s in
  let out = O.send cfg serialize offer ticks len cap in
  O.exact cfg serialize s ticks len av cap;
  let pc,base = Native.issue x.conn len ticks av cap in
  let q = E.client_hello x h network av cap in
  assert (q.local'.conn == base.local' /\ q.local'.pc == E.Client pc);
  let _,wire,ok = Native.state_wire x.conn len in
  if ok && B.length wire <= cap then (
    assert (pc == K.Drain ticks /\ Some? out.transcript);
    assert (base.local'.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloSent))
  else assert (q.outcome == N.Failure /\ pc == K.Stop DS.DriverWorkflowStepFailed)

let no_room (cfg:CS.connection_config) (serialize:Ser.client_serializer) (ticks:pos{SZ.fits ticks}) (offer:CS.handshake_start)
  (x:E.local{E.synchronized x /\ Reach.connection_state_consistent x.conn /\ cursor (Live OfferWrite ticks offer) x})
  (h:RT.trace) (network:nat{network < 1766}) (av cap:nat) :
  Lemma (Atlas.KeySchedule.ActiveClientProbe.idle x.conn network /\
    (let q = E.client_probe x h network av cap in
     match drive cfg serialize network cap (Live OfferWrite ticks offer) with | None -> False | Some d ->
     d.reply == N.Output q.emitted q.outcome /\ cursor d.post q.local' /\ q.consumed == 0)) =
  introduce forall kind. ~(C.local_action_enabled x.conn network 0 kind) with
    (match kind with
     | CT.LocalStartHandshake | CT.LocalSendClientHello | CT.LocalDeriveSharedSecret
     | CT.LocalInstallClientHandshakeTrafficKeys | CT.LocalInstallServerHandshakeTrafficKeys
     | CT.LocalValidateCertificate | CT.LocalVerifyCertificateSignature | CT.LocalVerifyFinished
     | CT.LocalInstallClientApplicationTrafficKeys | CT.LocalInstallServerApplicationTrafficKeys
     | CT.LocalSendClientFinished | CT.LocalSendKeyUpdate | _ -> ());
  assert (TLS13.Impl.Client.HandshakeTrace.Workflow.handshake_read_allowed x.conn)
