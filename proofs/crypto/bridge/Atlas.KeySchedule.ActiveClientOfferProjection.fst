module Atlas.KeySchedule.ActiveClientOfferProjection

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveClientClock
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module Offer = Atlas.KeySchedule.ActiveClientOfferLaw
module Peer = Atlas.KeySchedule.ActiveClientPeerLaw
module P = Atlas.KeySchedule.ActiveTraceProjection
module Src = Atlas.KeySchedule.ActiveClientSession
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module SZ = FStar.SizeT
module G = Atlas.KeySchedule.ActiveFragment
module FIFO = Atlas.KeySchedule.ActiveReadSchedule

let domain (r:N.role) (ep:E.local) =
  Check.domain r ep /\ (match r,ep.pc with
    | N.Server,_ | N.Client,E.Client (K.Stop _) -> True
    | N.Client,E.Client (K.Tick t) | N.Client,E.Client (K.Drain t) -> SZ.fits t /\ E.synchronized ep
    | N.Client,E.Client (K.Read t) -> E.reads ep
    | _ -> False)

let initial (cfg:CS.connection_config{cfg.config_role == CS.ClientEndpoint}) (fuel:SZ.t) :
  Lemma (domain N.Client (E.initial_client cfg fuel)) =
  let ep = E.initial_client cfg fuel in if SZ.v fuel = 0 then () else ()

let sound (ep:E.local) (#av #cap:nat) (q:N.quantum E.local N.Client av cap) =
  domain N.Client q.local' /\ Src.action ep.conn (P.quantum E.project q)

let drain (ep:E.local{domain N.Client ep /\ Offer.quiet_drain ep}) (av cap:nat) :
  Lemma (sound ep (Offer.drained ep av cap)) =
  let E.Client (K.Drain ticks) = ep.pc in
  Offer.drain_exact ep [] av cap; let q = E.client_drain ep [] av cap in
  assert (SZ.fits (ticks-1)); let pc = K.boundary (ticks-1) q.local'.conn in
  match pc with | K.Stop _ | K.Tick _ -> () | _ -> false_elim ()

let probe (net:nat) (ep:E.local{domain N.Client ep /\ Offer.idle net ep}) (av cap:nat) :
  Lemma (sound ep (Offer.probed ep av cap)) =
  let E.Client (K.Tick ticks) = ep.pc in
  Offer.probe_exact net ep [] av cap; let _ = E.client_probe ep [] net av cap in ()

let write (cfg:CS.connection_config) (f:Offer.serializer cfg) (net:SZ.t)
  (ep:E.local{domain N.Client ep /\ Offer.selected cfg (SZ.v net) ep}) (av cap:nat) :
  Lemma (sound ep (Offer.offer cfg f (SZ.v net) ep av cap)) =
  let E.Client (K.Tick ticks) = ep.pc in
  Offer.native cfg f net ep [] av cap; let q = E.client_hello ep [] net av cap in
  let Some start = ep.conn.cs_model.model_handshake.hs_start in
  if Atlas.KeySchedule.ClientHelloSampling.metadata_ready cfg then (
    let _,wire = Offer.bytes cfg f start in if B.length wire <= cap then () else ())

module CR = Atlas.KeySchedule.ActiveClientReadStep
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module RT = TLS13.Crypto.RandomTrace

let native_read (ep:E.local{E.role ep.pc == N.Client /\ E.reads ep}) (hist:RT.trace)
  (input:B.bytes) (cap:nat) (width:nat -> nat) (other:SZ.t{SZ.v other > 0}) (net app:B.bytes) :
  Lemma (sound ep (E.read ep hist input cap width other net app)) =
  let E.Client (K.Read t) = ep.pc in let fuel = SZ.uint_to_t t in
  let pc,left,base = CR.client_quantum ep.conn hist input ep.ahead width fuel net app cap in
  let q = E.read ep hist input cap width other net app in
  assert (q.local'.pc == E.Client pc /\ q.local'.conn == base.local');
  Check.read ep hist input cap width other net app;
  let fifo = FIFO.receive input ep.physical ep.ahead Atlas.KeySchedule.ActiveClientIngress.capacity t width in
  CR.receipt ep.conn hist input ep.ahead width fuel net app cap;
  if fifo.left = 0 then assert (pc == K.Stop DS.DriverWorkflowExhausted)
  else eliminate exists (r:CT.client_buffer_response). TLS13.Impl.Client.DrainReplay.network ep.conn base.local' r fifo.buffered net net app app /\
    SZ.v r.consumed_len <= B.length fifo.buffered /\ base.consumed == fifo.used /\ left == B.drop (SZ.v r.consumed_len) fifo.buffered /\
    pc == (if r.response.status = CT.StepOk then K.boundary (t-1) base.local' else K.Stop DS.DriverWorkflowStepFailed)
  with (
    if r.response.status = CT.StepOk then (
      assert (SZ.fits (t-1));
      match pc with | K.Tick _ -> assert (CT.connection_control_not_failed q.local'.conn)
      | K.Stop _ -> () | _ -> false_elim ()))

let read (f:Peer.opener) (p:G.parser{G.parses 16640 p}) (width:nat -> nat)
  (ep:E.local{domain N.Client ep /\ Peer.selected ep}) (input:B.bytes) (cap:nat) :
  Lemma (sound ep (Peer.issue f width ep input cap)) =
  let E.Client (K.Read _) = ep.pc in
  Peer.native f p width ep [] input cap 1sz B.empty B.empty;
  native_read ep [] input cap width 1sz B.empty B.empty

module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module D = SSProve.Distribution

let implements (p:U.profile)
  (tail:N.kernel E.local{Guard.implements domain tail E.project Check.spec}) :
  Lemma (Guard.implements domain (Offer.prefix p tail) E.project Check.spec) =
  let k = Offer.prefix p tail in
  introduce forall (r:N.role) (ep:E.local) (h:N.rng_history) (bs:B.bytes) (cap w:nat). domain r ep ==>
    D.supported (k.drive r ep h bs cap w)
      (fun q -> domain r q.local' /\ Check.spec r (E.project ep) h bs cap w (P.quantum E.project q))
  with (if domain r ep then (
    Guard.at domain E.project Check.spec tail r ep h bs cap w;
    match r with | N.Server -> () | N.Client ->
    let av = B.length bs in
    if w = 0 then assert (k.drive N.Client ep h bs cap w == tail.drive N.Client ep h bs cap w)
    else if Offer.quiet_drain ep then (
      drain ep av cap;
      assert (k.drive N.Client ep h bs cap w == D.Return #(N.quantum E.local N.Client av cap) (Offer.drained ep av cap)))
    else if Offer.idle (SZ.v p.network) ep then (
      probe (SZ.v p.network) ep av cap;
      assert (k.drive N.Client ep h bs cap w == D.Return #(N.quantum E.local N.Client av cap) (Offer.probed ep av cap)))
    else if Offer.selected p.cfg (SZ.v p.network) ep then (
      write p.cfg p.ser p.network ep av cap;
      assert (k.drive N.Client ep h bs cap w == D.Return #(N.quantum E.local N.Client av cap) (Offer.offer p.cfg p.ser (SZ.v p.network) ep av cap)))
    else if Peer.selected ep then (
      read p.clear p.parser p.width ep bs cap;
      assert (k.drive N.Client ep h bs cap w == D.Return #(N.quantum E.local N.Client av cap) (Peer.issue p.clear p.width ep bs cap)))
    else assert (k.drive N.Client ep h bs cap w == tail.drive N.Client ep h bs cap w)))

module Start = Atlas.KeySchedule.ActiveClientStart
module Startup = Atlas.KeySchedule.ActiveEndpointStartup
module RNG = Atlas.KeySchedule.RandomTrace
module X = Atlas.KeySchedule.X25519
module Hello = Atlas.KeySchedule.ClientHelloSampling
module Sample = Atlas.KeySchedule.ClientStartupSampling

let startup (policy:RNG.failure_policy) (x:X.functions{X.realizes x}) (p:Hello.p256_public_function{Hello.realizes_p256 p})
  (ep:E.local{domain N.Client ep /\ Startup.select ep /\ not TLS13.KEX.client_offers_hybrid})
  (h:N.rng_history) (av cap:nat) :
  Lemma (D.supported (E.client_start ep policy h x p av cap) (sound ep)) =
  let E.Client (K.Tick ticks) = ep.pc in let hist = Start.representative h in
  Startup.ready ep;
  let law = E.client_start ep policy h x p av cap in
  E.start_law ep policy hist x p B.empty av cap;
  let form (pc:K.cursor) = pc == K.Drain ticks \/ K.Stop? pc in
  let raw (z:K.cursor & N.quantum CS.connection_state N.Client av cap) = form (fst z) in
  let lift (q:N.quantum E.local N.Client av cap) = match q.local'.pc with | E.Client pc -> form pc | _ -> False in
  let each (o:Sample.outcome) : Lemma (raw (Start.emit x p ep.conn ticks av cap o)) =
    let r,own,aux = Start.unpack o in let _,resp = Start.result x p ep.conn r own aux in
    if resp.status = TLS13.Impl.Client.Types.StepOk then () else () in
  let coins = Start.sample policy h in
  FStar.Classical.forall_intro each;
  D.supported_all coins (fun o -> raw (Start.emit x p ep.conn ticks av cap o));
  D.supported_map coins (Start.emit x p ep.conn ticks av cap) raw;
  let d = Start.run policy h x p ep.conn ticks av cap in
  D.supported_mono d raw (fun z -> lift (E.retain ep #av #cap z));
  D.supported_map d (E.retain ep #av #cap) lift;
  D.supported_conj law lift (E.startup_action ep hist);
  D.supported_mono law (fun q -> lift q /\ E.startup_action ep hist q) (sound ep)

