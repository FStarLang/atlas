module Atlas.KeySchedule.ActiveClientPrefixDispatch

module U = Atlas.KeySchedule.ActivePairOfferCoupling
module P = Atlas.KeySchedule.ActivePairOfferSteps
module O = Atlas.KeySchedule.ActivePairOfferCursor
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module CK = Atlas.KeySchedule.ActiveClientClock
module Probe = Atlas.KeySchedule.ActiveClientProbe
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module C = TLS13.Impl.Client
module CT = TLS13.Impl.Client.Types
module RT = TLS13.Crypto.RandomTrace
module SZ = FStar.SizeT
module B = TLS13.Bytes
module D = SSProve.Distribution

#set-options "--z3rlimit 10"

type op = | Read | Drain | ProbeRead | WriteHello

let select (x:E.local) (network:nat) =
  match x.pc with
  | E.Client (CK.Read _) -> Some Read
  | E.Client (CK.Drain _) -> Some Drain
  | E.Client (CK.Tick _) ->
    (match x.conn.cs_model.model_control with
     | CS.ControlHandshaking CS.HsStarted -> Some (if network < 1766 then ProbeRead else WriteHello)
     | CS.ControlHandshaking CS.HsClientHelloSent -> Some ProbeRead
     | _ -> None)
  | _ -> None

let enabled (x:E.local) (network:nat) (which:op) =
  E.synchronized x /\ Reach.connection_state_consistent x.conn /\
  (match x.pc,which with
   | E.Client (CK.Read _),Read -> E.reads x
   | E.Client (CK.Drain _),Drain -> True
   | E.Client (CK.Tick n),ProbeRead -> SZ.fits n /\ Probe.idle x.conn network
   | E.Client (CK.Tick _),WriteHello -> C.local_action_enabled x.conn network 0 CT.LocalSendClientHello
   | _ -> False)

let drive (p:U.profile) (x:E.local) (which:op{enabled x (SZ.v p.network) which})
  (h:RT.trace) (input:B.bytes) (cap:nat) : GTot (N.quantum E.local N.Client (B.length input) cap) =
  match x.pc,which with
  | E.Client (CK.Read _),Read -> E.read x h input cap p.width p.other p.net p.app
  | E.Client (CK.Drain _),Drain -> E.client_drain x h (B.length input) cap
  | E.Client (CK.Tick _),ProbeRead -> E.client_probe x h (SZ.v p.network) (B.length input) cap
  | E.Client (CK.Tick _),WriteHello -> E.client_hello x h p.network (B.length input) cap
  | _ -> false_elim ()

let exact (p:U.profile) (phase:O.phase) (ticks:pos) (offer:CS.handshake_start)
  (x:E.local{U.aligned p (P.live phase ticks offer x) x}) (h:RT.trace) (input:B.bytes) (cap:nat) :
  Lemma (match select x (SZ.v p.network) with | None -> False | Some op ->
    enabled x (SZ.v p.network) op /\
    drive p x op h input cap == P.native p.cfg p.ser p.network phase ticks offer x p.parser p.clear h input cap
      p.width p.other p.net p.app) =
  let av = B.length input in let len = SZ.v p.network in
  assert (O.cursor (O.Live phase ticks offer) x);
  match phase with
  | O.StartupDrain | O.OfferDrain _ -> ()
  | O.Probe raw -> O.probe_exact x h ticks offer raw len av cap
  | O.ReadHello _ | O.ReadBeforeOffer -> P.reading p.cfg len phase ticks offer x p.parser p.clear h input
      p.width p.other p.net p.app cap
  | O.OfferWrite ->
    if len < 1766 then O.no_room p.cfg p.ser ticks offer x h len av cap
    else let Some s = x.conn.cs_model.model_handshake.hs_start in O.written p.cfg p.ser s ticks x h p.network av cap

let prefix (p:U.profile) (k:N.kernel E.local) =
  forall (x:E.local) (op:op) (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos).
    select x (SZ.v p.network) == Some op /\ enabled x (SZ.v p.network) op ==>
    k.drive N.Client x hist input cap work == D.Return (drive p x op [] input cap)

let aligned_dispatch (p:U.profile) (k:N.kernel E.local{prefix p k}) : Lemma (U.dispatch p k) =
  introduce forall (phase:O.phase) (ticks:pos) (offer:CS.handshake_start) (x:E.local)
    (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos). U.aligned p (P.live phase ticks offer x) x ==>
    (let q = P.native p.cfg p.ser p.network phase ticks offer x p.parser p.clear [] input cap p.width p.other p.net p.app in
     k.drive N.Client x hist input cap work == D.Return q)
  with (if U.aligned p (P.live phase ticks offer x) x then (
    exact p phase ticks offer x [] input cap;
    let Some which = select x (SZ.v p.network) in
    eliminate forall (y:E.local) (o:op) (h:N.rng_history) (bytes:B.bytes) (c:nat) (w:pos).
      select y (SZ.v p.network) == Some o /\ enabled y (SZ.v p.network) o ==>
      k.drive N.Client y h bytes c w == D.Return (drive p y o [] bytes c)
    with x which hist input cap work))
