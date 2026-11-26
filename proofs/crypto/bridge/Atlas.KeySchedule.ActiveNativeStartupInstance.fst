module Atlas.KeySchedule.ActiveNativeStartupInstance

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveEndpointStartup
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module Sec = Atlas.KeySchedule.ActivePairNativeSecurity
module Named = Atlas.KeySchedule.ActiveNamedConfiguration
module Sign = Atlas.KeySchedule.ActiveSignatureGame
module O = Atlas.KeySchedule.ActiveStartupOrigin
module Once = Atlas.KeySchedule.ActiveClientOnce
module Replay = Atlas.KeySchedule.ActiveStartupReplay
module X = Atlas.KeySchedule.X25519
module H = Atlas.KeySchedule.ClientHelloSampling
module RNG = Atlas.KeySchedule.RandomTrace
module R = TLS13.Impl.ConnectionState.Repr
module P = Atlas.KeySchedule.ActiveTraceProjection
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module SZ = FStar.SizeT

let setup (pub:N.public_setup) (fuel:SZ.t{SZ.v fuel > 0}) (time:SZ.t)
  (d:N.directory{Init.trusted time pub d /\ pub.certificates == N.public_directory d})
  (tail:N.kernel E.local) (policy:RNG.failure_policy) (f:X.functions) (p:H.p256_public_function)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  z:N.setup E.local{let (|published,k|) = z in published == pub /\ k == K.kernel pub d fuel time tail policy f p ()} =
  (|pub,K.kernel pub d fuel time tail policy f p ()|)

let clients_initialized (pub:N.public_setup) (fuel:SZ.t{SZ.v fuel > 0}) (time:SZ.t)
  (d:N.directory) (tail:N.kernel E.local) (policy:RNG.failure_policy)
  (f:X.functions) (p:H.p256_public_function) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (profiles:(name:B.bytes -> z:Sec.profile{z.cfg == R.configured_connection_config name pub.trust_anchors time})) :
  Lemma (Sec.initialized (K.kernel pub d fuel time tail policy f p ()) profiles) =
  let k = K.kernel pub d fuel time tail policy f p () in
  K.initial pub d fuel time tail policy f p ();
  let one (name:B.bytes) : Lemma (Sec.startup_state (profiles name) (k.init_client name) /\ Once.initial_drive k (k.init_client name)) =
    let cfg = R.configured_connection_config name pub.trust_anchors time in
    let ep = E.initial_client cfg fuel in
    assert (ep == k.init_client name);
    introduce forall ticks. Replay.ready ticks ep ==>
      SZ.fits ticks /\ ep.conn == CS.initial (profiles name).cfg /\ ep.physical == B.empty /\ ep.ahead == B.empty
    with (if Replay.ready ticks ep then assert (ticks == SZ.v fuel)) in
  FStar.Classical.forall_intro one

let initialized (pub:N.public_setup) (fuel:SZ.t{SZ.v fuel > 0}) (time:SZ.t)
  (d:N.directory{Init.trusted time pub d}) (tail:N.kernel E.local) (policy:RNG.failure_policy)
  (f:X.functions) (p:H.p256_public_function) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (profiles:(name:B.bytes -> z:Sec.profile{z.cfg == R.configured_connection_config name pub.trust_anchors time}))
  (v:N.kernel CS.connection_state{P.setup E.project (K.kernel pub d fuel time tail policy f p ()) v}) :
  Lemma (let k = K.kernel pub d fuel time tail policy f p () in
    Sec.initialized k profiles /\ Named.directory k /\ Sign.profile v /\ (forall name. O.stored (v.init_client name) == None)) =
  clients_initialized pub fuel time d tail policy f p () profiles;
  K.initial pub d fuel time tail policy f p ();
  Init.profile fuel time pub (K.kernel pub d fuel time tail policy f p ()) v
