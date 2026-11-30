module Atlas.KeySchedule.ActiveClientSetupLaw

module U = Atlas.KeySchedule.ActivePairOfferCoupling
module Offer = Atlas.KeySchedule.ActiveClientOfferLaw
module Derive = Atlas.KeySchedule.ActiveClientDerivationLaw
module Install = Atlas.KeySchedule.ActiveClientInstallLaw
module Tab = Atlas.KeySchedule.ActiveInstallLaw
module Flight = Atlas.KeySchedule.ActiveClassicalFlight
module Key = Atlas.KeySchedule.ActiveClientKeyDispatch
module Keys = Atlas.KeySchedule.ActivePairClientKeys
module Ph = Atlas.KeySchedule.ActivePairClientSetup
module Exact = Atlas.KeySchedule.ActivePairSetupInstall
module Prefix = Atlas.KeySchedule.ClientInstallationPrefix
module DH = Atlas.KeySchedule.ActiveClientDHStep
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module X = Atlas.KeySchedule.X25519
module S = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module RT = TLS13.Crypto.RandomTrace
module D = SSProve.Distribution
module SZ = FStar.SizeT

let kernel (#n:nat) (p:U.profile) (f:Flight.functions) (x:X.functions) (tab:Tab.tables n) (tail:N.kernel E.local) =
  Offer.prefix p (Derive.kernel f x (Install.kernel tab tail))

let derive (#n:nat) (p:U.profile) (f:Flight.functions) (x:X.functions{X.realizes x}) (tab:Tab.tables n)
  (tail:N.kernel E.local) (ep:E.local{Derive.ready ep /\ DH.enabled ep.conn /\ E.synchronized ep /\
    TLS13.Spec.StateMachine.Reachability.connection_state_consistent ep.conn})
  (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) (h:RT.trace) (net:B.bytes) :
  Lemma ((kernel p f x tab tail).drive N.Client ep hist input cap work == D.Return (E.client_dh x ep h net (B.length input) cap)) =
  let E.Client (Atlas.KeySchedule.ActiveClientClock.Tick _) = ep.pc in
  assert (not (Offer.quiet_drain ep) /\ not (Offer.idle (SZ.v p.network) ep) /\
    not (Offer.selected p.cfg (SZ.v p.network) ep) /\ not (Atlas.KeySchedule.ActiveClientPeerLaw.selected ep));
  assert ((kernel p f x tab tail).drive N.Client ep hist input cap work == D.Return (Derive.issue f x ep (B.length input) cap));
  Derive.native f x ep h net (B.length input) cap

// With no usable key share the DH step is still the selected layer; it
// fails without consulting the exponentiation.
let refuse (#n:nat) (p:U.profile) (f:Flight.functions) (x:X.functions) (tab:Tab.tables n)
  (tail:N.kernel E.local) (ep:E.local{Derive.ready ep})
  (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma ((kernel p f x tab tail).drive N.Client ep hist input cap work == D.Return (Derive.issue f x ep (B.length input) cap)) =
  let E.Client (Atlas.KeySchedule.ActiveClientClock.Tick _) = ep.pc in
  assert (not (Offer.quiet_drain ep) /\ not (Offer.idle (SZ.v p.network) ep) /\
    not (Offer.selected p.cfg (SZ.v p.network) ep) /\ not (Atlas.KeySchedule.ActiveClientPeerLaw.selected ep))

let installed (#n:nat) (p:U.profile) (f:Flight.functions) (x:X.functions{X.realizes x}) (tab:Tab.tables n)
  (tail:N.kernel E.local) (cfg:S.connection_config) (raw:B.bytes)
  (origin:S.connection_state{Prefix.pending origin /\ Exact.projection cfg raw origin /\
    B.length origin.cs_model.model_handshake.hs_transcript <= n /\
    B.length (Some?.v origin.cs_model.model_handshake.hs_keys.ks_handshake_secret) == 32})
  (phase:Ph.phase) (ticks:pos) (ep:E.local{Exact.aligned origin phase ticks ep.physical ep.ahead ep})
  (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) (h:RT.trace) (net:B.bytes) :
  Lemma (let q = Exact.run cfg raw origin phase ticks ep.physical ep.ahead ep h net (B.length input) cap in
    (kernel p f x tab tail).drive N.Client ep hist input cap work == D.Return q) =
  let av = B.length input in
  Key.installed x cfg raw origin phase ticks ep net h av cap;
  match phase with
  | Ph.Derive -> false_elim ()
  | Ph.DrainKeys i ->
    Prefix.phase_control origin i;
    assert (Offer.quiet_drain ep);
    Offer.drain_exact ep h av cap
  | Ph.Probe ->
    Prefix.phase_control origin 2; Prefix.completed_keys origin;
    Prefix.state_frame origin 2;
    assert (Offer.idle (SZ.v p.network) ep /\ Offer.idle (B.length net) ep);
    Offer.probe_exact (B.length net) ep h av cap
  | Ph.Install i ->
    Prefix.phase_control origin i; Prefix.phase_ready origin i (B.length net);
    Prefix.state_frame origin i;
    let d = Keys.direction i in
    reveal_opaque (`%Prefix.state) Prefix.state;
    (if i = 0 then () else ());
    assert (Install.selection n ep == Some (S.TrafficHandshake,d));
    Install.native tab ep S.TrafficHandshake d h net av cap
