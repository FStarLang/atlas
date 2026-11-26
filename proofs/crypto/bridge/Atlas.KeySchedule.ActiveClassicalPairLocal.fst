module Atlas.KeySchedule.ActiveClassicalPairLocal

module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Sec = Atlas.KeySchedule.ActivePairNativeSecurity
module Server = Atlas.KeySchedule.ActiveClassicalServerProjection
module Client = Atlas.KeySchedule.ActiveClassicalClientProjection
module SD = Atlas.KeySchedule.ActivePairServerDomain
module Source = Atlas.KeySchedule.ActiveSigningSource
module Pre = Atlas.KeySchedule.ActiveClassicalPreplay
module Native = Atlas.KeySchedule.ActiveNativeStartupInstance
module Startup = Atlas.KeySchedule.ActiveEndpointStartup
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module Offer = Atlas.KeySchedule.ActiveClientOfferProjection
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module Replay = Atlas.KeySchedule.ActiveStartupReplay
module A = Atlas.KeySchedule.ActiveAliases
module U = Atlas.KeySchedule.ActiveCredentialUnion
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module P = Atlas.KeySchedule.ActiveTraceProjection
module CS = TLS13.Spec.StateMachine
module SZ = FStar.SizeT
module B = TLS13.Bytes

let local (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s){Init.trusted time pub (A.directory bs) /\ Pre.bounded_directory (A.directory bs)})
  (q:Sec.parameters) (f:EP.parameters pub time n{f.x == q.m.f /\ f.p256 == q.pub})
  (fuel:SZ.t{SZ.v fuel > 1}) (tail:N.kernel E.local{Guard.implements Offer.domain tail E.project Check.spec})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits)
  (v:N.kernel CS.connection_state{P.setup E.project (EP.kernel s bs f fuel tail ()) v /\
    Guard.implements (Server.domain v) tail E.project (Source.contract v)}) :
  Lemma (Sec.local q b (EP.kernel s bs f fuel tail ()) v f.profiles) =
  let k = EP.kernel s bs f fuel tail () in let dir = A.directory bs in let rest = EP.rest s bs f tail in
  Startup.initial pub dir fuel time rest f.policy f.x f.p256 ();
  Init.provision fuel time pub k v;
  Native.initialized pub fuel time dir rest f.policy f.x f.p256 () f.profiles v;
  Client.projection s bs f fuel tail ();
  assert (Atlas.KeySchedule.ActivePairContinuationDomain.admissible k);
  Server.initialized fuel time pub k v; Server.projection s bs f fuel v tail ();
  introduce exists inv. SD.guarded inv k v with (Server.domain v) and ();
  assert (SD.admissible k v);
  Pre.covers s bs f fuel tail () b v (Server.domain v);
  introduce forall name. Atlas.KeySchedule.ActivePairOfferCoupling.dispatch (f.profiles name) k /\ (f.profiles name).cfg.config_server_name == name
    with (EP.dispatch s bs f fuel tail () name);
  introduce forall name h input cap (work:pos). let ep = k.init_client name in
    exists (ticks:pos) (v:E.local{Replay.ready ticks v}) (policy:Atlas.KeySchedule.RandomTrace.failure_policy).
      ep == v /\ k.drive N.Client ep h input cap work == E.client_start v policy h q.m.f q.pub (B.length input) cap
    with (
      let cfg = TLS13.Impl.ConnectionState.Repr.configured_connection_config name pub.trust_anchors time in
      let ep = E.initial_client cfg fuel in
      assert (ep == k.init_client name /\ Startup.select ep /\ Replay.ready (SZ.v fuel) ep);
      introduce exists (ticks:pos) (v:E.local{Replay.ready ticks v}) (policy:Atlas.KeySchedule.RandomTrace.failure_policy).
        k.init_client name == v /\ k.drive N.Client (k.init_client name) h input cap work ==
          E.client_start v policy h q.m.f q.pub (B.length input) cap with (SZ.v fuel) ep f.policy and ());
  assert (Sec.initial_law q k) by (FStar.Tactics.norm [delta_only [`%Sec.initial_law];iota;zeta]; FStar.Tactics.assumption ());
  assert (Sec.local q b k v f.profiles) by (FStar.Tactics.norm [delta_only [`%Sec.local];iota;zeta]; FStar.Tactics.smt ())
