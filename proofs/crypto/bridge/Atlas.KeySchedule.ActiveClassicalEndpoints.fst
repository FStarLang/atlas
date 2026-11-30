module Atlas.KeySchedule.ActiveClassicalEndpoints

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module A = Atlas.KeySchedule.ActiveAliases
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Offer = Atlas.KeySchedule.ActiveNamedOfferLaw
module OC = Atlas.KeySchedule.ActivePairOfferCoupling
module O = Atlas.KeySchedule.ActivePairOfferCursor
module P = Atlas.KeySchedule.ActivePairOfferSteps
module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module Derive = Atlas.KeySchedule.ActiveClientDerivationLaw
module Install = Atlas.KeySchedule.ActiveClientInstallLaw
module Setup = Atlas.KeySchedule.ActiveClientSetupLaw
module Chain = Atlas.KeySchedule.ActiveClientValidationLaw
module Sig = Atlas.KeySchedule.ActiveClientSignatureLaw
module Accept = Atlas.KeySchedule.ActiveClientAcceptanceLaw
module Drain = Atlas.KeySchedule.ActiveClientProtectedDrain
module Fragment = Atlas.KeySchedule.ActiveFragment
module Finished = Atlas.KeySchedule.Finished
module CVInput = Atlas.KeySchedule.ClientAuthenticationInput
module Direct = Atlas.KeySchedule.ActiveProtectedRecordStep
module Open = Atlas.KeySchedule.ActiveProtectedOpening
module CFin = Atlas.KeySchedule.ActiveClientFinishedLaw
module Residue = Atlas.KeySchedule.ActiveClientResidueLaw
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module Flight = Atlas.KeySchedule.ActiveEndpointClassicalFlight
module Hybrid = Atlas.KeySchedule.ActiveHybridServerFlight
module Entry = Atlas.KeySchedule.ActiveEndpointHelloIngress
module Startup = Atlas.KeySchedule.ActiveEndpointStartup
module Instance = Atlas.KeySchedule.ActiveNativeStartupInstance
module Sec = Atlas.KeySchedule.ActivePairNativeSecurity
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module SZ = FStar.SizeT
module D = SSProve.Distribution

noeq type parameters (pub:N.public_setup) (time:SZ.t) (n:nat) = {
  profiles:Offer.family pub time;
  reader:Atlas.KeySchedule.ActiveServerHelloIngress.reader;
  hello:Atlas.KeySchedule.ActiveClassicalFlight.functions;
  hybrid:Hybrid.functions;
  protected:Server.tools n;
  names:nat;
  leaf_bound:nat;
  room:r:nat{r <= TLS13.Impl.ConnectionState.Bounds.max_public_key_len};
  chains:Chain.named pub time names room;
  signature:Sig.functions leaf_bound;
  point:Accept.decoder leaf_bound;
  parser:p:Fragment.parser{Fragment.parses 16640 p};
  mac:m:Finished.builder{Finished.realizes n m};
  cv_input:c:CVInput.builder{CVInput.realizes n c};
  open_record:Open.family;
  read_budget:option SZ.t;
  x:Atlas.KeySchedule.X25519.functions;
  p256:Atlas.KeySchedule.ClientHelloSampling.p256_public_function;
  policy:Atlas.KeySchedule.RandomTrace.failure_policy;
  client_finished:CFin.functions n
}

let drain_tools (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:parameters pub time n) : Drain.tools n f.leaf_bound =
  {Drain.parse=f.parser;mac=f.mac;cv=f.cv_input;installs=f.protected.installs;point=f.point}

let widths (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:parameters pub time n) (ep:E.local) =
  (f.profiles ep.conn.cs_model.model_config.config_server_name).width

let inner (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:parameters pub time n) (tail:N.kernel E.local) =
  CFin.kernel f.client_finished (Residue.kernel tail)

let protected_io (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:parameters pub time n) (tail:N.kernel E.local) =
  Drain.kernel (drain_tools f) (Direct.kernel (drain_tools f) f.open_record (widths f) f.read_budget (inner f tail))

let drain_preserves (#n #leaf:nat) (f:Drain.tools n leaf)
  (tail:N.kernel E.local{Guard.implements Check.domain tail E.project Check.spec}) :
  Lemma (Guard.implements Check.domain (Drain.kernel f tail) E.project Check.spec) =
  let k = Drain.kernel f tail in
  introduce forall (r:N.role) (ep:E.local) (h:N.rng_history) (bs:B.bytes) (cap w:nat). Check.domain r ep ==>
    D.supported (k.drive r ep h bs cap w) (fun q -> Check.domain r q.local' /\
      Check.spec r (E.project ep) h bs cap w (Atlas.KeySchedule.ActiveTraceProjection.quantum E.project q))
  with (if Check.domain r ep then (
    Guard.at Check.domain E.project Check.spec tail r ep h bs cap w;
    match r with | N.Server -> () | N.Client ->
    if w > 0 && Drain.enabled n leaf ep then (
      let av = B.length bs in Drain.native f ep [] av cap;
      let q = E.client_drain ep [] av cap in assert (Check.sound ep q);
      assert (k.drive N.Client ep h bs cap w == D.Return #(N.quantum E.local N.Client av cap) q))))

let checks (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:parameters pub time n) (tail:N.kernel E.local) =
  Chain.by_name f.chains (Sig.kernel f.signature (Accept.kernel f.protected.installs f.protected.finished f.point
    (protected_io f tail)))

let after_offer (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:parameters pub time n) (tail:N.kernel E.local) =
  Derive.kernel f.hello f.x (Check.kernel f.chains f.signature f.protected.installs f.protected.finished f.point
    (protected_io f tail))

let protected_preserves (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:parameters pub time n{Some? f.read_budget})
  (tail:N.kernel E.local{Guard.implements Check.domain tail E.project Check.spec}) :
  Lemma (Guard.implements Check.domain (Install.kernel f.protected.installs (checks f tail)) E.project Check.spec) =
  Residue.preserves tail; CFin.preserves f.client_finished (Residue.kernel tail);
  let g = drain_tools f in let io = Direct.kernel g f.open_record (widths f) f.read_budget (inner f tail) in
  introduce forall (r:N.role) (ep:E.local) (h:N.rng_history) (bs:B.bytes) (cap w:nat). Check.domain r ep ==>
    D.supported (io.drive r ep h bs cap w) (fun q -> Check.domain r q.local' /\
      Check.spec r (E.project ep) h bs cap w (Atlas.KeySchedule.ActiveTraceProjection.quantum E.project q))
  with (if Check.domain r ep then (
    Guard.at Check.domain E.project Check.spec (inner f tail) r ep h bs cap w;
    match r with | N.Server -> () | N.Client ->
    if w > 0 && Direct.waiting f.read_budget ep then (
      Direct.probe #f.read_budget ep [] 0 (B.length bs) cap;
      let q = E.client_probe ep [] 0 (B.length bs) cap in assert (Check.sound ep q);
      assert (io.drive N.Client ep h bs cap w == D.Return #(N.quantum E.local N.Client (B.length bs) cap) q))
    else if w > 0 && Direct.select n f.leaf_bound f.read_budget ep then (
      let E.Client (Atlas.KeySchedule.ActiveClientClock.Read ticks) = ep.pc in assert (E.reads ep);
      match Direct.issue g f.open_record (widths f ep) ep bs cap with
      | None -> ()
      | Some q -> Check.read ep [] bs cap (widths f ep) 1sz B.empty B.empty;
        assert (q == E.read ep [] bs cap (widths f ep) 1sz B.empty B.empty);
        assert (io.drive N.Client ep h bs cap w == D.Return #(N.quantum E.local N.Client (B.length bs) cap) q))));
  drain_preserves g io;
  Check.implements f.chains f.signature f.protected.installs f.protected.finished f.point (protected_io f tail)

let start_keys (ep:E.local{Derive.selected ep /\ Check.domain N.Client ep}) :
  Lemma (CS.handshake_start_key_share_consistent (Some?.v ep.conn.cs_model.model_handshake.hs_start)) =
  let pred (s:CS.connection_state) = match s.cs_model.model_handshake.hs_start with
    | None -> True | Some start -> CS.handshake_start_key_share_consistent start in
  let one (x y:CS.connection_state) : Lemma (pred x /\ TLS13.Spec.StateMachine.Reachability.connection_state_single_step x y ==> pred y) =
    if pred x /\ TLS13.Spec.StateMachine.Reachability.connection_state_single_step x y then (
      let d = FStar.IndefiniteDescription.indefinite_description_ghost CS.connection_delta (fun d -> CS.legal_connection_delta x d y) in
      match d.delta_event with | CS.ConnLocalEvent (CS.LocalStartHandshake start) -> ()
        | _ -> TLS13.Impl.Client.StartPreservation.model_step x.cs_model y.cs_model d.delta_event) in
  FStar.Classical.forall_intro_2 one;
  FStar.ReflexiveTransitiveClosure.stable_on_closure TLS13.Spec.StateMachine.Reachability.connection_state_single_step pred ()

let derivation_preserves (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:parameters pub time n{Some? f.read_budget})
  (tail:N.kernel E.local{Atlas.KeySchedule.X25519.realizes f.x /\ Guard.implements Check.domain tail E.project Check.spec}) :
  Lemma (Guard.implements Check.domain (after_offer f tail) E.project Check.spec) =
  protected_preserves f tail;
  let rest = Install.kernel f.protected.installs (checks f tail) in let k = after_offer f tail in
  introduce forall (r:N.role) (ep:E.local) (h:N.rng_history) (bs:B.bytes) (cap w:nat). Check.domain r ep ==>
    D.supported (k.drive r ep h bs cap w) (fun q -> Check.domain r q.local' /\
      Check.spec r (E.project ep) h bs cap w (Atlas.KeySchedule.ActiveTraceProjection.quantum E.project q))
  with (if Check.domain r ep then (
    Guard.at Check.domain E.project Check.spec rest r ep h bs cap w;
    match r with | N.Server -> () | N.Client ->
    if w > 0 && Derive.selected ep then (
      start_keys ep; let av = B.length bs in Derive.native f.hello f.x ep [] B.empty av cap;
      let q = E.client_dh f.x ep [] B.empty av cap in assert (Check.sound ep q);
      assert (k.drive N.Client ep h bs cap w == D.Return #(N.quantum E.local N.Client av cap) q))))

let rest (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:parameters pub time n) (tail:N.kernel E.local) =
  let d = A.directory bs in
  Entry.dispatcher f.reader d f.policy (Flight.dispatch d f.hello f.x f.p256 f.policy
    (Hybrid.kernel d f.hybrid f.policy (Server.kernel s bs f.protected f.policy (Offer.kernel f.profiles (after_offer f tail)))))

let kernel (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) =
  Startup.kernel pub (A.directory bs) fuel time (rest s bs f tail) f.policy f.x f.p256 ()

let client (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (ep:E.local{not (Startup.select ep)})
  (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
  Lemma (let p = f.profiles ep.conn.cs_model.model_config.config_server_name in
    (kernel s bs f fuel tail ()).drive N.Client ep hist input cap work ==
    (Setup.kernel p f.hello f.x f.protected.installs (checks f tail)).drive N.Client ep hist input cap work) = ()

let dispatch (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (name:B.bytes) :
  Lemma (OC.dispatch (f.profiles name) (kernel s bs f fuel tail ())) =
  let p = f.profiles name in let k = kernel s bs f fuel tail () in
  let next = after_offer f tail in
  Offer.dispatch f.profiles next name;
  introduce forall (ph:O.phase) (t:pos) (start:CS.handshake_start) (ep:E.local)
    (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos). OC.aligned p (P.live ph t start ep) ep ==>
    (let q = P.native p.cfg p.ser p.network ph t start ep p.parser p.clear [] input cap p.width p.other p.net p.app in
     k.drive N.Client ep h input cap work == D.Return q)
  with (if OC.aligned p (P.live ph t start ep) ep then (
    assert (Some? ep.conn.cs_model.model_handshake.hs_start);
    assert (not (Startup.select ep));
    eliminate forall (ph':O.phase) (t':pos) (start':CS.handshake_start) (ep':E.local)
      (h':N.rng_history) (i:B.bytes) (c:nat) (w:pos). OC.aligned p (P.live ph' t' start' ep') ep' ==>
      (let q = P.native p.cfg p.ser p.network ph' t' start' ep' p.parser p.clear [] i c p.width p.other p.net p.app in
       (Offer.kernel f.profiles next).drive N.Client ep' h' i c w == D.Return #(N.quantum E.local N.Client (B.length i) c) q)
    with ph t start ep h input cap work))

let prefix (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:parameters pub time n)
  (fuel:SZ.t{SZ.v fuel > 0}) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (let k = kernel s bs f fuel tail () in Sec.initialized k f.profiles /\
    (forall name. OC.dispatch (f.profiles name) k)) =
  Instance.clients_initialized pub fuel time (A.directory bs) (rest s bs f tail) f.policy f.x f.p256 () f.profiles;
  FStar.Classical.forall_intro (dispatch s bs f fuel tail ())

let domain_initialized (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (Guard.initializes Check.domain (kernel s bs f fuel tail ())) =
  let k = kernel s bs f fuel tail () in
  introduce forall name. Check.domain N.Client (k.init_client name) with (
    let cfg = TLS13.Impl.ConnectionState.Repr.configured_connection_config name pub.trust_anchors time in
    let ep = E.initial_client cfg fuel in assert (ep == k.init_client name));
  Check.initialized k

module Prod = Atlas.KeySchedule.ActiveProductionLaw
module StartServer = Atlas.KeySchedule.ActiveServerStartupInstance
module Ingress = Atlas.KeySchedule.ActiveServerHelloIngress
module Refusal = Atlas.KeySchedule.ActiveServerRefreshRefusal
module Classical = Atlas.KeySchedule.ActiveClassicalFlight
module Clock = Atlas.KeySchedule.ActiveServerClock

let production (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits) (w:N.world E.local) (i:N.sid)
  (c:N.cell E.local{w.at i == Some c /\ c.side == N.Server /\ c.live /\ Prod.selected n c.local /\
    E.synchronized c.local /\ TLS13.Impl.Server.Types.server_end_to_end_invariant c.local.conn})
  (cred:A.binding s{FStar.List.Tot.memP cred bs /\ (match c.local.conn.cs_model.model_config.config_server with
    | Some cfg -> cfg.CS.server_credential_identity == cred.leaf | _ -> False)})
  (o cap:nat{cap <= w.output_left /\ w.work_left > 0}) :
  Lemma (let av = min o (B.length c.pending) in let work = min b.per_drive w.work_left in let act = N.Drive i o cap in
    let src = Server.source s cred c.local.conn.cs_model.model_config in
    Atlas.KeySchedule.ActiveServerFinishedWrite.enabled c.local.conn /\
    (kernel s bs f fuel tail ()).drive N.Server c.local w.rng (B.take av c.pending) cap work ==
      D.Return (Prod.issue f.protected.installs f.protected.finished src.cred.verification_point c.local av cap) /\
    N.step b (kernel s bs f fuel tail ()) w act == N.drive_answer w i c av cap work act (E.server_finished_write src c.local av cap)) =
  let ep = c.local in let E.Server (Clock.Tick _) = ep.pc in let d = A.directory bs in
  assert (not (StartServer.select ep) /\ not (StartServer.awaits_hello ep) /\ not (Ingress.selected ep));
  assert (not (Refusal.selected d ep) /\ not (Classical.selected d ep) /\ not (Hybrid.selected d ep));
  let next = Offer.kernel f.profiles (after_offer f tail) in let server = Server.kernel s bs f.protected f.policy next in
  let k = kernel s bs f fuel tail () in let av = min o (B.length c.pending) in let input = B.take av c.pending in
  let work = min b.per_drive w.work_left in
  assert (k.drive N.Server ep w.rng input cap work == server.drive N.Server ep w.rng input cap work);
  N.scheduled_drive b k w i c o cap; N.scheduled_drive b server w i c o cap;
  Server.production s bs f.protected f.policy next b w i c cred o cap

module CK = Atlas.KeySchedule.ActiveClientClock
module Write = Atlas.KeySchedule.ActiveClientOfferLaw
module Peer = Atlas.KeySchedule.ActiveClientPeerLaw
module Reach = TLS13.Spec.StateMachine.Reachability
module RT = TLS13.Crypto.RandomTrace
module CT = TLS13.Impl.Client.Types
module Client = TLS13.Impl.Client

let client_finished_drive (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (ep:E.local{Accept.selected n f.leaf_bound ep /\ E.synchronized ep /\
    Reach.connection_state_consistent ep.conn}) (rng:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) (hist:RT.trace) (net:B.bytes) :
  Lemma (Client.local_action_enabled ep.conn (B.length net) 0 CT.LocalVerifyFinished /\
    (kernel s bs f fuel tail ()).drive N.Client ep rng input cap work ==
      D.Return #(N.quantum E.local N.Client (B.length input) cap) (E.client_finished ep hist net (B.length input) cap)) =
  let k = kernel s bs f fuel tail () in let E.Client (CK.Tick ticks) = ep.pc in let av = B.length input in
  let name = ep.conn.cs_model.model_config.config_server_name in let p = f.profiles name in
  assert (not (Startup.select ep)); client s bs f fuel tail () ep rng input cap work;
  assert (not (Write.quiet_drain ep) /\ not (Write.idle (SZ.v p.network) ep) /\
    not (Write.selected p.cfg (SZ.v p.network) ep) /\ not (Peer.selected ep));
  assert (not (Derive.selected ep) /\ None? (Install.selection n ep) /\ not (Sig.selected f.signature ep));
  let a = Accept.kernel f.protected.installs f.protected.finished f.point (protected_io f tail) in
  if B.length name <= f.names then assert (not (Chain.selected (TLS13.Impl.ConnectionState.Repr.configured_connection_config name pub.trust_anchors time) ep));
  assert ((checks f tail).drive N.Client ep rng input cap work == a.drive N.Client ep rng input cap work);
  let q = Accept.issue f.protected.installs f.protected.finished f.point ep av cap in
  assert (k.drive N.Client ep rng input cap work == D.Return #(N.quantum E.local N.Client av cap) q);
  Accept.native f.protected.installs f.protected.finished f.point ep hist net av cap

let acceptance (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits) (w:N.world E.local) (i:N.sid)
  (c:N.cell E.local{w.at i == Some c /\ c.side == N.Client /\ c.live /\ Accept.selected n f.leaf_bound c.local /\
    E.synchronized c.local /\ Reach.connection_state_consistent c.local.conn})
  (o cap:nat{cap <= w.output_left /\ w.work_left > 0}) (hist:RT.trace) (net:B.bytes) :
  Lemma (let av = min o (B.length c.pending) in let work = min b.per_drive w.work_left in let act = N.Drive i o cap in
    Client.local_action_enabled c.local.conn (B.length net) 0 CT.LocalVerifyFinished /\
    N.step b (kernel s bs f fuel tail ()) w act == N.drive_answer w i c av cap work act (E.client_finished c.local hist net av cap)) =
  let k = kernel s bs f fuel tail () in let av = min o (B.length c.pending) in
  client_finished_drive s bs f fuel tail () c.local w.rng (B.take av c.pending) cap (min b.per_drive w.work_left) hist net;
  N.scheduled_drive b k w i c o cap

module T = Atlas.KeySchedule.ActiveChronology
module Cut = Atlas.KeySchedule.ActiveCut

let first_result (#a:Type0) (st:T.state a) (i:N.sid) (c:N.cell a) (#av #cap:nat)
  (q:N.quantum a N.Client av cap) (out:T.state a) =
  Cut.first i out.past == (match Cut.first i st.past with | Some old -> Some old | None ->
    match Cut.accepts q.milestones with | None -> None | Some (keys,obs) ->
      Some {Cut.prior=st.past;intended=c.intended;after=q.local';keys;observed=obs})

private let receipt (#a:Type0) (k:N.kernel a) (b:N.limits) (st:T.state a) (i:N.sid)
  (c:N.cell a{st.world.at i == Some c /\ c.live /\ c.side == N.Client}) (o cap:nat{cap <= st.world.output_left /\ st.world.work_left > 0})
  (q:N.quantum a N.Client (min o (B.length c.pending)) cap) :
  Lemma (requires k.drive N.Client c.local st.world.rng (B.take (min o (B.length c.pending)) c.pending) cap
      (min b.per_drive st.world.work_left) == D.Return q)
    (ensures D.supported (T.step b k st (N.Drive i o cap)) (first_result st i c q)) =
  let av = min o (B.length c.pending) in let work = min b.per_drive st.world.work_left in let act = N.Drive i o cap in
  let t = Cut.Ran i c (B.take av c.pending) cap work q in
  let out = T.driven k st i c av cap work act q in T.driven_step b k st i o cap c;
  assert (T.step b k st act == D.Return #(T.state a) out /\ out.past == t::st.past);
  assert (Cut.first i out.past == (match Cut.first i st.past with | Some old -> Some old | None -> Cut.here i t st.past));
  match Cut.first i st.past,Cut.accepts q.milestones with | Some _,_ | None,None | None,Some _ -> ()

let first_finished (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits) (st:T.state E.local) (i:N.sid)
  (c:N.cell E.local{st.world.at i == Some c /\ c.side == N.Client /\ c.live /\ Accept.selected n f.leaf_bound c.local /\
    E.synchronized c.local /\ Reach.connection_state_consistent c.local.conn})
  (o cap:nat{cap <= st.world.output_left /\ st.world.work_left > 0}) (hist:RT.trace) (net:B.bytes) :
  Lemma (let av = min o (B.length c.pending) in let k = kernel s bs f fuel tail () in
    Client.local_action_enabled c.local.conn (B.length net) 0 CT.LocalVerifyFinished /\
    (let q = E.client_finished c.local hist net av cap in
     D.supported (T.step b k st (N.Drive i o cap)) (first_result st i c q))) =
  let k = kernel s bs f fuel tail () in let av = min o (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  client_finished_drive s bs f fuel tail () c.local st.world.rng (B.take av c.pending) cap work hist net;
  receipt k b st i c o cap (E.client_finished c.local hist net av cap)

private let io_drive (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:parameters pub time n)
  (tail:N.kernel E.local) (ep:E.local{(match ep.pc with | E.Client (CK.Drain _) | E.Client (CK.Read _) -> True | _ -> False) /\
    not (Write.quiet_drain ep) /\ not (Peer.selected ep)}) (rng:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (let p = f.profiles ep.conn.cs_model.model_config.config_server_name in
    (Setup.kernel p f.hello f.x f.protected.installs (checks f tail)).drive N.Client ep rng input cap work ==
    (protected_io f tail).drive N.Client ep rng input cap work) =
  let name = ep.conn.cs_model.model_config.config_server_name in let p = f.profiles name in
  assert (not (Write.idle (SZ.v p.network) ep) /\ not (Write.selected p.cfg (SZ.v p.network) ep));
  assert (not (Derive.selected ep) /\ None? (Install.selection n ep));
  assert ((Setup.kernel p f.hello f.x f.protected.installs (checks f tail)).drive N.Client ep rng input cap work ==
    (checks f tail).drive N.Client ep rng input cap work);
  if B.length name <= f.names then assert (not (Chain.selected (TLS13.Impl.ConnectionState.Repr.configured_connection_config name pub.trust_anchors time) ep));
  assert (not (Accept.selected n f.leaf_bound ep) /\ not (Sig.selected f.signature ep))

let first_drain (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits) (st:T.state E.local) (i:N.sid)
  (c:N.cell E.local{st.world.at i == Some c /\ c.side == N.Client /\ c.live /\ Drain.enabled n f.leaf_bound c.local /\
    E.synchronized c.local /\ Reach.connection_state_consistent c.local.conn})
  (o cap:nat{cap <= st.world.output_left /\ st.world.work_left > 0}) (hist:RT.trace) :
  Lemma (let av = min o (B.length c.pending) in let k = kernel s bs f fuel tail () in
    let q = E.client_drain c.local hist av cap in
    D.supported (T.step b k st (N.Drive i o cap)) (first_result st i c q)) =
  let ep = c.local in let k = kernel s bs f fuel tail () in
  let av = min o (B.length c.pending) in let input = B.take av c.pending in let work = min b.per_drive st.world.work_left in
  let rng = st.world.rng in let E.Client (CK.Drain ticks) = ep.pc in
  assert (not (Startup.select ep)); client s bs f fuel tail () ep rng input cap work;
  if Write.quiet_drain ep then (
    Write.drain_exact ep hist av cap;
    assert (k.drive N.Client ep rng input cap work == D.Return #(N.quantum E.local N.Client av cap) (Write.drained ep av cap));
    receipt k b st i c o cap (E.client_drain ep hist av cap))
  else (
    let d = protected_io f tail in
    io_drive f tail ep rng input cap work;
    assert (k.drive N.Client ep rng input cap work == d.drive N.Client ep rng input cap work);
    let q = Drain.issue (drain_tools f) ep av cap in
    assert (d.drive N.Client ep rng input cap work == D.Return #(N.quantum E.local N.Client av cap) q);
    Drain.native (drain_tools f) ep hist av cap;
    receipt k b st i c o cap q)

let first_read (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits) (st:T.state E.local) (i:N.sid)
  (c:N.cell E.local{st.world.at i == Some c /\ c.side == N.Client /\ c.live /\
    Direct.select n f.leaf_bound f.read_budget c.local /\ E.reads c.local})
  (o cap:nat{cap <= st.world.output_left /\ st.world.work_left > 0}) (hist:RT.trace) (net app:B.bytes) :
  Lemma (let ep = c.local in let av = min o (B.length c.pending) in let input = B.take av c.pending in
    Some? (Direct.issue (drain_tools f) f.open_record (widths f ep) ep input cap) ==>
    (let q = E.read ep hist input cap (widths f ep) 1sz net app in
     D.supported (T.step b (kernel s bs f fuel tail ()) st (N.Drive i o cap)) (first_result st i c q))) =
  let ep = c.local in let av = min o (B.length c.pending) in let input = B.take av c.pending in
  let work = min b.per_drive st.world.work_left in let rng = st.world.rng in let k = kernel s bs f fuel tail () in
  let g = drain_tools f in let E.Client (CK.Read ticks) = ep.pc in
  match Direct.issue g f.open_record (widths f ep) ep input cap with | None -> () | Some q ->
    assert (not (Startup.select ep)); client s bs f fuel tail () ep rng input cap work;
    io_drive f tail ep rng input cap work;
    assert (not (Drain.enabled n f.leaf_bound ep));
    let io = Direct.kernel g f.open_record (widths f) f.read_budget (inner f tail) in
    assert (k.drive N.Client ep rng input cap work == io.drive N.Client ep rng input cap work);
    assert (q == E.read ep hist input cap (widths f ep) 1sz net app);
    receipt k b st i c o cap q

let protected_read (#pub:N.public_setup) (#time:SZ.t) (#n:nat{TLS13.Impl.ConnectionState.Bounds.max_transcript_len + 36 <= n})
  (#count:pos) (s:U.provisioning count) (bs:list (A.binding s)) (f:parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits) (st:T.state E.local) (i:N.sid)
  (c:N.cell E.local{st.world.at i == Some c /\ c.side == N.Client /\ c.live /\
    Direct.select n f.leaf_bound f.read_budget c.local /\ E.reads c.local})
  (o cap:nat{cap <= st.world.output_left /\ st.world.work_left > 0}) (hist:RT.trace) (net app:B.bytes) :
  Lemma (let ep = c.local in let av = min o (B.length c.pending) in let input = B.take av c.pending in
    let q = E.read ep hist input cap (widths f ep) 1sz net app in
    (kernel s bs f fuel tail ()).drive N.Client ep st.world.rng input cap (min b.per_drive st.world.work_left) == D.Return q /\
    D.supported (T.step b (kernel s bs f fuel tail ()) st (N.Drive i o cap)) (first_result st i c q)) =
  let ep = c.local in let av = min o (B.length c.pending) in let input = B.take av c.pending in let rng = st.world.rng in
  let work = min b.per_drive st.world.work_left in let g = drain_tools f in
  let E.Client (CK.Read ticks) = ep.pc in
  Atlas.KeySchedule.ActiveProtectedReadCoverage.all_inputs g f.open_record (widths f ep) ep input cap;
  first_read s bs f fuel tail () b st i c o cap hist net app;
  client s bs f fuel tail () ep rng input cap work; io_drive f tail ep rng input cap work;
  let Some q = Direct.issue g f.open_record (widths f ep) ep input cap in
  assert (q == E.read ep hist input cap (widths f ep) 1sz net app)
