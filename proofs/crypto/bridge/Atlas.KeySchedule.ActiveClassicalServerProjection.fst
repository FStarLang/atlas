module Atlas.KeySchedule.ActiveClassicalServerProjection

module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module W = Atlas.KeySchedule.ActiveServerWriteProjection
module In = Atlas.KeySchedule.ActiveServerIngressProjection
module Src = Atlas.KeySchedule.ActiveSigningSource
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module D = SSProve.Distribution
module P = Atlas.KeySchedule.ActiveTraceProjection
module Start = Atlas.KeySchedule.ActiveServerStartupInstance
module Reader = Atlas.KeySchedule.ActiveServerHelloIngress
module Ref = Atlas.KeySchedule.ActiveServerRefreshRefusal
module F = Atlas.KeySchedule.ActiveClassicalFlight
module H = Atlas.KeySchedule.ActiveHybridServerFlight
module BR = Atlas.KeySchedule.ActiveBufferedRefresh
module Flight = Atlas.KeySchedule.ActiveServerFlightLaw
module Prod = Atlas.KeySchedule.ActiveProductionLaw
module Sign = Atlas.KeySchedule.ActiveSigningLaw
module BS = Atlas.KeySchedule.ActiveBufferedSigner
module CV = Atlas.KeySchedule.ActiveCertificateVerifyLaw
module Cert = Atlas.KeySchedule.ActiveCertificateLaw
module EE = Atlas.KeySchedule.ActiveExtensionsLaw
module Install = Atlas.KeySchedule.ActiveInstallLaw
module Alias = Atlas.KeySchedule.ActiveAliases
module U = Atlas.KeySchedule.ActiveCredentialUnion
module SZ = FStar.SizeT
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module Birth = Atlas.KeySchedule.ActiveSessionStart
module Startup = Atlas.KeySchedule.ActiveEndpointStartup
module X = Atlas.KeySchedule.X25519
module EC = Atlas.KeySchedule.ClientHelloSampling

let bound (v:N.kernel CS.connection_state) (ep:E.local) (src:Auth.source) =
  Src.installed v src /\ ep.conn.cs_model.model_config == src.cfg

let domain (v:N.kernel CS.connection_state) (r:N.role) (ep:E.local) =
  W.domain r ep /\ (r == N.Server /\ E.status ep.pc == N.Running ==> exists src. bound v ep src)

private let receipt (ep:E.local) (src:Auth.source) (#av #cap:nat) (q:N.quantum E.local N.Server av cap) =
  W.domain N.Server q.local' /\ q.outcome == E.status q.local'.pc /\ Src.acts src ep.conn (P.quantum E.project q)

private let post (v:N.kernel CS.connection_state) (ep:E.local) (#av #cap:nat) (q:N.quantum E.local N.Server av cap) =
  domain v N.Server q.local' /\ (forall src. bound v ep src ==> Src.acts src ep.conn (P.quantum E.project q))

private let collect (v:N.kernel CS.connection_state) (ep:E.local) (#av #cap:nat) (d:D.dist (N.quantum E.local N.Server av cap))
  (src:Auth.source{bound v ep src}) :
  Lemma (requires forall other. bound v ep other ==> D.supported d (receipt ep other))
    (ensures D.supported d (post v ep)) =
  let p (other:Auth.source) (q:N.quantum E.local N.Server av cap) = bound v ep other ==> receipt ep other q in
  let one (other:Auth.source) : Lemma (D.supported d (p other)) =
    if bound v ep other then D.supported_mono d (receipt ep other) (p other) else D.supported_all d (p other) in
  FStar.Classical.forall_intro one; W.all_sources d p;
  let each (q:N.quantum E.local N.Server av cap) : Lemma ((forall other. p other q) ==> post v ep q) =
    if (forall other. p other q) then (
      assert (receipt ep src q);
      if q.outcome == N.Running then (
        assert (q.local'.conn.cs_model.model_config == src.cfg);
        introduce exists other. bound v q.local' other with src and ())) in
  FStar.Classical.forall_intro each; D.supported_mono d (fun q -> forall other. p other q) (post v ep)

private let handled (#n:nat) (#count:pos) (s:U.provisioning count) (bs:list (Alias.binding s)) (ep:E.local) =
  let dir = Alias.directory bs in
  Start.select ep || Start.awaits_hello ep || Reader.selected ep || Ref.selected dir ep || F.selected dir ep || H.selected dir ep ||
  (match Flight.route bs ep with | None -> false | Some b ->
    Prod.selected n ep || Sign.selected n (Flight.source s b ep.conn.cs_model.model_config) ep) ||
  CV.selected ep || Cert.selected ep || EE.selected ep || Install.selected n ep

private let action (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count) (bs:list (Alias.binding s))
  (f:EP.parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local{X.realizes f.x /\ EC.realizes_p256 f.p256})
  (_:unit{not TLS13.KEX.client_offers_hybrid})
  (v:N.kernel CS.connection_state{v.credentials == Alias.directory bs /\ W.configured v})
  (ep:E.local{W.domain N.Server ep /\ handled #n s bs ep}) (src:Auth.source{bound v ep src})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (let k = EP.kernel s bs f fuel tail () in D.supported (k.drive N.Server ep h input cap work) (receipt ep src)) =
  let av = B.length input in let k = EP.kernel s bs f fuel tail () in let d = k.drive N.Server ep h input cap work in
  let dir = Alias.directory bs in let g = f.protected in
  if Start.select ep then (In.start v ep av cap; assert (d == D.Return (Start.issue ep av cap)))
  else if Start.awaits_hello ep then (In.probe v ep av cap; assert (d == D.Return (Start.probe ep av cap)))
  else if Reader.selected ep then (In.read v f.reader ep input cap; assert (d == D.Return (Reader.issue f.reader ep input cap)))
  else if Ref.selected dir ep then (
    let law = Ref.law f.policy h ep av cap work in assert (d == law); In.refusal v dir ep f.policy h av cap work;
    D.supported_mono d (In.post v ep) (receipt ep src))
  else if F.selected dir ep then (
    let law = F.law dir f.hello f.x f.p256 f.policy h ep av cap work in assert (d == law);
    In.classical v dir f.hello f.x f.p256 ep src f.policy h av cap work; D.supported_mono d (BR.witnessed src ep) (receipt ep src))
  else if H.selected dir ep then (
    let law = H.law dir f.hybrid f.policy h ep av cap work in assert (d == law);
    In.hybrid v dir f.hybrid ep src f.policy h av cap work; D.supported_mono d (BR.witnessed src ep) (receipt ep src))
  else (
    let rest = Atlas.KeySchedule.ActiveNamedOfferLaw.kernel f.profiles (EP.after_offer f tail) in
    let flight = Flight.kernel s bs g f.policy rest in
    assert (d == flight.drive N.Server ep h input cap work);
    W.installed_route s bs v ep src; let Some b = Flight.route bs ep in let route = Flight.source s b ep.conn.cs_model.model_config in
    let writes = Flight.writes g rest in
    let sigs = Sign.kernel g.signing route f.policy writes in
    let prod = Prod.kernel g.installs g.finished route.cred.verification_point sigs in
    assert (flight.drive N.Server ep h input cap work == prod.drive N.Server ep h input cap work);
    if Prod.selected n ep then (
      W.finished g route ep src av cap; assert (d == D.Return (Prod.issue g.installs g.finished route.cred.verification_point ep av cap)))
    else (assert (prod.drive N.Server ep h input cap work == sigs.drive N.Server ep h input cap work);
    if Sign.selected n route ep then (
      let law = Sign.issue g.signing route ep av cap work (f.policy h 32) in assert (d == law);
      W.selected_signing g.signing route src ep av cap work (f.policy h 32); D.supported_mono d (BS.witnessed ep src) (receipt ep src))
    else (assert (sigs.drive N.Server ep h input cap work == writes.drive N.Server ep h input cap work);
    if CV.selected ep || Cert.selected ep || EE.selected ep then (
      W.write g ep src av cap;
      let q:N.quantum E.local N.Server av cap = if CV.selected ep then CV.issue g.verify ep av cap
        else if Cert.selected ep then Cert.issue g.certificate ep av cap else EE.issue g.extensions ep av cap in
      assert (d == D.Return q))
    else (
      assert (Install.selected n ep /\ Atlas.KeySchedule.ActiveServerInstallStep.enabled ep.conn);
      Install.native g.installs ep av cap; let q = E.server_install ep av cap in assert (d == D.Return q)))))

private let client_layers (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:EP.parameters pub time n)
  (tail:N.kernel E.local) (ep:E.local) (h:N.rng_history) (input:B.bytes) (cap w:nat) :
  Lemma ((Atlas.KeySchedule.ActiveNamedOfferLaw.kernel f.profiles (EP.after_offer f tail)).drive N.Server ep h input cap w ==
    tail.drive N.Server ep h input cap w) = ()

let projection (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count) (bs:list (Alias.binding s))
  (f:EP.parameters pub time n) (fuel:SZ.t)
  (v:N.kernel CS.connection_state{v.credentials == Alias.directory bs /\ W.configured v})
  (tail:N.kernel E.local{X.realizes f.x /\ EC.realizes_p256 f.p256 /\
    Guard.implements (domain v) tail E.project (Src.contract v)})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (Guard.implements (domain v) (EP.kernel s bs f fuel tail ()) E.project (Src.contract v)) =
  let k = EP.kernel s bs f fuel tail () in
  let expected (r:N.role) (ep:E.local) (h:N.rng_history) (bs:B.bytes) (cap w:nat) (q:N.quantum E.local r (B.length bs) cap) =
    domain v r q.local' /\ Src.contract v r (E.project ep) h bs cap w (P.quantum E.project q) in
  let server (ep:E.local{domain v N.Server ep}) (h:N.rng_history) (input:B.bytes) (cap w:nat) :
    Lemma (D.supported (k.drive N.Server ep h input cap w) (expected N.Server ep h input cap w)) =
    let d = k.drive N.Server ep h input cap w in
    if w > 0 && handled #n s bs ep then (
      (match ep.pc with | E.Client _ -> () | E.Server pc ->
        (match pc with | Atlas.KeySchedule.ActiveServerClock.Stop _ | _ -> ()));
      assert (E.status ep.pc == N.Running);
      eliminate exists src. bound v ep src with (
        let one (other:Auth.source) : Lemma (bound v ep other ==> D.supported d (receipt ep other)) =
          if bound v ep other then action s bs f fuel tail () v ep other h input cap w in
        FStar.Classical.forall_intro one; collect v ep d src;
        D.supported_mono d (post v ep) (expected N.Server ep h input cap w)))
    else (
      let rest = Atlas.KeySchedule.ActiveNamedOfferLaw.kernel f.profiles (EP.after_offer f tail) in
      let flight = Flight.kernel s bs f.protected f.policy rest in
      let writes = Flight.writes f.protected rest in
      assert (d == flight.drive N.Server ep h input cap w);
      (match Flight.route bs ep with
       | None -> ()
       | Some b ->
         let route = Flight.source s b ep.conn.cs_model.model_config in
         let sigs = Sign.kernel f.protected.signing route f.policy writes in
         let prod = Prod.kernel f.protected.installs f.protected.finished route.cred.verification_point sigs in
         assert (flight.drive N.Server ep h input cap w == prod.drive N.Server ep h input cap w);
         assert (prod.drive N.Server ep h input cap w == sigs.drive N.Server ep h input cap w));
      assert (d == writes.drive N.Server ep h input cap w);
      assert (writes.drive N.Server ep h input cap w == rest.drive N.Server ep h input cap w);
      client_layers f tail ep h input cap w;
      assert (rest.drive N.Server ep h input cap w == tail.drive N.Server ep h input cap w);
      assert (d == tail.drive N.Server ep h input cap w);
      Guard.at (domain v) E.project (Src.contract v) tail N.Server ep h input cap w;
      D.supported_mono d (fun q -> domain v N.Server q.local' /\
        Src.contract v N.Server (E.project ep) h input cap w (P.quantum E.project q)) (expected N.Server ep h input cap w)) in
  let all = introduce forall (r:N.role) (ep:E.local) (h:N.rng_history) (input:B.bytes) (cap w:nat). domain v r ep ==>
    D.supported (k.drive r ep h input cap w)
      (fun q -> domain v r q.local' /\ Src.contract v r (E.project ep) h input cap w (P.quantum E.project q))
    with introduce _ ==> _ with (
      (match r as side returns squash (domain v side ep ==> D.supported (k.drive side ep h input cap w) (expected side ep h input cap w)) with
      | N.Client -> D.supported_all (k.drive N.Client ep h input cap w) (expected N.Client ep h input cap w)
      | N.Server -> if domain v N.Server ep then server ep h input cap w);
      D.supported_mono (k.drive r ep h input cap w) (expected r ep h input cap w)
        (fun q -> domain v r q.local' /\ Src.contract v r (E.project ep) h input cap w (P.quantum E.project q))) in
  assert (Guard.implements (domain v) k E.project (Src.contract v)) by
    (FStar.Tactics.norm [delta_only [`%Guard.implements]]; FStar.Tactics.exact (quote all))

let initialized (fuel time:SZ.t) (pub:N.public_setup)
  (k:N.kernel E.local{Atlas.KeySchedule.ActiveCredentialScheduler.initializes k (Init.init fuel time pub) /\
    Atlas.KeySchedule.ActiveClassicalPreplay.bounded_directory k.credentials})
  (v:N.kernel CS.connection_state{P.setup E.project k v}) :
  Lemma (Guard.initializes (domain v) k /\ W.configured v) =
  W.setup fuel time pub k v; Init.provision fuel time pub k v;
  introduce forall (c:N.cell E.local) nm. Birth.from k c nm ==> domain v c.side c.local with introduce _ ==> _ with (
    assert (W.domain c.side c.local);
    match c.side,N.lookup nm k.credentials with | N.Client,_ -> () | N.Server,None -> false_elim ()
    | N.Server,Some cred ->
      assert (Src.initializer v nm cred);
      eliminate exists (src:Auth.source). src.cred == cred /\ v.init_server nm cred == CS.initial src.cfg with (
        assert (E.project c.local == CS.initial src.cfg);
        introduce exists name. N.lookup name v.credentials == Some src.cred /\ v.init_server name src.cred == CS.initial src.cfg
          with nm and ();
        introduce exists other. bound v c.local other with src and ()))
