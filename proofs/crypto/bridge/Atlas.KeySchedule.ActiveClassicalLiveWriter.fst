module Atlas.KeySchedule.ActiveClassicalLiveWriter

friend Atlas.KeySchedule.ActiveTranscriptBounds

module J = Atlas.KeySchedule.ActivePairJointState
module V = Atlas.KeySchedule.ActivePairWriterState
module Room = Atlas.KeySchedule.ActivePairWriterRoom
module Q = Atlas.KeySchedule.ActivePairWriterDispatch
module Dsp = Atlas.KeySchedule.ActiveClassicalWriterDispatch
module K = Atlas.KeySchedule.ActivePairInstalledKernel
module Sign = Atlas.KeySchedule.ActiveBufferedSigner
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module Offer = Atlas.KeySchedule.ActiveNamedOfferLaw
module Alias = Atlas.KeySchedule.ActiveAliases
module U = Atlas.KeySchedule.ActiveCredentialUnion
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Inst = Atlas.KeySchedule.ActiveInstallLaw
module Prod = Atlas.KeySchedule.ActiveProductionLaw
module Sig = Atlas.KeySchedule.ActiveSigningLaw
module CV = Atlas.KeySchedule.ActiveCertificateVerifyLaw
module Cert = Atlas.KeySchedule.ActiveCertificateLaw
module EE = Atlas.KeySchedule.ActiveExtensionsLaw
module Src = Atlas.KeySchedule.ActiveAuthBranches
module RNG = Atlas.KeySchedule.RandomTrace
module N = Atlas.KeySchedule.ActiveHandshake
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module L = FStar.List.Tot
module D = SSProve.Distribution
module SZ = FStar.SizeT

let bounded (ep:E.local{TLS13.Impl.Server.Types.server_end_to_end_invariant ep.conn /\
  B.length ep.conn.cs_model.model_handshake.hs_transcript + 36 <= TB.limit /\
  Some? ep.conn.cs_model.model_handshake.hs_client_hello /\ Some? ep.conn.cs_model.model_handshake.hs_server_hello}) :
  Lemma (Prod.bounded TB.limit ep.conn.cs_model.model_handshake) =
  let hs = ep.conn.cs_model.model_handshake in
  let Some ch = hs.hs_client_hello in let Some sh = hs.hs_server_hello in
  Atlas.KeySchedule.ActiveHelloBuffers.reachable ep.conn;
  TB.message (TLS13.Messages.ClientHello ch); TB.message (TLS13.Messages.ServerHello sh)

let live (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (s:U.provisioning count) (bs:list (Alias.binding s))
  (f:EP.parameters pub time TB.limit) (fuel:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (g:J.issued) (t:K.tools g) (w:V.writer)
  (ep:Sign.endpoint{Room.active g.src g.alg g.kc g.ks g.handle g.ingress (V.Live w) ep})
  (cred:Alias.binding s{L.memP cred bs /\ (match g.src.cfg.config_server with | Some cfg ->
    cfg.CS.server_credential_identity == cred.leaf | _ -> False) /\ g.src.cred == Alias.credential cred})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) (cv:Sig.input TB.limit) :
  Lemma (let act = Dsp.action g (V.Live w) ep in let op = Q.writer_op w.phase in
    Q.select ep act == Some op /\ Q.enabled g.src t.chain ep op /\
    (EP.kernel s bs f fuel tail ()).drive N.Server ep h input cap work ==
      Q.drive g.src t.chain ep op input cap [] g.profile.width g.profile.other B.empty B.empty cv (f.policy h 32)) =
  Room.ready w;
  let act = Dsp.action g (V.Live w) ep in Q.writer g.src g.alg g.kc g.ks g.handle g.ingress w ep act t.chain;
  let next = Offer.kernel f.profiles (EP.after_offer f tail) in let k = EP.kernel s bs f fuel tail () in
  let writes = Server.writes f.protected next in let n = B.length input in
  Dsp.routed s bs f fuel tail () ep h input cap work;
  Server.bound_route s bs cred ep;
  let Some b = Server.route bs ep in
  let actual = Server.source s b ep.conn.cs_model.model_config in
  let route = Prod.kernel f.protected.installs f.protected.finished actual.cred.verification_point
    (Sig.kernel f.protected.signing actual f.policy writes) in
  assert (k.drive N.Server ep h input cap work == route.drive N.Server ep h input cap work);
  match w.phase with
  | V.Finished ->
    bounded ep; assert (Prod.selected TB.limit ep);
    Prod.native f.protected.installs f.protected.finished g.src ep n cap
  | V.Sign ->
    Sig.offered g.src.cfg.config_signature_schemes TLS13.Types.Ecdsa_secp256r1_sha256;
    assert (not (Prod.selected TB.limit ep) /\ Sig.selected TB.limit g.src ep);
    assert (k.drive N.Server ep h input cap work == Sig.law f.protected.signing actual ep w.ticks n cap (f.policy h 32));
    Atlas.KeySchedule.ActiveSigningDispatchExact.same_credential f.protected.signing actual g.src ep w.ticks n cap (f.policy h 32);
    Atlas.KeySchedule.ActiveSigningDispatchExact.exact f.protected.signing cv g.src ep w.ticks t.chain n cap (f.policy h 32);
    assert (ep.pc == E.Server (Atlas.KeySchedule.ActiveServerClock.Tick w.ticks));
    assert (Q.drive g.src t.chain ep Q.Sign input cap [] g.profile.width g.profile.other B.empty B.empty cv (f.policy h 32)
      == Sign.native ep w.ticks g.src t.chain n cap (Atlas.KeySchedule.ActiveServerSignQuantum.concrete ep.conn w.ticks n cap) cv (f.policy h 32))
      by (FStar.Tactics.norm [delta_only [`%Q.drive];iota;zeta]; FStar.Tactics.smt ())
  | _ ->
    assert (not (Prod.selected TB.limit ep) /\ not (Sig.selected TB.limit g.src ep));
    assert (k.drive N.Server ep h input cap work == writes.drive N.Server ep h input cap work);
    (match w.phase with
     | V.InstallRead | V.InstallWrite ->
       assert (not (CV.selected ep) /\ not (Cert.selected ep) /\ not (EE.selected ep) /\ Inst.selected TB.limit ep);
       Inst.native f.protected.installs ep n cap
     | V.Extensions -> assert (not (CV.selected ep) /\ not (Cert.selected ep) /\ EE.selected ep);
       EE.native f.protected.extensions g.src ep n cap
     | V.Certificate -> assert (not (CV.selected ep) /\ Cert.selected ep); Cert.native f.protected.certificate g.src ep n cap
     | V.CertificateVerify _ -> assert (CV.selected ep); CV.native f.protected.verify g.src ep n cap)
