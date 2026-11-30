module Atlas.KeySchedule.ActiveClassicalWriterDispatch

module Q = Atlas.KeySchedule.ActivePairWriterDispatch
module J = Atlas.KeySchedule.ActivePairJointState
module Room = Atlas.KeySchedule.ActivePairWriterRoom
module V = Atlas.KeySchedule.ActivePairWriterState
module F = Atlas.KeySchedule.ServerFlightReplay
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module ST = TLS13.Impl.Server.Types
module Tail = Atlas.KeySchedule.ActivePairServerTail
module K = Atlas.KeySchedule.ActiveServerClock
module B = TLS13.Bytes

private let local (ready:bool) (kind:ST.local_event_kind) : ST.next_local_action =
  {ST.next_local_ready=ready;next_local_kind=kind;next_local_payload=ST.LocalPayloadNone}

let action (g:J.issued) (pc:V.progress)
  (ep:E.local{Room.active g.src g.alg g.kc g.ks g.handle g.ingress pc ep}) :
  GTot (a:ST.next_local_action{E.Server? ep.pc /\
    ((match ep.pc with | E.Server (K.Tick _) -> True | _ -> False) ==> Q.decision ep.conn a)}) =
  match pc with
  | V.Live w ->
    Room.ready w;
    (match w.phase with
     | V.InstallWrite -> local true ST.LocalInstallServerHandshakeTrafficKeys
     | V.InstallRead -> local true ST.LocalInstallClientHandshakeTrafficKeys
     | V.Extensions -> F.public_gate 0 ep.conn 0; local true ST.LocalSendEncryptedExtensions
     | V.Certificate -> F.public_gate 1 ep.conn 0; local true ST.LocalSendCertificate
     | V.Sign -> F.public_gate 2 ep.conn 0; local true ST.LocalSignCertificateVerify
     | V.CertificateVerify bytes ->
       F.public_gate 3 ep.conn (B.length bytes);
       let Some cv = ep.conn.cs_model.model_handshake.hs_certificate_verify in
       TLS13.Wire.Spec.lemma_certificateVerify_representable cv;
       assert (TLS13.Spec.StateMachine.legal_handshake_message ep.conn.cs_model TLS13.ConnectionLog.Sent (TLS13.Messages.CertificateVerify cv));
       local true ST.LocalSendCertificateVerify
     | V.Finished -> F.public_gate 4 ep.conn 0; local true ST.LocalSendServerFinished)
  | _ ->
    let Some t = V.tail_cursor g.ingress pc in
    match t.phase with
    | Tail.Install -> local true ST.LocalInstallServerApplicationTrafficKeys
    | Tail.Probe | Tail.Read -> local false ST.LocalStartServer

module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module N = Atlas.KeySchedule.ActiveHandshake
module Alias = Atlas.KeySchedule.ActiveAliases
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module Offer = Atlas.KeySchedule.ActiveNamedOfferLaw
module Start = Atlas.KeySchedule.ActiveServerStartupInstance
module Hello = Atlas.KeySchedule.ActiveServerHelloIngress
module Refusal = Atlas.KeySchedule.ActiveServerRefreshRefusal
module Flight = Atlas.KeySchedule.ActiveClassicalFlight
module Hybrid = Atlas.KeySchedule.ActiveHybridServerFlight
module Prod = Atlas.KeySchedule.ActiveProductionLaw
module Sig = Atlas.KeySchedule.ActiveSigningLaw
module Inst = Atlas.KeySchedule.ActiveInstallLaw
module CV = Atlas.KeySchedule.ActiveCertificateVerifyLaw
module Cert = Atlas.KeySchedule.ActiveCertificateLaw
module EE = Atlas.KeySchedule.ActiveExtensionsLaw
module Read = Atlas.KeySchedule.ActiveServerFinishedIngress
module TS = Atlas.KeySchedule.ActivePairServerTailSteps
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module CS = TLS13.Spec.StateMachine
module SZ = FStar.SizeT
module D = SSProve.Distribution

let routed (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (s:U.provisioning count) (bs:list (Alias.binding s))
  (f:EP.parameters pub time TB.limit) (fuel:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (ep:E.local{ep.conn.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent \/
    ep.conn.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloSent \/
    ep.conn.cs_model.model_control == CS.ControlHandshaking CS.HsServerEncryptedFlightSent})
  (h:N.rng_history) (input:B.bytes) (cap work:nat) :
  Lemma (let next = Offer.kernel f.profiles (EP.after_offer f tail) in
    (EP.kernel s bs f fuel tail ()).drive N.Server ep h input cap work ==
      (Server.kernel s bs f.protected f.policy next).drive N.Server ep h input cap work) =
  let d = Alias.directory bs in
  assert (not (Start.select ep) /\ not (Start.awaits_hello ep) /\ not (Hello.selected ep));
  assert (not (Refusal.selected d ep) /\ not (Flight.selected d ep) /\ not (Hybrid.selected d ep))

let after_finished (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (s:U.provisioning count) (bs:list (Alias.binding s))
  (f:EP.parameters pub time TB.limit) (fuel:SZ.t) (rest:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (d:Read.decoder) (g:J.issued) (v:Tail.cursor) (ep:E.local{TS.aligned g.alg g.kc v ep})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (let p = g.profile in let tail = Read.kernel f.protected.installs d f.mac p.width p.other rest in
    (EP.kernel s bs f fuel tail ()).drive N.Server ep h input cap work ==
      D.Return (TS.native g.alg g.kc v ep [] input cap p.width p.other B.empty B.empty)) =
  let p = g.profile in let tail = Read.kernel f.protected.installs d f.mac p.width p.other rest in
  let next = Offer.kernel f.profiles (EP.after_offer f tail) in
  let k = EP.kernel s bs f fuel tail () in let n = B.length input in
  routed s bs f fuel tail () ep h input cap work;
  assert (not (Prod.selected TB.limit ep) /\ not (CV.selected ep) /\ not (Cert.selected ep) /\ not (EE.selected ep));
  (match Server.route bs ep with | None -> () | Some b ->
    let src = Server.source s b ep.conn.cs_model.model_config in assert (not (Sig.selected TB.limit src ep)));
  assert (k.drive N.Server ep h input cap work == (Inst.dispatch f.protected.installs next).drive N.Server ep h input cap work);
  match v.phase with
  | Tail.Install ->
    assert (Inst.selected TB.limit ep);
    Inst.native f.protected.installs ep n cap
  | Tail.Probe | Tail.Read ->
    assert (not (Inst.selected TB.limit ep) /\ Read.selected ep.conn);
    introduce exists (s:TLS13.Crypto.Spec.secret). Atlas.KeySchedule.ServerInput.reading ep.conn ep.conn.cs_model.model_record.record_read.alg 0 s with g.kc and ();
    assert (Read.handled d ep.conn);
    Atlas.KeySchedule.ActiveClientResidueLaw.server tail ep h input cap work;
    assert (next.drive N.Server ep h input cap work == tail.drive N.Server ep h input cap work);
    (match v.phase with | Tail.Probe -> assert (Read.probe ep n cap == E.server_probe ep n cap)
     | Tail.Read -> Read.native f.protected.installs d f.mac g.alg g.kc ep input cap p.width p.other [] B.empty B.empty)
