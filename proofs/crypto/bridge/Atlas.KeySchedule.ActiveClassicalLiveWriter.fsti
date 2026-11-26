module Atlas.KeySchedule.ActiveClassicalLiveWriter

module J = Atlas.KeySchedule.ActivePairJointState
module V = Atlas.KeySchedule.ActivePairWriterState
module Room = Atlas.KeySchedule.ActivePairWriterRoom
module Q = Atlas.KeySchedule.ActivePairWriterDispatch
module Dsp = Atlas.KeySchedule.ActiveClassicalWriterDispatch
module K = Atlas.KeySchedule.ActivePairInstalledKernel
module Sign = Atlas.KeySchedule.ActiveBufferedSigner
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module Alias = Atlas.KeySchedule.ActiveAliases
module U = Atlas.KeySchedule.ActiveCredentialUnion
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Sig = Atlas.KeySchedule.ActiveSigningLaw
module N = Atlas.KeySchedule.ActiveHandshake
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module L = FStar.List.Tot
module SZ = FStar.SizeT

val live (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (s:U.provisioning count) (bs:list (Alias.binding s))
  (f:EP.parameters pub time TB.limit) (fuel:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (g:J.issued) (t:K.tools g) (w:V.writer)
  (ep:Sign.endpoint{Room.active g.src g.alg g.kc g.ks g.handle g.ingress (V.Live w) ep})
  (cred:Alias.binding s{L.memP cred bs /\ (match g.src.cfg.config_server with | Some cfg ->
    cfg.CS.server_credential_identity == cred.leaf | _ -> False) /\ g.src.cred == Alias.credential cred})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) (cv:Sig.input TB.limit) :
  Lemma (let act = Dsp.action g (V.Live w) ep in let op = Q.writer_op w.phase in
    Q.select ep act == Some op /\ Q.enabled g.src t.chain ep op /\
    (EP.kernel s bs f fuel tail ()).drive N.Server ep h input cap work ==
      Q.drive g.src t.chain ep op input cap [] g.profile.width g.profile.other B.empty B.empty cv (f.policy h 32))
