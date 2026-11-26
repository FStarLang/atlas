module Atlas.KeySchedule.ActiveEndpointInterpreter

module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Start = Atlas.KeySchedule.ActiveEndpointStartup
module Server = Atlas.KeySchedule.ActiveServerStartupInstance
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module W = Atlas.KeySchedule.ActiveWriteInterpreter
module Client = Atlas.KeySchedule.ActiveClientInterpreter
module Flight = Atlas.KeySchedule.ActiveFlightInterpreter
module Refresh = Atlas.KeySchedule.ActiveRefreshInterpreter
module K = Atlas.KeySchedule.ActiveServerFlightLaw
module N = Atlas.KeySchedule.ActiveHandshake
module U = Atlas.KeySchedule.ActiveCredentialUnion
module A = Atlas.KeySchedule.ActiveAliases
module S = Atlas.KeySchedule.ActiveCredentialScheduler
module M = Atlas.KeySchedule.ActiveOnlineReport
module Audit = Atlas.KeySchedule.ActiveSigningAudit
module T = Atlas.KeySchedule.ActiveTranscriptBounds
module Bind = Atlas.KeySchedule.ActiveLiveBinding
module Live = Atlas.KeySchedule.ActiveLiveSource
module Dom = Atlas.KeySchedule.ActiveServerWriteProjection
module X = Atlas.KeySchedule.X25519
module P = Atlas.KeySchedule.ClientHelloSampling
module V = Atlas.KeySchedule.ClientSignature
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module D = SSProve.Distribution
module SZ = FStar.SizeT
module L = FStar.List.Tot

let startup (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:EP.parameters pub time n)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) : W.ordinary =
  fun r ep h bytes cap work ->
    match r as side returns (option (d:N.law (N.quantum E.local side (B.length bytes) cap){
      D.supported d (fun q -> q.attempts == [] \/ side == N.Client)})) with
    | N.Client -> if Start.select ep then (
        Start.ready ep;
        let d = E.client_start ep f.policy h f.x f.p256 (B.length bytes) cap in
        D.supported_all d (fun q -> q.attempts == [] \/ N.Client == N.Client); Some d) else None
    | N.Server -> if Server.select ep then Some (D.Return (Server.issue ep (B.length bytes) cap))
      else if Server.awaits_hello ep then Some (D.Return (Server.probe ep (B.length bytes) cap)) else None

private let starts (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:EP.parameters pub time n)
  (d:N.directory) (fuel:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (W.dispatches (startup f ()) (Start.kernel pub d fuel time tail f.policy f.x f.p256 ()) tail) =
  let k = Start.kernel pub d fuel time tail f.policy f.x f.p256 () in
  introduce forall (r:N.role) ep h bytes cap (w:pos). k.drive r ep h bytes cap w ==
    (match startup f () r ep h bytes cap w with | Some dist -> dist | None -> tail.drive r ep h bytes cap w)
  with (match r with | N.Client -> if Start.select ep then Start.ready ep
    | N.Server -> if Server.select ep then () else if Server.awaits_hello ep then () else ())

let run (#pub:N.public_setup) (#time:SZ.t) (#c:pos) (f:EP.parameters pub time T.limit)
  (names:list (S.published c)) (xs:list Refresh.leaf) (client:Client.client_drive) (rest:M.drive E.local c)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) : M.drive E.local c =
  W.drive (startup f ()) (W.drive (Refresh.op xs f.reader f.hello f.hybrid f.x f.p256 f.policy)
    (Flight.drive names f.protected f.policy (W.drive (Client.op f client) rest)))

let law (#pub:N.public_setup) (#time:SZ.t) (#c:pos) (s:U.provisioning c) (bs:list (A.binding s))
  (f:EP.parameters pub time T.limit) (fuel:SZ.t) (client:Client.client_drive)
  (tail:N.kernel E.local{Client.matches client tail})
  (spec:N.kernel CS.connection_state{spec.credentials == A.directory bs /\ Dom.configured spec})
  (guard:Bind.binding E.local{forall r p x. guard r p x ==> Live.guard E.project spec r p x})
  (v:V.verifier) (rest:M.drive E.local c{M.raw_law guard s tail f.protected.signing v (Audit.signed s) rest})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (M.raw_law guard s (EP.kernel s bs f fuel tail ()) f.protected.signing v (Audit.signed s)
    (run f (L.map (S.publish s) bs) (Refresh.leaves (A.directory bs)) client rest ())) =
  let names = L.map (S.publish s) bs in let dir = A.directory bs in let xs = Refresh.leaves dir in
  let c_op = Client.op f client in let c_k = Client.client f tail in let c_run = W.drive c_op rest in
  Client.law f client tail; W.lift guard s f.protected.signing v c_op tail c_k rest;
  let flight = K.kernel s bs f.protected f.policy c_k in let flight_run = Flight.drive names f.protected f.policy c_run in
  Flight.law s bs spec guard f.protected f.policy v c_k c_run;
  let ingress = Refresh.op xs f.reader f.hello f.hybrid f.x f.p256 f.policy in let next = EP.rest s bs f tail in
  Refresh.law dir f.reader f.hello f.hybrid f.x f.p256 f.policy flight;
  W.lift guard s f.protected.signing v ingress flight next flight_run;
  starts f dir fuel next (); W.lift guard s f.protected.signing v (startup f ()) next (EP.kernel s bs f fuel tail ()) (W.drive ingress flight_run)

let audit (#pub:N.public_setup) (#time:SZ.t) (#c:pos) (s:U.provisioning c) (bs:list (A.binding s))
  (f:EP.parameters pub time T.limit) (fuel:SZ.t) (client:Client.client_drive)
  (tail:N.kernel E.local{Client.matches client tail /\ Audit.fits_kernel tail})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (let k = EP.kernel s bs f fuel tail () in
    Atlas.KeySchedule.ActiveAuditCut.local s k (Atlas.KeySchedule.ActiveAuditCut.raw (Audit.signed s))) =
  let c_k = Client.client f tail in Client.law f client tail; W.fits (Client.op f client) tail c_k;
  let flight = K.kernel s bs f.protected f.policy c_k in
  Atlas.KeySchedule.ActiveFlightAudit.fits s bs f.protected f.policy c_k;
  let dir = A.directory bs in let ingress = Refresh.op (Refresh.leaves dir) f.reader f.hello f.hybrid f.x f.p256 f.policy in
  let next = EP.rest s bs f tail in Refresh.law dir f.reader f.hello f.hybrid f.x f.p256 f.policy flight;
  W.fits ingress flight next; starts f dir fuel next ();
  let k = EP.kernel s bs f fuel tail () in W.fits (startup f ()) next k; Audit.local s k
