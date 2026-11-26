module Atlas.KeySchedule.ActiveServerFinishedInterpreter

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveServerClock
module Read = Atlas.KeySchedule.ActiveServerFinishedIngress
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Client = Atlas.KeySchedule.ActiveClientInterpreter
module W = Atlas.KeySchedule.ActiveWriteInterpreter
module Audit = Atlas.KeySchedule.ActiveSigningAudit
module M = Atlas.KeySchedule.ActiveOnlineReport
module Bind = Atlas.KeySchedule.ActiveLiveBinding
module U = Atlas.KeySchedule.ActiveCredentialUnion
module V = Atlas.KeySchedule.ClientSignature
module T = Atlas.KeySchedule.ActiveTranscriptBounds
module D = SSProve.Distribution
module B = TLS13.Bytes
module SZ = FStar.SizeT

let op (#pub:N.public_setup) (#time:SZ.t) (f:EP.parameters pub time T.limit) (d:Read.decoder)
  (width:nat -> nat) (other:SZ.t{SZ.v other > 0}) : W.ordinary =
  fun r ep _ input cap _ ->
    match r as side returns (option (law:N.law (N.quantum E.local side (B.length input) cap){
      D.supported law (fun q -> q.attempts == [] \/ side == N.Client)})) with
    | N.Client -> None
    | N.Server -> if not (Read.handled d ep.conn) then None else match ep.pc with
      | E.Server (K.Tick t) -> if t > 0 then Some (D.Return (Read.probe ep (B.length input) cap)) else None
      | E.Server (K.Read _) -> Some (D.Return (Read.issue f.protected.installs d f.mac ep input cap width other))
      | _ -> None

let interpret (#pub:N.public_setup) (#time:SZ.t) (f:EP.parameters pub time T.limit) (d:Read.decoder)
  (width:nat -> nat) (other:SZ.t{SZ.v other > 0}) (client:Client.client_drive)
  (tail:N.kernel E.local{Client.matches client tail /\ Audit.fits_kernel tail})
  (#c:pos) (guard:Bind.binding E.local) (s:U.provisioning c) (v:V.verifier)
  (rest:M.drive E.local c{M.raw_law guard s tail f.protected.signing v (Audit.signed s) rest}) :
  Lemma (let k = Read.kernel f.protected.installs d f.mac width other tail in
    Client.matches client k /\ Audit.fits_kernel k /\
    M.raw_law guard s k f.protected.signing v (Audit.signed s) (W.drive (op f d width other) rest)) =
  let k = Read.kernel f.protected.installs d f.mac width other tail in let selected = op f d width other in
  introduce forall (r:N.role) ep h input cap (work:pos). k.drive r ep h input cap work ==
    (match selected r ep h input cap work with | Some dist -> dist | None -> tail.drive r ep h input cap work)
  with (match r with | N.Client -> () | N.Server -> if Read.handled d ep.conn then match ep.pc with
    | E.Server (K.Tick t) -> if t > 0 then () else ()
    | E.Server (K.Read _) | _ -> ());
  W.fits selected tail k;
  W.lift guard s f.protected.signing v selected tail k rest

module Server = Atlas.KeySchedule.ActiveClassicalServerProjection
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module Source = Atlas.KeySchedule.ActiveSigningSource
module P = Atlas.KeySchedule.ActiveTraceProjection
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module Offer = Atlas.KeySchedule.ActiveClientOfferProjection
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module Input = Atlas.KeySchedule.ServerInput

private let routed (#pub:N.public_setup) (#time:SZ.t) (f:EP.parameters pub time T.limit) (d:Read.decoder)
  (width:nat -> nat) (other:SZ.t{SZ.v other > 0}) (v:N.kernel CS.connection_state)
  (ep:E.local{Server.domain v N.Server ep /\ Read.handled d ep.conn})
  (input:B.bytes) (cap:nat) (h:N.rng_history) (work:pos) :
  Lemma (match op f d width other N.Server ep h input cap work with | None -> True | Some law ->
    D.supported law (fun q -> Server.domain v N.Server q.local' /\
      Source.contract v N.Server (E.project ep) h input cap work (P.quantum E.project q))) =
  let alg = ep.conn.cs_model.model_record.record_read.alg in
  assert (not (TLS13.Impl.Server.Schedule.local_available ep.conn));
  let post (q:N.quantum E.local N.Server (B.length input) cap) = Server.domain v N.Server q.local' /\
    Source.contract v N.Server (E.project ep) h input cap work (P.quantum E.project q) in
  match ep.pc with
  | E.Server (K.Tick t) -> if t > 0 then (
    let q = E.server_probe ep (B.length input) cap in
    assert (Read.probe ep (B.length input) cap == q);
    assert (E.status ep.pc == N.Running /\ post q))
  | E.Server (K.Read t) ->
    assert (E.reads ep /\ E.status ep.pc == N.Running);
    eliminate exists (secret:C.secret). Input.reading ep.conn alg 0 secret with (
      Read.native f.protected.installs d f.mac alg secret ep input cap width other [] B.empty B.empty;
      let q = E.read ep [] input cap width other B.empty B.empty in
      if q.outcome == N.Running then
        eliminate exists src. Server.bound v ep src with (
          assert (Source.acts src ep.conn (P.quantum E.project q));
          introduce exists src'. Server.bound v q.local' src' with src and ());
      assert (post q))
  | _ -> ()

let projections (#pub:N.public_setup) (#time:SZ.t) (f:EP.parameters pub time T.limit) (d:Read.decoder)
  (width:nat -> nat) (other:SZ.t{SZ.v other > 0}) (v:N.kernel CS.connection_state)
  (tail:N.kernel E.local{Guard.implements (Server.domain v) tail E.project (Source.contract v) /\
    Guard.implements Offer.domain tail E.project Check.spec}) :
  Lemma (let k = Read.kernel f.protected.installs d f.mac width other tail in
    Guard.implements (Server.domain v) k E.project (Source.contract v) /\ Guard.implements Offer.domain k E.project Check.spec) =
  let k = Read.kernel f.protected.installs d f.mac width other tail in
  introduce forall (r:N.role) ep h input cap work. Server.domain v r ep ==>
    D.supported (k.drive r ep h input cap work) (fun q -> Server.domain v r q.local' /\
      Source.contract v r (E.project ep) h input cap work (P.quantum E.project q))
  with introduce _ ==> _ with (
    Guard.at (Server.domain v) E.project (Source.contract v) tail r ep h input cap work;
    match r with | N.Client -> () | N.Server -> if work > 0 && Read.handled d ep.conn then (
      routed f d width other v ep input cap h work;
      match ep.pc with | E.Server (K.Tick t) -> if t > 0 then () else () | E.Server (K.Read _) | _ -> ()));
  introduce forall (r:N.role) ep h input cap work. Offer.domain r ep ==>
    D.supported (k.drive r ep h input cap work) (fun q -> Offer.domain r q.local' /\
      Check.spec r (E.project ep) h input cap work (P.quantum E.project q))
  with introduce _ ==> _ with (
    Guard.at Offer.domain E.project Check.spec tail r ep h input cap work;
    match r with | N.Client -> () | N.Server ->
      D.supported_all (k.drive r ep h input cap work) (fun q -> Offer.domain r q.local' /\
        Check.spec r (E.project ep) h input cap work (P.quantum E.project q)))
