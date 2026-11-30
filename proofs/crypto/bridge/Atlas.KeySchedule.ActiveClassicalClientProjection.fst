module Atlas.KeySchedule.ActiveClassicalClientProjection

module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module C = Atlas.KeySchedule.ActiveClientOfferProjection
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module Residue = Atlas.KeySchedule.ActiveClientResidueLaw
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module P = Atlas.KeySchedule.ActiveTraceProjection
module U = Atlas.KeySchedule.ActiveCredentialUnion
module A = Atlas.KeySchedule.ActiveAliases
module Offer = Atlas.KeySchedule.ActiveClientOfferLaw
module Startup = Atlas.KeySchedule.ActiveEndpointStartup
module X = Atlas.KeySchedule.X25519
module H = Atlas.KeySchedule.ClientHelloSampling
module Birth = Atlas.KeySchedule.ActiveSessionStart
module Repr = TLS13.Impl.ConnectionState.Repr
module D = SSProve.Distribution
module B = TLS13.Bytes
module SZ = FStar.SizeT

module K = Atlas.KeySchedule.ActiveClientClock
module DH = Atlas.KeySchedule.ActiveClientDerivationLaw
module Install = Atlas.KeySchedule.ActiveClientInstallLaw
module Chain = Atlas.KeySchedule.ActiveClientValidationLaw
module Sig = Atlas.KeySchedule.ActiveClientSignatureLaw
module Fin = Atlas.KeySchedule.ActiveClientAcceptanceLaw
module Drain = Atlas.KeySchedule.ActiveClientProtectedDrain
module Read = Atlas.KeySchedule.ActiveProtectedRecordStep
module CFin = Atlas.KeySchedule.ActiveClientFinishedLaw
module CS = TLS13.Spec.StateMachine
module DS = TLS13.Impl.Client.Driver.State

private let post (r:N.role) (ep:E.local) (h:N.rng_history) (input:B.bytes) (cap w:nat)
  (q:N.quantum E.local r (B.length input) cap) =
  C.domain r q.local' /\ Check.spec r (E.project ep) h input cap w (P.quantum E.project q)

private let lift_client (k:N.kernel E.local)
  (client:(ep:E.local{C.domain N.Client ep} -> h:N.rng_history -> input:B.bytes -> cap:nat -> w:nat ->
    Lemma (D.supported (k.drive N.Client ep h input cap w) (post N.Client ep h input cap w)))) :
  Lemma (Guard.implements C.domain k E.project Check.spec) =
  let all = introduce forall (r:N.role) (ep:E.local) (h:N.rng_history) (input:B.bytes) (cap w:nat). C.domain r ep ==>
    D.supported (k.drive r ep h input cap w)
      (fun q -> C.domain r q.local' /\ Check.spec r (E.project ep) h input cap w (P.quantum E.project q))
  with introduce _ ==> _ with (
    (match r as side returns squash (C.domain side ep ==> D.supported (k.drive side ep h input cap w) (post side ep h input cap w)) with
     | N.Server -> D.supported_all (k.drive N.Server ep h input cap w) (post N.Server ep h input cap w)
     | N.Client -> if C.domain N.Client ep then client ep h input cap w);
    D.supported_mono (k.drive r ep h input cap w) (post r ep h input cap w)
      (fun q -> C.domain r q.local' /\ Check.spec r (E.project ep) h input cap w (P.quantum E.project q))) in
  assert (Guard.implements C.domain k E.project Check.spec) by
    (FStar.Tactics.norm [delta_only [`%Guard.implements]]; FStar.Tactics.exact (quote all))

private let skip (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:EP.parameters pub time n) (tail:N.kernel E.local)
  (ep:E.local) (h:N.rng_history) (input:B.bytes) (cap w:nat) :
  Lemma (requires not (w > 0 && DH.ready ep))
    (ensures (EP.after_offer f tail).drive N.Client ep h input cap w ==
      (Check.kernel f.chains f.signature f.protected.installs f.protected.finished f.point (EP.protected_io f tail)).drive N.Client ep h input cap w) = ()

#push-options "--z3rlimit 80"
private let inner (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:EP.parameters pub time n)
  (tail:N.kernel E.local{X.realizes f.x /\ Guard.implements C.domain tail E.project Check.spec})
  (ep:E.local{C.domain N.Client ep}) (h:N.rng_history) (input:B.bytes) (cap w:nat) :
  Lemma (D.supported ((EP.after_offer f tail).drive N.Client ep h input cap w)
    (fun q -> C.domain N.Client q.local' /\ Check.spec N.Client (E.project ep) h input cap w (P.quantum E.project q))) =
  let k = EP.after_offer f tail in let av = B.length input in let g = EP.drain_tools f in
  let next = k.drive N.Client ep h input cap w in
  let exact (q:N.quantum E.local N.Client av cap{C.sound ep q /\ next == D.Return q}) :
    Lemma (D.supported next (fun out -> C.domain N.Client out.local' /\ Check.spec N.Client (E.project ep) h input cap w (P.quantum E.project out))) = () in
  let rest = tail.drive N.Client ep h input cap w in Guard.at C.domain E.project Check.spec tail N.Client ep h input cap w;
  if w = 0 then assert (next == rest)
  else if DH.ready ep then (
    let E.Client (K.Tick t) = ep.pc in EP.start_keys ep;
    DH.native f.hello f.x ep [] B.empty av cap;
    let q = E.client_dh f.x ep [] B.empty av cap in
    (match Atlas.KeySchedule.ActiveClientDHStep.shared f.x ep.conn with | None | Some _ -> ());
    exact q)
  else (skip f tail ep h input cap w; match Install.selection n ep with
  | Some (e,d) ->
    let E.Client (K.Tick t) = ep.pc in Install.native f.protected.installs ep e d [] B.empty av cap;
    exact (E.client_install ep e d [] B.empty av cap)
  | None ->
    let name = ep.conn.cs_model.model_config.config_server_name in let cfg = Repr.configured_connection_config name pub.trust_anchors time in
    if B.length name <= f.names && Chain.selected cfg ep then (
      let E.Client (K.Tick t) = ep.pc in Chain.native cfg f.room (f.chains name) ep [] B.empty av cap;
      let q = E.client_chain ep [] B.empty f.room av cap in (if q.outcome = N.Running then () else ()); exact q)
    else if Sig.selected f.signature ep then (
      let E.Client (K.Tick t) = ep.pc in let Some peer = ep.conn.cs_model.model_handshake.hs_validated_peer in
      assert (f.signature.p256 peer.TLS13.X509.Spec.leaf_public_key);
      Sig.native f.signature ep [] B.empty av cap;
      let q = E.client_p256_cv ep [] B.empty av cap in (if q.outcome = N.Running then () else ()); exact q)
    else if Fin.selected n f.leaf_bound ep then (
      let E.Client (K.Tick t) = ep.pc in Fin.native f.protected.installs f.protected.finished f.point ep [] B.empty av cap;
      let q = E.client_finished ep [] B.empty av cap in let hs = ep.conn.cs_model.model_handshake in
      let Some tag = hs.hs_server_finished in let Some key = hs.hs_keys.ks_server_handshake_traffic in
      let target,_,_ = f.protected.finished (CS.negotiated_aead_alg hs) key.traffic_secret hs.hs_transcript in
      (if tag = target then assert (q.local'.pc == E.Client (K.Drain t)) else assert (q.local'.pc == E.Client (K.Stop DS.DriverWorkflowStepFailed)));
      exact q)
    else if Drain.enabled n f.leaf_bound ep then (
      let E.Client (K.Drain t) = ep.pc in Drain.native g ep [] av cap;
      let q = E.client_drain ep [] av cap in assert (SZ.fits (t-1));
      (match K.boundary (t-1) q.local'.conn with | K.Tick _ | K.Stop _ -> () | _ -> false_elim ()); exact q)
    else if Read.waiting f.read_budget ep then (
      let E.Client (K.Tick t) = ep.pc in Read.probe #f.read_budget ep [] 0 av cap;
      exact (E.client_probe ep [] 0 av cap))
    else if Read.select n f.leaf_bound f.read_budget ep then (
      let E.Client (K.Read t) = ep.pc in let width = EP.widths f ep in
      match Read.issue g f.open_record width ep input cap with | None -> assert (not (CFin.selected n ep)); Residue.pass tail ep h input cap w; assert (next == rest) | Some q ->
      C.native_read ep [] input cap width 1sz B.empty B.empty;
      assert (q == E.read ep [] input cap width 1sz B.empty B.empty); exact q)
    else if CFin.selected n ep then (
      let E.Client (K.Tick t) = ep.pc in CFin.native f.client_finished ep av cap;
      exact (E.client_finished_write ep [] CFin.network av cap))
    else if Residue.parked ep then (
      let E.Client (K.Drain t) = ep.pc in Residue.parked_exact ep [] av cap;
      let q = E.client_drain ep [] av cap in assert (SZ.fits (t-1));
      (match K.boundary (t-1) q.local'.conn with | K.Tick _ | K.Stop _ -> () | _ -> false_elim ()); exact q)
    else if Residue.stalled ep then (
      Residue.stall_sound ep av cap; exact (Residue.stall ep av cap))
    else assert (next == rest))
#pop-options

let projection (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t)
  (tail:N.kernel E.local{X.realizes f.x /\ H.realizes_p256 f.p256 /\
    Guard.implements C.domain tail E.project Check.spec})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (let k = EP.kernel s bs f fuel tail () in Guard.initializes C.domain k /\
    Guard.implements C.domain k E.project Check.spec) =
  let k = EP.kernel s bs f fuel tail () in
  let after = EP.after_offer f tail in
  let inside (ep:E.local{C.domain N.Client ep}) (h:N.rng_history) (input:B.bytes) (cap w:nat) :
    Lemma (D.supported (after.drive N.Client ep h input cap w) (post N.Client ep h input cap w)) =
    inner f tail ep h input cap w;
    D.supported_mono (after.drive N.Client ep h input cap w)
      (fun q -> C.domain N.Client q.local' /\ Check.spec N.Client (E.project ep) h input cap w (P.quantum E.project q))
      (post N.Client ep h input cap w) in
  lift_client after inside;
  introduce forall (c:N.cell E.local) name. Birth.from k c name ==> C.domain c.side c.local with (
    if Birth.from k c name then match c.side with | N.Server -> () | N.Client ->
      (match N.lookup name k.credentials with | None | Some _ -> assert (c.local == k.init_client name));
      C.initial (Repr.configured_connection_config name pub.trust_anchors time) fuel);
  assert (Guard.initializes C.domain k);
  let outer (ep:E.local{C.domain N.Client ep}) (h:N.rng_history) (input:B.bytes) (cap w:nat) :
    Lemma (D.supported (k.drive N.Client ep h input cap w) (post N.Client ep h input cap w)) =
      if w > 0 && Startup.select ep then (
        let av = B.length input in Startup.ready ep;
        let law = E.client_start ep f.policy h f.x f.p256 av cap in
        assert (k.drive N.Client ep h input cap w == law);
        C.startup f.policy f.x f.p256 ep h av cap;
        D.supported_mono law (C.sound ep) (post N.Client ep h input cap w))
      else (
        let p = f.profiles ep.conn.cs_model.model_config.config_server_name in
        let next = EP.after_offer f tail in let prefix = Offer.prefix p next in
        C.implements p next;
        Guard.at C.domain E.project Check.spec prefix N.Client ep h input cap w;
        assert (k.drive N.Client ep h input cap w == prefix.drive N.Client ep h input cap w);
        D.supported_mono (prefix.drive N.Client ep h input cap w)
          (fun q -> C.domain N.Client q.local' /\ Check.spec N.Client (E.project ep) h input cap w (P.quantum E.project q))
          (post N.Client ep h input cap w)) in
  lift_client k outer
