module Atlas.KeySchedule.ActiveClientCheckProjection

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module P = Atlas.KeySchedule.ActiveTraceProjection
module G = Atlas.KeySchedule.ActiveInitializedProjection
module C = Atlas.KeySchedule.ActiveClientSession
module Lock = Atlas.KeySchedule.ActivePairClientLock
module I = Atlas.KeySchedule.ActiveClientInstallLaw
module Chain = Atlas.KeySchedule.ActiveClientValidationLaw
module Sig = Atlas.KeySchedule.ActiveClientSignatureLaw
module Fin = Atlas.KeySchedule.ActiveClientAcceptanceLaw
module Tab = Atlas.KeySchedule.ActiveInstallLaw
module Codec = Atlas.KeySchedule.ActiveProductionLaw
module Reach = TLS13.Spec.StateMachine.Reachability
module R = TLS13.Impl.ConnectionState.Repr
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module D = SSProve.Distribution
module SZ = FStar.SizeT

let domain (r:N.role) (ep:E.local) =
  match r with
  | N.Client -> Reach.connection_state_consistent ep.conn /\
      (TLS13.Impl.Client.Types.connection_control_not_failed ep.conn ==> E.synchronized ep)
  | N.Server -> True

let spec : P.contract CS.connection_state =
  fun r st h bs cap w q -> C.contract r st h bs cap w q /\ Lock.consistent r st h bs cap w q

let sound (ep:E.local) (#av #cap:nat) (q:N.quantum E.local N.Client av cap) =
  domain N.Client q.local' /\ C.action ep.conn (P.quantum E.project q)

let read (ep:E.local{E.reads ep /\ E.role ep.pc == N.Client}) (hist:TLS13.Crypto.RandomTrace.trace)
  (input:B.bytes) (cap:nat) (width:nat -> nat) (other:SZ.t{SZ.v other > 0}) (net app:B.bytes) :
  Lemma (sound ep (E.read ep hist input cap width other net app)) =
  match ep.pc with | E.Client _ -> () | E.Server _ -> false_elim ()

private let install (#n:nat) (tab:Tab.tables n) (ep:E.local{domain N.Client ep})
  (e:CS.traffic_epoch) (d:CS.traffic_direction{I.selection n ep == Some (e,d)}) (av cap:nat) :
  Lemma (sound ep (I.issue tab ep e d av cap)) =
  I.native tab ep e d [] B.empty av cap; let _ = E.client_install ep e d [] B.empty av cap in ()

private let validate (cfg:CS.connection_config) (room:nat{room <= TLS13.Impl.ConnectionState.Bounds.max_public_key_len})
  (f:Chain.verifier cfg room) (ep:E.local{domain N.Client ep /\ Chain.selected cfg ep}) (av cap:nat) :
  Lemma (sound ep (Chain.issue cfg room f ep av cap)) =
  Chain.native cfg room f ep [] B.empty av cap; let _ = E.client_chain ep [] B.empty room av cap in ()

private let signature (#leaf:nat) (f:Sig.functions leaf) (ep:E.local{domain N.Client ep /\ Sig.selected f ep}) (av cap:nat) :
  Lemma (sound ep (Sig.issue f ep av cap)) =
  let Some peer = ep.conn.cs_model.model_handshake.hs_validated_peer in
  assert (f.p256 peer.TLS13.X509.Spec.leaf_public_key);
  Sig.native f ep [] B.empty av cap; let _ = E.client_p256_cv ep [] B.empty av cap in ()

private let finished (#n #leaf:nat) (tab:Tab.tables n) (codec:Codec.functions n) (point:Fin.decoder leaf)
  (ep:E.local{domain N.Client ep /\ Fin.selected n leaf ep}) (av cap:nat) :
  Lemma (sound ep (Fin.issue tab codec point ep av cap)) =
  Fin.native tab codec point ep [] B.empty av cap; let _ = E.client_finished ep [] B.empty av cap in ()

let initialized (k:N.kernel E.local{forall name. domain N.Client (k.init_client name)}) :
  Lemma (G.initializes domain k) =
  introduce forall (c:N.cell E.local) name. Atlas.KeySchedule.ActiveSessionStart.from k c name ==> domain c.side c.local with (
    match c.side,N.lookup name k.credentials with | N.Server,_ | N.Client,Some _ | N.Client,None -> ())

let kernel (#pub:N.public_setup) (#time:SZ.t) (#names #room #n #leaf:nat)
  (chains:Chain.named pub time names room) (sigf:Sig.functions leaf) (tab:Tab.tables n)
  (codec:Codec.functions n) (point:Fin.decoder leaf) (tail:N.kernel E.local) =
  I.kernel tab (Chain.by_name chains (Sig.kernel sigf (Fin.kernel tab codec point tail)))

let implements (#pub:N.public_setup) (#time:SZ.t) (#names #room #n #leaf:nat)
  (chains:Chain.named pub time names room) (sigf:Sig.functions leaf) (tab:Tab.tables n)
  (codec:Codec.functions n) (point:Fin.decoder leaf)
  (tail:N.kernel E.local{room <= TLS13.Impl.ConnectionState.Bounds.max_public_key_len /\ G.implements domain tail E.project spec}) :
  Lemma (G.implements domain (kernel chains sigf tab codec point tail) E.project spec) =
  let k = kernel chains sigf tab codec point tail in
  introduce forall (r:N.role) (ep:E.local) (h:N.rng_history) (bs:B.bytes) (cap w:nat). domain r ep ==>
    D.supported (k.drive r ep h bs cap w)
      (fun q -> domain r q.local' /\ spec r (E.project ep) h bs cap w (P.quantum E.project q))
  with (if domain r ep then (
    G.at domain E.project spec tail r ep h bs cap w;
    match r with | N.Server -> () | N.Client ->
    if w = 0 then assert (k.drive N.Client ep h bs cap w == tail.drive N.Client ep h bs cap w) else (
      let av = B.length bs in let name = ep.conn.cs_model.model_config.config_server_name in
      let cfg = R.configured_connection_config name pub.trust_anchors time in
      match I.selection n ep with
      | Some (e,d) -> install tab ep e d av cap;
        assert (k.drive N.Client ep h bs cap w == D.Return #(N.quantum E.local N.Client av cap) (I.issue tab ep e d av cap))
      | None -> if B.length name <= names && Chain.selected cfg ep then (
          validate cfg room (chains name) ep av cap;
          assert (k.drive N.Client ep h bs cap w == D.Return #(N.quantum E.local N.Client av cap) (Chain.issue cfg room (chains name) ep av cap)))
        else if Sig.selected sigf ep then (
          signature sigf ep av cap;
          assert (k.drive N.Client ep h bs cap w == D.Return #(N.quantum E.local N.Client av cap) (Sig.issue sigf ep av cap)))
        else if Fin.selected n leaf ep then (
          finished tab codec point ep av cap;
          assert (k.drive N.Client ep h bs cap w == D.Return #(N.quantum E.local N.Client av cap) (Fin.issue tab codec point ep av cap)))
        else assert (k.drive N.Client ep h bs cap w == tail.drive N.Client ep h bs cap w))))
