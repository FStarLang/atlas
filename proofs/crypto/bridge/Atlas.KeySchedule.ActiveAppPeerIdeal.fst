module Atlas.KeySchedule.ActiveAppPeerIdeal

module G = Atlas.KeySchedule.ActiveAppPlanGame
module Peer = Atlas.KeySchedule.ActiveAppPeerFlight
module Ideal = Atlas.KeySchedule.ActiveAppIdealInstall
module Bind = Atlas.KeySchedule.ActiveAppPlanBind
module Test = Atlas.KeySchedule.ActiveAppCoreTest
module H = TLS.Handles
module A = Atlas.KeySchedule.Adaptive
module F = TLS.OutputFunctionality
module DB = TLS.Components
module Core = TLS.Core
module DH = Atlas.KeySchedule.DH
module Ex = Atlas.KeySchedule.DHExecution
module X = Atlas.KeySchedule.X25519
module Private = Atlas.KeySchedule.ActivePairPrivateDH
module E = SSProve.Stopped
module CT = SSProve.Context
module Ho = SSProve.Hoare
module O = SSProve.Oracle
module D = SSProve.Distribution

module Cmd = Atlas.KeySchedule.ActivePairPrivateCommands
module Map = TLS.Mapping
module MD = TLS.MappingDH

private let reversed (pr:TLS.Crypto.primitives) (limit:nat) (parse:TLS.Check.transcript)
  (f:X.functions{X.realizes f}) (client server:Private.seed) :
  Lemma (let x = DH.encode (f.public client) in let y = DH.encode (f.public server) in
    let dh = DH.completion f in let s = Ex.written f server (Ex.written f client DB.initial) in
    let impl = F.implementation (TLS.OutputSimulator.simulate pr dh 0 limit parse) in
    impl (Core.Combine y x) (Map.initial,s) == impl (Core.Combine x y) (Map.initial,s)) =
  let x = DH.encode (f.public client) in let y = DH.encode (f.public server) in
  if x <> y then (
    let h = H.dh_handle x y in let q = Core.Combine y x in let dh = DH.completion f in
    let s = Ex.written f server (Ex.written f client DB.initial) in let t = Ex.combined f client server in
    let pol = TLS.EndpointPolicies.endpoint limit in let m = Map.initial in
    Atlas.KeySchedule.ActiveSelectedPair.combine pr pol f server client server client s;
    Ex.combine_pair pr pol f client server DB.initial;
    DH.honest_shared f client server;
    TLS13.Crypto.Spec.lemma_x25519_shared_agreement client server (f.public client) (f.public server);
    H.dh_symmetric x y; Private.combine pr limit f client server;
    assert (Cmd.core pr dh limit q s == D.Return (E.Normal (h,t)));
    let k = MD.continuation m h in
    TLS.MappingNormal.combine 0 m y x;
    E.call_normal #Core.request #(E.result (H.handle & Map.table)) #DB.state #Core.response q k (Cmd.core pr dh limit) s t h;
    TLS.MappingCorrespondence.initial_lookup h; Map.remember_returns_original m h h;
    assert (Cmd.local pr dh 0 limit q (m,s) == D.Return (E.Normal (h,(Map.put m h h,t))));
    Cmd.checked pr dh 0 limit parse q (m,s); Private.checked pr 0 limit parse f client server)

private let orient (#a:Type0) (e:G.context) (u:TLS.OutputSimulator.state) (db:F.state)
  (k:H.handle -> Peer.code a) (post:a -> Bind.both -> prop) :
  Lemma (requires (G.impl e (Core.Combine e.y e.x) u == G.impl e (Core.Combine e.x e.y) u /\
    Ho.wp (O.Call (Core.Combine e.x e.y) k) (CT.interpret (G.impl e) F.step) post (u,db)))
    (ensures Ho.wp (O.Call (Core.Combine e.y e.x) k) (CT.interpret (G.impl e) F.step) post (u,db)) =
  [@@FStar.Attributes.inline_let_vc] let step = CT.interpret (G.impl e) F.step in
  assert (step (Core.Combine e.y e.x) (u,db) == step (Core.Combine e.x e.y) (u,db)) by
    (FStar.Tactics.norm [delta_only [`%CT.interpret;`%fst;`%snd];iota;zeta];
     FStar.Tactics.grewrite (quote (G.impl e (Core.Combine e.y e.x) u)) (quote (G.impl e (Core.Combine e.x e.y) u)); FStar.Tactics.trefl ());
  [@@FStar.Attributes.inline_let_vc] let next (v:H.handle) (t:Bind.both) = Ho.wp (k v) step post t in
  assert (Ho.wp (O.Call (Core.Combine e.x e.y) k) step post (u,db) == D.supported (step (Core.Combine e.x e.y) (u,db)) (Ho.outcome next)) by (FStar.Tactics.trefl ());
  assert (Ho.wp (O.Call (Core.Combine e.y e.x) k) step post (u,db) == D.supported (step (Core.Combine e.y e.x) (u,db)) (Ho.outcome next)) by (FStar.Tactics.trefl ())

// Only reverse the Combine request, not the order of the exponent writes.
let program (#a:Type0) (pr:TLS.Crypto.primitives) (limit:nat) (parse:TLS.Check.transcript)
  (f:X.functions{X.realizes f}) (client server:Private.seed)
  (e:G.context{e.pr == pr /\ e.limit == limit /\ e.parse == parse /\ e.dh == DH.completion f /\
    e.x == DH.encode (f.public client) /\ e.y == DH.encode (f.public server)})
  (db:F.state{Atlas.KeySchedule.ActiveOutputSlots.coherent db}) (k:A.answer -> A.answer -> Peer.code a)
  (post:a -> Bind.both -> prop) :
  Lemma (requires forall kc ks t. G.reads_ready e db () t ==> Ho.wp (k kc ks) (CT.interpret (G.impl e) F.step) post t)
    (ensures Ho.wp (Peer.program e.x e.y e.r k) (CT.interpret (G.impl e) F.step) post
      ((TLS.Mapping.initial,Ex.written f server (Ex.written f client DB.initial)),db)) =
  let u = Map.initial,Ex.written f server (Ex.written f client DB.initial) in
  G.combined_wp pr limit parse f client server e db k post;
  reversed pr limit parse f client server;
  orient e u db (G.combined_tail e k) post;
  assert (Peer.program e.x e.y e.r k == O.Call (Core.Combine e.y e.x) (G.combined_tail e k)) by (FStar.Tactics.trefl ())

let populated_issuance (pr:TLS.Crypto.primitives) (limit:nat) (parse:TLS.Check.transcript)
  (f:X.functions{X.realizes f}) (client server:Private.seed)
  (e:G.context{e.pr == pr /\ e.limit == limit /\ e.parse == parse /\ e.dh == DH.completion f /\
    e.x == DH.encode (f.public client) /\ e.y == DH.encode (f.public server)})
  (db:F.state{Atlas.KeySchedule.ActiveOutputSlots.coherent db})
  (draw:A.answer -> A.answer -> D.dist (Ideal.checkpoint e)) (p:Ideal.checkpoint e -> Test.prefix)
  (fuel:(fin:Ideal.checkpoint e -> n:nat{SSProve.QueryBound.bounded (p fin) n})) :
  Lemma (requires forall kc ks. D.supported (draw kc ks) (fun fin ->
    Ideal.available e db fin /\ G.unread (Ideal.at_finished e fin) (fun _ -> p fin)))
    (ensures (let u = Map.initial,Ex.written f server (Ex.written f client DB.initial) in
      D.supported (E.run (Peer.program e.x e.y e.r (Ideal.sample_after e draw)) (CT.interpret (G.impl e) F.step) (u,db))
        (Test.at_cut (G.impl e) (Ideal.issued e p) (Ideal.pair_at e) (Ideal.budget_at e fuel)))) =
  [@@FStar.Attributes.inline_let_vc] let k = Ideal.sample_after e draw in
  [@@FStar.Attributes.inline_let_vc] let step = CT.interpret (G.impl e) F.step in
  [@@FStar.Attributes.inline_let_vc] let post = Ideal.cut_post e p fuel in
  [@@FStar.Attributes.inline_let_vc] let prog = Peer.program e.x e.y e.r k in
  let u = Map.initial,Ex.written f server (Ex.written f client DB.initial) in
  let use (kc ks:A.answer) (t:Bind.both) : Lemma (G.reads_ready e db () t ==> Ho.wp (k kc ks) step post t) =
    if G.reads_ready e db () t then Ideal.populated_cut e db p fuel (draw kc ks) t in
  FStar.Classical.forall_intro_3 use;
  program pr limit parse f client server e db k post;
  let target = Test.at_cut (G.impl e) (Ideal.issued e p) (Ideal.pair_at e) (Ideal.budget_at e fuel) in
  let each (z:Test.split_result (Ideal.checkpoint e)) : Lemma (Ho.outcome post z ==> target z) =
    match z with | E.Win | E.Normal (_,(_,_)) -> () in
  FStar.Classical.forall_intro each; Ideal.cut_sound prog step (u,db) post target

let first_issuance (pr:TLS.Crypto.primitives) (limit:nat) (parse:TLS.Check.transcript)
  (f:X.functions{X.realizes f}) (client server:Private.seed)
  (e:G.context{e.pr == pr /\ e.limit == limit /\ e.parse == parse /\ e.dh == DH.completion f /\
    e.x == DH.encode (f.public client) /\ e.y == DH.encode (f.public server)})
  (draw:A.answer -> A.answer -> D.dist (Ideal.checkpoint e)) (p:Ideal.checkpoint e -> Test.prefix)
  (fuel:(fin:Ideal.checkpoint e -> n:nat{SSProve.QueryBound.bounded (p fin) n})) :
  Lemma (requires forall fin. G.unread (Ideal.at_finished e fin) (fun _ -> p fin))
    (ensures (let u = Map.initial,Ex.written f server (Ex.written f client DB.initial) in
      D.supported (E.run (Peer.program e.x e.y e.r (Ideal.sample_after e draw)) (CT.interpret (G.impl e) F.step) (u,F.initial))
        (Test.at_cut (G.impl e) (Ideal.issued e p) (Ideal.pair_at e) (Ideal.budget_at e fuel)))) =
  Atlas.KeySchedule.ActiveOutputSlots.coherent_initial ();
  let each (kc ks:A.answer) : Lemma (D.supported (draw kc ks) (fun fin ->
    Ideal.available e F.initial fin /\ G.unread (Ideal.at_finished e fin) (fun _ -> p fin))) =
    D.supported_all (draw kc ks) (fun fin -> Ideal.available e F.initial fin /\ G.unread (Ideal.at_finished e fin) (fun _ -> p fin)) in
  FStar.Classical.forall_intro_2 each;
  populated_issuance pr limit parse f client server e F.initial draw p fuel
