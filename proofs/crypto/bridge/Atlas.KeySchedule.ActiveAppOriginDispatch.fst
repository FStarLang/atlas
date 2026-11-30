module Atlas.KeySchedule.ActiveAppOriginDispatch

open FStar.Real
module W = Atlas.KeySchedule.ActiveAppOriginWalk
module Start = Atlas.KeySchedule.ActiveAppOriginStartup
module Cmd = Atlas.KeySchedule.ActiveAppDispatchNormal
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module Client = Atlas.KeySchedule.ActiveAppClientReplay
module Sign = Atlas.KeySchedule.ActiveAppWriterSign
module Wr = Atlas.KeySchedule.ActiveAppProtectedWrite
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module E = SSProve.Stopped
module D = SSProve.Distribution
module SZ = FStar.SizeT
module Q = Atlas.KeySchedule.ActiveAppQuiet
module Risk = Atlas.KeySchedule.ActiveSharedRefresh
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module Plan = Atlas.KeySchedule.ActiveAppFlightPlan
module Read = Atlas.KeySchedule.ActiveServerHelloIngress
module Init = Atlas.KeySchedule.ActiveServerStartupInstance
module B = TLS13.Bytes

let coupled (e:C.setup) (go:CW.drive e) (z:W.state e) (a:N.action{CW.enabled e (F.control e z) a})
  (bound:real) (d:D.dist (W.branch e)) =
  let st = fst (fst z) in let db = snd (fst z) in
  (forall l. D.expect d (fun b -> l (fst (W.boundary e b))) == D.expect (T.step e.limits e.kernel st a) l) /\
  (forall r. D.expect d (fun b -> r (snd (W.boundary e b))) ==
    D.expect (E.run (go (F.control e z) a) (C.step e) db) r) /\
  D.probability d Inr? <=. bound

let startup (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos)
  (keys:Prov.provisioning count) (bs:list (Alias.binding keys)) (f:End.parameters pub time n)
  (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (expand:Wr.expansions) (limit:nat) (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.dh == f.x})
  (rest:CW.drive e) (z:W.state e{Client.tracks e.kernel (fst (fst z)).world})
  (id offered cap:nat{CW.enabled e (F.control e z) (N.Drive id offered cap) /\ Some? (Client.fresh id (F.control e z).base.log)}) :
  Tot (d:D.dist (W.branch e){coupled e (Cmd.dispatch keys bs f clock expand limit e rest) z
    (N.Drive id offered cap) (Atlas.KeySchedule.ActiveAppTurnRisk.charge e.dh (C.shares e (fst z)) (snd (fst z))) d}) =
  let st = fst (fst z) in let w = st.world in let pc = F.control e z in let a = N.Drive id offered cap in
  let Some name = Client.fresh id pc.base.log in assert (Client.agrees e.kernel (Some name) (w.at id));
  let Some cell = w.at id in
  let cfg = TLS13.Impl.ConnectionState.Repr.configured_connection_config name pub.trust_anchors time in
  let ep = Ep.initial_client cfg clock in assert (e.kernel.init_client name == ep);
  Q.decide e.limits e.kernel w (Q.replay e.limits w.public_log) a;
  Start.startup keys bs f clock tail () e z id offered cap cell (SZ.v clock) ep

unfold let refresh_charge (x:Atlas.KeySchedule.X25519.functions) (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (pc:F.state) (db:TLS.Components.state) (xs:list nat) (p:Plan.selection) =
  Risk.guarded_risk x db xs +. D.probability #Risk.draw
    (Atlas.KeySchedule.RandomTrace.ideal_source policy (Atlas.KeySchedule.ActiveClientStart.representative pc.base.rng) 128)
    (Atlas.KeySchedule.ActivePairHelloGame.probe_mismatch x p.pk)

let refresh (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos)
  (keys:Prov.provisioning count) (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Ep.local{Atlas.KeySchedule.X25519.realizes f.x /\ Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (expand:Wr.expansions)
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.dh == f.x})
  (limit:nat{Atlas.KeySchedule.Primitives.agrees limit e.pr}) (rest:CW.drive e)
  (z:W.state e{let w = (fst (fst z)).world in Client.tracks e.kernel w /\ I.tracks pub clock f.reader w})
  (id offered cap:nat{CW.enabled e (F.control e z) (N.Drive id offered cap) /\
    I.eligible_refresh pub clock f.reader (Reg.leaves (Alias.directory bs)) (F.control e z) id})
  (p:Plan.selection{Plan.select id (F.control e z).base.arrivals == Some p}) :
  Tot (d:D.dist (W.branch e){coupled e (Cmd.dispatch keys bs f clock expand limit e rest) z (N.Drive id offered cap)
    (refresh_charge f.x f.policy (F.control e z) (snd (fst z)) (C.shares e (fst z)) p) d}) =
  let st = fst (fst z) in let w = st.world in let pc = F.control e z in let a = N.Drive id offered cap in
  let dir = Alias.directory bs in let xs = Reg.leaves dir in
  let Some v = I.replay pub clock f.reader id pc.base.log in assert (I.agrees (Some v) (w.at id)); let Some c = w.at id in
  Q.decide e.limits e.kernel w (Q.replay e.limits w.public_log) a;
  assert (Atlas.KeySchedule.ActiveSessionChain.slot w st.past id); Plan.current w st.past id c p;
  I.exact_gate dir v.ep; let (|src,ep|) = I.source keys bs v p.ticks in
  let input = B.take (min offered (B.length v.pending)) v.pending in
  assert (not (Init.select v.ep) /\ not (Init.awaits_hello v.ep) /\ not (Read.selected v.ep));
  assert (I.drive f.reader v.ep input cap == None);
  assert (I.prefix_tick pub clock f.reader e.index pc id offered cap == None);
  let cmd = F.command e f.hello f.policy pc id offered cap limit p in
  assert (CW.refresh_tick e f.hello f.policy pc id offered cap limit == Some cmd) by (
    FStar.Tactics.norm [delta_only [`%CW.refresh_tick];iota;zeta];
    FStar.Tactics.grewrite (quote (Plan.select id pc.base.arrivals)) (quote (Some #Plan.selection p)); FStar.Tactics.smt ());
  Client.server_command pub time clock f.reader xs f.hello f.policy f.p256 limit e (Sign.dispatch keys bs f clock expand e rest) z id offered cap;
  assert (Cmd.dispatch keys bs f clock expand limit e rest pc a == cmd);
  W.refresh keys bs f clock tail () e z id offered cap p src c v ep limit

module Refuse = Atlas.KeySchedule.ActiveAppRefusalCommand
module RT = Atlas.KeySchedule.ActiveAppRefusedTurn
module R = Atlas.KeySchedule.ActiveServerRefreshRefusal
module Ag = Atlas.KeySchedule.ActiveAppWriterAgreement

private let prefix_length (data:B.bytes) (av:nat{av <= B.length data}) :
  Lemma (B.length (B.take av data) == av) = ()

private let declined (dir:N.directory) (v:I.image{R.selected_for (Reg.lookup (Reg.leaves dir)) v.ep}) :
  Lemma (R.selected dir v.ep) =
  let Some cfg = v.ep.conn.cs_model.model_config.config_server in
  Reg.registered dir cfg.server_credential_identity

let refusal (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos)
  (keys:Prov.provisioning count) (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid}) (expand:Wr.expansions)
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (limit:nat) (rest:CW.drive e)
  (z:W.state e{let w = (fst (fst z)).world in Client.tracks e.kernel w /\ I.tracks pub clock f.reader w})
  (id offered cap:nat{CW.enabled e (F.control e z) (N.Drive id offered cap) /\
    Refuse.selected pub clock f.reader (Reg.leaves (Alias.directory bs)) (F.control e z) id}) :
  Tot (d:D.dist (W.branch e){coupled e (Cmd.dispatch keys bs f clock expand limit e rest) z (N.Drive id offered cap) 0.0R d /\
    D.probability d Inr? == 0.0R}) =
  let st,db = fst z in let w = st.world in let pc = F.control e z in let a = N.Drive id offered cap in
  let dir = Alias.directory bs in let xs = Reg.leaves dir in let next = Sign.dispatch keys bs f clock expand e rest in
  Refuse.refusal_command pub clock f.reader dir f.hello f.policy limit e next pc id offered cap;
  let Some img = I.replay pub clock f.reader id pc.base.log in
  Client.server_command pub time clock f.reader xs f.hello f.policy f.p256 limit e next z id offered cap;
  assert (I.agrees (Some img) (w.at id)); let Some c = w.at id in
  let ep = c.local in declined dir img;
  Q.decide e.limits e.kernel w (Q.replay e.limits w.public_log) a;
  let av = min offered (B.length c.pending) in let work = min e.limits.per_drive w.work_left in
  prefix_length c.pending av;
  [@@FStar.Attributes.inline_let_vc] let weight = f.policy w.rng 128 in
  [@@FStar.Attributes.inline_let_vc] let out = R.emit ep av cap in
  [@@FStar.Attributes.inline_let_vc] let finish = T.drive_result e.kernel st id c av cap work a in
  let input = B.take av c.pending in
  RT.kernel keys bs f clock tail () ep w.rng input cap work;
  let native : D.dist (N.quantum Ep.local N.Server av cap) = e.kernel.drive c.side ep w.rng input cap work in
  T.driven_step e.limits e.kernel st id offered cap c;
  RT.change_draw native (D.map out (Atlas.KeySchedule.Entropy.attempt 128 weight)) finish (T.step e.limits e.kernel st a);
  let tag (v:Atlas.KeySchedule.ActiveServerRefreshStop.draw) : b:W.branch e{let bd = W.boundary e b in Inl? b /\
    finish (out v) == D.Return (fst bd) /\ snd bd == E.Normal (Refuse.record e.index pc id offered cap (Some? v),db)} =
    let q = R.issue ep av cap v in assert (out v == q);
    let u = Atlas.KeySchedule.ActiveAppRefusedState.next e z id offered cap c (Some? v) q in
    Ag.server_frame e z id offered cap c q u;
    assert (finish q == D.Return (fst (fst u))); Inl u in
  FStar.Classical.forall_intro (Refuse.score f.policy e pc id offered cap db);
  RT.couple #128 #(N.quantum Ep.local N.Server av cap) #(W.branch e) #(T.state Ep.local) #(E.result (F.state & TLS.Components.state))
    weight out finish tag (fun b -> fst (W.boundary e b)) (fun b -> snd (W.boundary e b)) Inr?
    (fun ok -> E.Normal (Refuse.record e.index pc id offered cap ok,db)) (T.step e.limits e.kernel st a)
    (E.run (Refuse.command f.policy e.index pc id offered cap) (C.step e) db) ()
