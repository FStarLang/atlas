module Atlas.KeySchedule.ActiveAppOriginWalk

open FStar.Real
module Ag = Atlas.KeySchedule.ActiveAppWriterAgreement
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module W = Atlas.KeySchedule.ActiveAppPrefixWalk
module Scheduler = Atlas.KeySchedule.ActiveAppScheduler
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module DB = TLS.Components
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module Test = Atlas.KeySchedule.ActiveAppPrefixTest
module Core = Atlas.KeySchedule.ActiveAppCoreTest
module Index = Atlas.KeySchedule.ActiveAppAcceptanceIndex
module Origin = Atlas.KeySchedule.ActiveAppShareOrigin
module Refresh = Atlas.KeySchedule.ActiveAppRefreshLedger

unfold type state (e:C.setup) = z:F.aligned e{forall id. Ag.linked_at e z id}
let initial (e:C.setup) : state e = F.initial e
unfold type branch (e:C.setup) = either (state e) (x:W.boundary Ep.local F.state{Scheduler.live (CW.inv e) (snd x)})
unfold type draw (e:C.setup) = z:state e -> a:N.action{CW.enabled e (F.control e z) a} -> D.dist (branch e)

let turn (e:C.setup) (run:draw e) (z:state e) (a:N.action) : D.dist (branch e) =
  if CW.enabled e (F.control e z) a then run z a
  else (Ag.administrative e z a; D.Return (Inl (F.quiet e z a)))

let model (e:C.setup) (go:CW.drive e) (run:draw e) (norm:CW.normalized e go) : W.model Ep.local F.state (state e) =
  let normalized (s:F.state) (a:N.action) (db:DB.state{CW.inv e s db}) : Lemma (CW.normal e (CW.tick e go s a) db) =
    if CW.enabled e s a then norm s a db in
  {W.b=e.limits;k=e.kernel;a=e.strategy;history=F.history;tick=CW.tick e go;step=C.step e;
   native=(fun (z:state e) -> fst (fst z));pc=(fun z -> F.control e z);db=(fun z -> snd (fst z));synced=(fun _ -> ());
   inv=CW.inv e;normal=normalized;turn=turn e run}

let boundary (e:C.setup) (v:branch e) : W.boundary Ep.local F.state =
  match v with | Inr apart -> apart | Inl z -> fst (fst z),E.Normal (F.control e z,snd (fst z))

let usable (e:C.setup) (out:Refresh.resumed F.state) =
  CW.usable e out /\ (not (CW.marked out) ==> forall id. Ag.live_origin id out)

let pack (e:C.setup) (out:Refresh.resumed F.state{usable e out}) :
  v:branch e{boundary e v == ((fst out).native,snd out) /\ Inr? v == CW.marked out} =
  let sample,result = out in let E.Normal (s,db) = result in
  if CW.marked out then Inr (sample.native,result) else Inl ((sample.native,db),s.flights)

let project (e:C.setup) (raw:D.dist (Refresh.resumed F.state){D.supported raw (usable e)})
  (l:T.state Ep.local -> Tot real) (r:E.result (F.state & DB.state) -> Tot real) :
  Lemma (let d = C.supported_map (usable e) (pack e) raw in
    D.expect d (fun b -> l (fst (boundary e b))) == D.expect raw (fun out -> l (fst out).native) /\
    D.expect d (fun b -> r (snd (boundary e b))) == D.expect raw (fun out -> r (snd out)) /\
    D.probability d Inr? == D.probability raw CW.marked) =
  let each (out:Refresh.resumed F.state{usable e out}) :
    Lemma (boundary e (pack e out) == ((fst out).native,snd out) /\ Inr? (pack e out) == CW.marked out) =
    let _ = pack e out in () in
  FStar.Classical.forall_intro each;
  C.projected (usable e) (pack e) raw (fun b -> l (fst (boundary e b))) (fun out -> l (fst out).native);
  C.projected (usable e) (pack e) raw (fun b -> r (snd (boundary e b))) (fun out -> r (snd out));
  C.projected (usable e) (pack e) raw (D.indicator Inr?) (D.indicator CW.marked)

module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Plan = Atlas.KeySchedule.ActiveAppFlightPlan
module Pair = Atlas.KeySchedule.ActivePairRefresh
module Buf = Atlas.KeySchedule.ActiveClassicalFlight
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module Risk = Atlas.KeySchedule.ActiveSharedRefresh
module RNG = Atlas.KeySchedule.RandomTrace

let refresh (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat) (#count:pos)
  (keys:Prov.provisioning count) (bs:list (Alias.binding keys)) (f:End.parameters pub time n)
  (clock:FStar.SizeT.t) (tail:N.kernel Ep.local{Atlas.KeySchedule.X25519.realizes f.x /\ Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.dh == f.x})
  (z:state e) (id offered cap:nat{cap <= (fst (fst z)).world.output_left /\ (fst (fst z)).world.work_left > 0})
  (p:Plan.selection{Plan.select id (F.control e z).base.arrivals == Some p}) (src:Atlas.KeySchedule.ActiveAuthBranches.source)
  (c:Pair.cell (fst (fst z)) id{Atlas.KeySchedule.ActiveSessionChain.slot (fst (fst z)).world (fst (fst z)).past id /\
    Buf.selected (Alias.directory bs) c.local})
  (v:I.image{v.ep == c.local /\ I.gate (Atlas.KeySchedule.ActiveRefreshInterpreter.leaves (Alias.directory bs)) v.ep})
  (ep:Atlas.KeySchedule.ActiveMixedRefresh.endpoint src p.ticks{ep == v.ep})
  (limit:nat{Atlas.KeySchedule.Primitives.agrees limit e.pr}) :
  Tot (d:D.dist (branch e){let s = F.control e z in let act = N.Drive id offered cap in let st,db = fst z in
    (forall l. D.expect d (fun b -> l (fst (boundary e b))) == D.expect (T.step e.limits e.kernel st act) l) /\
    (forall r. D.expect d (fun b -> r (snd (boundary e b))) ==
      D.expect (E.run (F.command e f.hello f.policy s id offered cap limit p) (C.step e) db) r) /\
    D.probability d Inr? <=. Risk.guarded_risk f.x db (C.shares e (fst z)) +. D.probability #Risk.draw
      (RNG.ideal_source f.policy (Atlas.KeySchedule.ActiveClientStart.representative s.base.rng) 128)
      (Atlas.KeySchedule.ActivePairHelloGame.probe_mismatch f.x p.pk)}) =
  [@@FStar.Attributes.inline_let_vc] let joint = fst z in
  [@@FStar.Attributes.inline_let_vc] let xs = snd z in
  [@@FStar.Attributes.inline_let_vc] let st = fst joint in
  [@@FStar.Attributes.inline_let_vc] let db = snd joint in
  let s = F.control e z in let act = N.Drive id offered cap in
  [@@FStar.Attributes.inline_let_vc] let raw = F.refresh_draw (Alias.directory bs) f e joint xs id offered cap c ep limit p in
  let establish l r = F.sampled keys bs f clock tail () e joint xs id offered cap p src c ep limit l r in
  let _ = establish (fun _ -> 0.0R) (fun _ -> 0.0R) in
  Ag.refresh_link keys bs f clock tail () e joint xs id offered cap p src c v ep limit;
  let a = Refresh.pre_read #F.state e.limits e.index limit e.pr e.parse e.dh st act db p.pk in
  let b = Refresh.read_post #F.state e.pr e.dh db in
  [@@FStar.Attributes.inline_let_vc] let clean (out:Refresh.resumed F.state) = not (fst out).prior_hit /\ not (fst out).mismatch ==>
    F.clean_result e joint xs id offered cap p.pk out /\ F.preserved e joint xs id out in
  [@@FStar.Attributes.inline_let_vc] let origins = Ag.refresh_origins st db xs id in
  let seen = Refresh.observed_read limit e.pr e.parse e.dh p.pk (F.finish e.index s id offered cap p.pk) in
  D.supported_conj raw a b; D.supported_conj raw (fun out -> a out /\ b out) seen;
  D.supported_conj raw (fun out -> (a out /\ b out) /\ seen out) clean;
  D.supported_conj raw (fun out -> ((a out /\ b out) /\ seen out) /\ clean out) origins;
  let each (out:Refresh.resumed F.state) : Lemma ((((a out /\ b out) /\ seen out) /\ clean out) /\ origins out ==> usable e out) =
    introduce _ ==> _ with (CW.refresh_invariant e z id offered cap limit p.pk out) in
  FStar.Classical.forall_intro each;
  D.supported_mono raw (fun out -> (((a out /\ b out) /\ seen out) /\ clean out) /\ origins out) (usable e);
  [@@FStar.Attributes.inline_let_vc] let d = C.supported_map (usable e) (pack e) raw in
  let left (l:T.state Ep.local -> Tot real) : Lemma (D.expect d (fun b -> l (fst (boundary e b))) == D.expect (T.step e.limits e.kernel st act) l) =
    let drawn = establish l (fun _ -> 0.0R) in
    assert (drawn == raw);
    D.expect_ext raw (fun out -> l (Refresh.native (fst out))) (fun out -> l (fst out).native);
    project e raw l (fun _ -> 0.0R) in
  let cmd = F.command e f.hello f.policy s id offered cap limit p in
  let right (r:E.result (F.state & DB.state) -> Tot real) : Lemma (D.expect d (fun b -> r (snd (boundary e b))) == D.expect (E.run cmd (C.step e) db) r) =
    let _ = establish (fun _ -> 0.0R) r in project e raw (fun _ -> 0.0R) r in
  FStar.Classical.forall_intro left; FStar.Classical.forall_intro right;
  project e raw (fun _ -> 0.0R) (fun _ -> 0.0R); CW.union raw; d

let quiet_law (e:C.setup) (go:CW.drive e) (run:draw e) (norm:CW.normalized e go) (z:state e)
  (a:N.action{not (CW.enabled e (F.control e z) a)}) (l:T.state Ep.local -> Tot real)
  (r:E.result (F.state & DB.state) -> Tot real) :
  Lemma (W.local_law (model e go run norm) z a l r) =
  Ag.administrative e z a;
  [@@FStar.Attributes.inline_let_vc] let u = F.quiet e z a in
  [@@FStar.Attributes.inline_let_vc] let m = model e go run norm in
  assert (m.turn z a == turn e run z a) by (FStar.Tactics.trefl ());
  assert (turn e run z a == D.Return (Inl u)) by (
    FStar.Tactics.norm [delta_only [`%turn];iota;zeta];
    FStar.Tactics.grewrite (quote (CW.enabled e (F.control e z) a)) (quote false);
    FStar.Tactics.trefl ());
  assert (m.tick (m.pc z) a == F.administrative e (F.control e z) a);
  assert (W.native_of m (Inl u) == fst (fst u) /\ W.core_of m (Inl u) == E.Normal (F.control e u,snd (fst u)))

let application (#t:Type0) (e:C.setup) (go:CW.drive e) (run:draw e) (norm:CW.normalized e go)
  (m:W.model Ep.local F.state (state e){m == model e go run norm})
  (active:(z:state e -> a:N.action{CW.enabled e (F.control e z) a} -> l:(T.state Ep.local -> Tot real) ->
    r:(E.result (F.state & DB.state) -> Tot real) -> Lemma (W.local_law m z a l r)))
  (red:Core.reduction t{Core.certified red /\ red.pr == e.pr /\ red.parse == e.parse /\
    red.dh == Atlas.KeySchedule.DH.completion e.dh /\ red.adversary.act == e.strategy /\
    O.bind red.before red.after == Test.program m red.adversary CW.view e.limits.actions (initial e)}) :
  Lemma (let play = T.experiment e.limits e.kernel e.strategy in let track = Origin.policy Ep.project in
    SSProve.Game.gap_le (Index.part play red.adversary false e.index) (Index.part play red.adversary true e.index)
      (Core.cost red +. 2.0R *. D.expect (W.walk m e.limits.actions (initial e)) (Test.charge track red.reveals red.adversary e.index CW.view))) =
  let all (z:state e) (a:N.action) (l:T.state Ep.local -> Tot real) (r:E.result (F.state & DB.state) -> Tot real) :
    Lemma (W.local_law m z a l r) =
    if CW.enabled e (F.control e z) a then active z a l r else quiet_law e go run norm z a l r in
  let clean (z:state e) : Lemma (Test.ready (Origin.policy Ep.project) e.index CW.view (W.aligned m z)) =
    assert (W.aligned m z == (fst (fst z),E.Normal (F.control e z,snd (fst z))));
    CW.ready e z in
  Test.application m red (Origin.policy Ep.project) e.index CW.view e.limits.actions (initial e) all clean
