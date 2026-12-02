module Atlas.KeySchedule.ActiveAppCachedWalk

open FStar.Real
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module W = Atlas.KeySchedule.ActiveAppPrefixWalk
module S = Atlas.KeySchedule.ActiveAppScheduler
module Test = Atlas.KeySchedule.ActiveAppPrefixTest
module Core = Atlas.KeySchedule.ActiveAppCoreTest
module Index = Atlas.KeySchedule.ActiveAppAcceptanceIndex
module Origin = Atlas.KeySchedule.ActiveAppShareOrigin
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module DB = TLS.Components
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module R = Atlas.KeySchedule.ActiveAppRefreshLedger
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Slots = Atlas.KeySchedule.ActiveAppPeerHistory
module FP = Atlas.KeySchedule.ActiveAppFlightPlan

let inv (e:C.setup) (s:F.state) (db:DB.state) = C.checked e.pr s.base db
let enabled (e:C.setup) (s:F.state) (a:N.action) = C.ready e s.base a
unfold type drive (e:C.setup) = s:F.state -> a:N.action{enabled e s a} -> S.code F.state
unfold type branch (e:C.setup) = either (F.aligned e) (x:W.boundary Ep.local F.state{S.live (inv e) (snd x)})
unfold type draw (e:C.setup) = z:F.aligned e -> a:N.action{enabled e (F.control e z) a} -> D.dist (branch e)

let boundary (e:C.setup) (v:branch e) : W.boundary Ep.local F.state =
  match v with | Inr apart -> apart | Inl z -> fst (fst z),E.Normal (F.control e z,snd (fst z))

let marked (out:R.resumed F.state) = (fst out).prior_hit || (fst out).mismatch
let usable (e:C.setup) (out:R.resumed F.state) =
  let sample,result = out in match result with | E.Win -> False | E.Normal (s,db) ->
    Atlas.KeySchedule.ActiveSharedSchedule.valid e.pr db /\ Atlas.KeySchedule.ActiveSharedDH.roots db /\
    (not (marked out) ==> C.valid e.limits e.pr e.dh sample.native db /\
      s.base == C.observed e.index sample.native /\ F.sound (Proj.trace Ep.project sample.native.past) s.flights db)

let pack (e:C.setup) (out:R.resumed F.state{usable e out}) :
  v:branch e{boundary e v == ((fst out).native,snd out) /\ Inr? v == marked out} =
  let sample,result = out in let E.Normal (s,db) = result in
  if marked out then Inr (sample.native,result) else Inl ((sample.native,db),s.flights)

let project (e:C.setup) (raw:D.dist (R.resumed F.state){D.supported raw (usable e)})
  (l:T.state Ep.local -> Tot real) (r:E.result (F.state & DB.state) -> Tot real) :
  Lemma (let d = C.supported_map (usable e) (pack e) raw in
    D.expect d (fun v -> l (fst (boundary e v))) == D.expect raw (fun v -> l (R.native (fst v))) /\
    D.expect d (fun v -> r (snd (boundary e v))) == D.expect raw (fun v -> r (snd v)) /\
    D.probability d Inr? == D.probability raw marked) =
  let each (out:R.resumed F.state{usable e out}) :
    Lemma (boundary e (pack e out) == ((fst out).native,snd out) /\ Inr? (pack e out) == marked out) =
    let _ = pack e out in () in
  FStar.Classical.forall_intro each;
  C.projected (usable e) (pack e) raw (fun v -> l (fst (boundary e v))) (fun v -> l (R.native (fst v)));
  C.projected (usable e) (pack e) raw (fun v -> r (snd (boundary e v))) (fun v -> r (snd v));
  C.projected (usable e) (pack e) raw (D.indicator Inr?) (D.indicator marked)

let union (raw:D.dist (R.resumed F.state)) :
  Lemma (D.probability raw marked <=. D.probability raw (fun v -> R.hit (fst v)) +. D.probability raw (fun v -> R.mismatch (fst v))) =
  [@@FStar.Attributes.inline_let_vc] let hit (v:R.resumed F.state) = R.hit (fst v) in
  [@@FStar.Attributes.inline_let_vc] let miss (v:R.resumed F.state) = R.mismatch (fst v) in
  let one (v:R.resumed F.state) : Lemma (D.indicator marked v <=. D.indicator hit v +. D.indicator miss v) =
    if hit v then (if miss v then () else ()) else (if miss v then () else ()) in
  FStar.Classical.forall_intro one; D.supported_all raw (fun v -> D.indicator marked v <=. D.indicator hit v +. D.indicator miss v);
  D.expect_mono raw (D.indicator marked) (fun v -> D.indicator hit v +. D.indicator miss v);
  D.expect_add raw (D.indicator hit) (D.indicator miss)

let refresh_invariant (e:C.setup{Atlas.KeySchedule.X25519.realizes e.dh}) (z:F.aligned e) (id offered cap limit:nat) (peer:TLS13.Crypto.Spec.x25519_public)
  (out:R.resumed F.state{let joint,xs = z in let st,db = joint in
    R.pre_read e.limits e.index limit e.pr e.parse e.dh st (N.Drive id offered cap) db peer out /\
    R.read_post e.pr e.dh db out /\
    R.observed_read limit e.pr e.parse e.dh peer (F.finish e.index {base=C.pc e joint;flights=xs} id offered cap peer) out /\
    (not (marked out) ==>
      F.clean_result e joint xs id offered cap peer out /\ F.preserved e joint xs id out)}) :
  Lemma (usable e out) =
  let joint,xs = z in let st,db = joint in let sample,result = out in let E.Normal (s,next) = result in
  C.rooted db next;
  if not (marked out) then (
    C.flight_valid e joint (N.Drive id offered cap) limit peer
      (F.finish e.index {base=C.pc e joint;flights=xs} id offered cap peer) out;
    F.refresh_sound e joint xs id offered cap peer out)

module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Alias = Atlas.KeySchedule.ActiveAliases
module Buf = Atlas.KeySchedule.ActiveClassicalFlight
module RNG = Atlas.KeySchedule.RandomTrace
module Shared = Atlas.KeySchedule.ActiveSharedRefresh

let refresh_tick (e:C.setup) (codec:Buf.functions) (policy:RNG.failure_policy) (s:F.state)
  (id offered cap limit:nat) =
  match FP.select id s.base.arrivals with | None -> None | Some p -> Some (F.command e codec policy s id offered cap limit p)

let refresh (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat) (#count:pos)
  (keys:Atlas.KeySchedule.ActiveCredentialUnion.provisioning count) (bs:list (Alias.binding keys)) (f:End.parameters pub time n)
  (clock:FStar.SizeT.t) (tail:N.kernel Ep.local{Atlas.KeySchedule.X25519.realizes f.x /\ Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.dh == f.x})
  (z:F.aligned e) (id offered cap:nat{cap <= (fst (fst z)).world.output_left /\ (fst (fst z)).world.work_left > 0})
  (p:FP.selection{FP.select id (F.control e z).base.arrivals == Some p}) (src:Atlas.KeySchedule.ActiveAuthBranches.source)
  (c:Atlas.KeySchedule.ActivePairRefresh.cell (fst (fst z)) id{Atlas.KeySchedule.ActiveSessionChain.slot (fst (fst z)).world (fst (fst z)).past id /\
    Buf.selected (Alias.directory bs) c.local}) (ep:Atlas.KeySchedule.ActiveMixedRefresh.endpoint src p.ticks{ep == c.local})
  (limit:nat{Atlas.KeySchedule.Primitives.agrees limit e.pr}) :
  Tot (d:D.dist (branch e){let s = F.control e z in let act = N.Drive id offered cap in let st,db = fst z in
    (forall l. D.expect d (fun v -> l (fst (boundary e v))) == D.expect (T.step e.limits e.kernel st act) l) /\
    (match refresh_tick e f.hello f.policy s id offered cap limit with | None -> False | Some cmd ->
      forall r. D.expect d (fun v -> r (snd (boundary e v))) == D.expect (E.run cmd (C.step e) db) r) /\
    D.probability d Inr? <=. Shared.guarded_risk f.x db (R.shares st) +. D.probability #Shared.draw
      (RNG.ideal_source f.policy (Atlas.KeySchedule.ActiveClientStart.representative s.base.rng) 128)
      (Atlas.KeySchedule.ActivePairHelloGame.probe_mismatch f.x p.pk)}) =
  let joint,xs = z in let st,db = joint in let s = F.control e z in let act = N.Drive id offered cap in
  let raw = F.refresh_draw (Alias.directory bs) f e joint xs id offered cap c ep limit p in
  let establish l r = F.sampled keys bs f clock tail () e joint xs id offered cap p src c ep limit l r in
  let _ = establish (fun _ -> 0.0R) (fun _ -> 0.0R) in
  let a = R.pre_read #F.state e.limits e.index limit e.pr e.parse e.dh st act db p.pk in
  let b = R.read_post #F.state e.pr e.dh db in
  [@@FStar.Attributes.inline_let_vc] let clean (out:R.resumed F.state) = not (fst out).prior_hit /\ not (fst out).mismatch ==>
    F.clean_result e joint xs id offered cap p.pk out /\ F.preserved e joint xs id out in
  let seen = R.observed_read limit e.pr e.parse e.dh p.pk (F.finish e.index s id offered cap p.pk) in
  D.supported_conj raw a b; D.supported_conj raw (fun v -> a v /\ b v) seen;
  D.supported_conj raw (fun v -> (a v /\ b v) /\ seen v) clean;
  [@@FStar.Attributes.inline_let_vc] let ok = usable e in
  let each (out:R.resumed F.state) : Lemma (((a out /\ b out) /\ seen out) /\ clean out ==> ok out) =
    introduce ((a out /\ b out) /\ seen out) /\ clean out ==> ok out with
      (refresh_invariant e z id offered cap limit p.pk out) in
  FStar.Classical.forall_intro each; D.supported_mono raw (fun v -> ((a v /\ b v) /\ seen v) /\ clean v) ok;
  let d = C.supported_map ok (pack e) raw in
  let left (l:T.state Ep.local -> Tot real) : Lemma (D.expect d (fun v -> l (fst (boundary e v))) == D.expect (T.step e.limits e.kernel st act) l) =
    let _ = establish l (fun _ -> 0.0R) in
    project e raw l (fun _ -> 0.0R) in
  let cmd = F.command e f.hello f.policy s id offered cap limit p in
  let right (r:E.result (F.state & DB.state) -> Tot real) : Lemma (D.expect d (fun v -> r (snd (boundary e v))) ==
    D.expect (E.run cmd (C.step e) db) r) =
    let _ = establish (fun _ -> 0.0R) r in
    project e raw (fun _ -> 0.0R) r in
  FStar.Classical.forall_intro left; FStar.Classical.forall_intro right;
  project e raw (fun _ -> 0.0R) (fun _ -> 0.0R); union raw;
  assert (refresh_tick e f.hello f.policy s id offered cap limit == Some cmd) by (
    FStar.Tactics.norm [delta_only [`%refresh_tick];iota;zeta];
    FStar.Tactics.grewrite (quote (FP.select id s.base.arrivals)) (quote (Some #FP.selection p));
    FStar.Tactics.smt ());
  d

let tick (e:C.setup) (go:drive e) (s:F.state) (a:N.action) =
  if enabled e s a then go s a else F.administrative e s a
let turn (e:C.setup) (law:draw e) (z:F.aligned e) (a:N.action) : D.dist (branch e) =
  if enabled e (F.control e z) a then law z a else D.Return (Inl (F.quiet e z a))
let normal (e:C.setup) (cmd:S.code F.state) (db:DB.state) =
  let d = E.run cmd (C.step e) db in D.mass #(E.result (F.state & DB.state)) d == 1.0R /\ D.supported d (S.live (inv e))
unfold type normalized (e:C.setup) (go:drive e) =
  s:F.state -> a:N.action{enabled e s a} -> db:DB.state{inv e s db} -> Lemma (normal e (go s a) db)

let model (e:C.setup) (go:drive e) (law:draw e) (norm:normalized e go) : W.model Ep.local F.state (F.aligned e) =
  let all (s:F.state) (a:N.action) (db:DB.state{inv e s db}) : Lemma (normal e (tick e go s a) db) =
    if enabled e s a then norm s a db in
  {W.b=e.limits;k=e.kernel;a=e.strategy;history=F.history;tick=tick e go;step=C.step e;
   native=(fun (z:F.aligned e) -> fst (fst z));pc=F.control e;db=(fun (z:F.aligned e) -> snd (fst z));synced=(fun _ -> ());
   inv=inv e;normal=all;turn=turn e law}

let view (s:F.state) = C.view s.base

let quiet_law (e:C.setup) (go:drive e) (law:draw e) (norm:normalized e go) (z:F.aligned e)
  (a:N.action{not (enabled e (F.control e z) a)}) (l:T.state Ep.local -> Tot real)
  (r:E.result (F.state & DB.state) -> Tot real) :
  Lemma (W.local_law (model e go law norm) z a l r) =
  [@@FStar.Attributes.inline_let_vc] let u = F.quiet e z a in
  [@@FStar.Attributes.inline_let_vc] let m = model e go law norm in
  assert (m.turn z a == turn e law z a) by (FStar.Tactics.trefl ());
  assert (turn e law z a == D.Return (Inl u)) by (
    FStar.Tactics.norm [delta_only [`%turn];iota;zeta];
    FStar.Tactics.grewrite (quote (enabled e (F.control e z) a)) (quote false);
    FStar.Tactics.trefl ());
  assert (m.tick (m.pc z) a == F.administrative e (F.control e z) a);
  assert (W.native_of m (Inl u) == fst (fst u) /\ W.core_of m (Inl u) == E.Normal (F.control e u,snd (fst u)))

let ready (e:C.setup) (z:F.aligned e) :
  Lemma (Test.ready (Origin.policy Ep.project) e.index view (fst (fst z),E.Normal (F.control e z,snd (fst z)))) =
  assert (view (F.control e z) == C.view (C.observed e.index (fst (fst z))))

let clean (e:C.setup) (go:drive e) (law:draw e) (norm:normalized e go) (z:F.aligned e) :
  Lemma (Test.ready (Origin.policy Ep.project) e.index view (W.aligned (model e go law norm) z)) =
  assert (W.aligned (model e go law norm) z == (fst (fst z),E.Normal (F.control e z,snd (fst z))));
  ready e z

let application (#t:Type0) (e:C.setup) (go:drive e) (law:draw e) (norm:normalized e go)
  (m:W.model Ep.local F.state (F.aligned e){m == model e go law norm})
  (active:(z:F.aligned e -> a:N.action{enabled e (F.control e z) a} -> l:(T.state Ep.local -> Tot real) ->
    r:(E.result (F.state & DB.state) -> Tot real) -> Lemma (W.local_law m z a l r)))
  (r:Core.reduction t{Core.certified r /\ r.pr == e.pr /\ r.parse == e.parse /\
    r.dh == Atlas.KeySchedule.DH.completion e.dh /\ r.adversary.act == e.strategy /\
    O.bind r.before r.after == Test.program m r.adversary view e.limits.actions (F.initial e)}) :
  Lemma (let play = T.experiment e.limits e.kernel e.strategy in let track = Origin.policy Ep.project in
    SSProve.Game.gap_le (Index.part play r.adversary false e.index) (Index.part play r.adversary true e.index)
      (Core.cost r +. 2.0R *. D.expect (W.walk m e.limits.actions (F.initial e)) (Test.charge track r.reveals r.adversary e.index view))) =
  let all (z:F.aligned e) (a:N.action) (l:T.state Ep.local -> Tot real) (r:E.result (F.state & DB.state) -> Tot real) :
    Lemma (W.local_law m z a l r) =
    if enabled e (F.control e z) a then active z a l r else quiet_law e go law norm z a l r in
  Test.application m r (Origin.policy Ep.project) e.index view e.limits.actions (F.initial e) all (clean e go law norm)
