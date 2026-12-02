module Atlas.KeySchedule.ActiveAppController

module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module Q = Atlas.KeySchedule.ActiveAppQuiet
module J = Atlas.KeySchedule.ActiveAppNominationJoint
module Origin = Atlas.KeySchedule.ActiveAppShareOrigin
module Start = Atlas.KeySchedule.ActiveAppStartupLedger
module Slots = Atlas.KeySchedule.ActiveAppPeerHistory
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Root = Atlas.KeySchedule.ActiveSharedDH
module Store = Atlas.KeySchedule.ActiveSharedSchedule
module Cut = Atlas.KeySchedule.ActiveCut
module Client = Atlas.KeySchedule.ActiveClientAcceptanceLaw
module X = Atlas.KeySchedule.X25519
module DB = TLS.Components
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Sched = Atlas.KeySchedule.ActiveAppScheduler
module FlightPlan = Atlas.KeySchedule.ActiveAppFlightPlan

type control = {log:N.history; rng:N.rng_history; monitor:J.monitor; offers:Start.offers; arrivals:FlightPlan.journal}
let start : control = {log=[];rng=[];monitor=J.empty;offers=[];arrivals=[]}
let view (pc:control) : J.view = pc.log,pc.monitor
let observed (j:nat) (st:T.state Ep.local) : control =
  {log=st.world.public_log;rng=st.world.rng;monitor=J.monitor_at j st.past;offers=Start.offers_at st.past;
   arrivals=FlightPlan.journal_at st.past}

let valid (b:N.limits) (p:TLS.Crypto.primitives) (f:X.functions) (st:T.state Ep.local) (db:DB.state) =
  Q.synchronized b st /\ Start.ledger st db /\ Store.valid p db /\ Root.roots db /\
  Slots.offers f (Proj.trace Ep.project st.past) db

let initial (b:N.limits) (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions) (j:nat) :
  Lemma (let st:T.state Ep.local = {world=N.initial b;past=[]} in
    observed j st == start /\ valid b p f st DB.initial) =
  Q.initial #Ep.local b; J.initial #Ep.local (); Slots.initial f;
  Root.prefix p parse (Atlas.KeySchedule.DH.completion f) (O.Ret ())

let admin (#n:nat) (decode:Client.decoder n) (cs:Q.certificates{Q.largest cs <= n})
  (leak:TLS13.Types.hostname -> option TLS13.Crypto.Spec.p256_private) (j:nat) (b:N.limits)
  (pc:control) (act:N.action) : Sched.code control =
  O.bind (Q.administrative decode cs leak j b pc.log pc.monitor act)
    (fun hm -> O.Ret {pc with log=fst hm;monitor=snd hm})

// The strategy sees only log. The command may use its own RNG success
// history and monitor, never the joint proof state or divergence flags.
let dispatch (#n:nat) (decode:Client.decoder n) (cs:Q.certificates{Q.largest cs <= n})
  (leak:TLS13.Types.hostname -> option TLS13.Crypto.Spec.p256_private) (j:nat) (b:N.limits)
  (drive:(pc:control -> a:N.action{Q.eligible (Q.replay b pc.log) a} -> Sched.code control))
  (pc:control) (act:N.action) : Sched.code control =
  if Q.eligible (Q.replay b pc.log) act then drive pc act else admin decode cs leak j b pc act

let rng_quiet (b:N.limits) (k:N.kernel Ep.local) (st:T.state Ep.local)
  (act:N.action{not (T.enabled b st.world act)}) :
  Lemma (D.supported (N.step b k st.world act) (fun w -> w.rng == st.world.rng)) =
  match act with
  | N.Start r name -> (match r,N.lookup name k.credentials with
    | N.Client,None | N.Client,Some _ | N.Server,None | N.Server,Some _ -> ())
  | N.CorruptSigningKey name -> (match N.lookup name k.credentials with | None | Some _ -> ())
  | N.Feed i _ | N.Disconnect i | N.Drive i _ _ -> (match st.world.at i with | None | Some _ -> ())

let admin_turn (b:N.limits) (pub:N.public_setup)
  (k:N.kernel Ep.local{pub.certificates == N.public_directory k.credentials}) (decode:Client.decoder (Q.largest pub.certificates))
  (j:nat) (p:TLS.Crypto.primitives) (f:X.functions) (st:T.state Ep.local) (db:DB.state{valid b p f st db})
  (a:N.action{not (Q.eligible (Q.replay b st.world.public_log) a)}) (step:E.handler TLS.Core.request TLS.Core.response DB.state) :
  Lemma (let cmd = admin decode pub.certificates (Q.disclose k.credentials) j b (observed j st) a in
    exists (u:T.state Ep.local). T.step b k st a == D.Return u /\ valid b p f u db /\
      E.run cmd step db == D.Return (E.Normal (observed j u,db))) =
  let pc = observed j st in let t = Q.replay b pc.log in Q.decide b k st.world t a;
  Q.public_turn b pub k decode j st a db step;
  let cmd = Q.administrative decode pub.certificates (Q.disclose k.credentials) j b pc.log pc.monitor a in
  let tick:Cut.tick Ep.local = Cut.Quiet (T.disclosure k a) in
  eliminate exists (u:T.state Ep.local). T.step b k st a == D.Return u /\ u.past == tick::st.past /\
    E.run cmd step db == D.Return (E.Normal ((u.world.public_log,J.monitor_at j u.past),db)) with (
    Q.round b k st a; rng_quiet b k st a;
    assert (N.step b k st.world a == D.Return u.world);
    TLS.StateExtension.same_stores db db; Start.grow st u tick db db;
    let ts = Proj.trace Ep.project st.past in let silent = Proj.tick Ep.project tick in
    Slots.offer_step f ts silent db db;
    assert (valid b p f u db);
    let hm = u.world.public_log,J.monitor_at j u.past in
    assert (cmd == O.Ret hm);
    introduce exists (next:T.state Ep.local). T.step b k st a == D.Return next /\ valid b p f next db /\
      E.run (admin decode pub.certificates (Q.disclose k.credentials) j b pc a) step db ==
      D.Return (E.Normal (observed j next,db)) with u and ())

open FStar.Real
module Walk = Atlas.KeySchedule.ActiveAppPrefixWalk
module Test = Atlas.KeySchedule.ActiveAppPrefixTest

let checked (p:TLS.Crypto.primitives) (_:control) (db:DB.state) = Store.valid p db /\ Root.roots db
unfold type state (b:N.limits) (p:TLS.Crypto.primitives) (f:X.functions) =
  z:(T.state Ep.local & DB.state){valid b p f (fst z) (snd z)}
unfold type apart (p:TLS.Crypto.primitives) =
  z:Walk.boundary Ep.local control{Sched.live (checked p) (snd z)}
unfold type result (b:N.limits) (p:TLS.Crypto.primitives) (f:X.functions) =
  either (state b p f) (apart p)

let boundary (#b:N.limits) (#p:TLS.Crypto.primitives) (#f:X.functions) (j:nat)
  (out:result b p f) : Walk.boundary Ep.local control =
  match out with | Inl (st,db) -> st,E.Normal (observed j st,db) | Inr bad -> bad

noeq type setup = {
  limits:N.limits; pub:N.public_setup;
  kernel:k:N.kernel Ep.local{pub.certificates == N.public_directory k.credentials};
  decode:Client.decoder (Q.largest pub.certificates); index:nat;
  pr:TLS.Crypto.primitives; parse:TLS.Check.transcript; dh:X.functions;
  strategy:N.strategy
}
let step (e:setup) = Atlas.KeySchedule.ActiveFocusedDH.step e.pr e.dh e.parse
let ready (e:setup) (pc:control) (a:N.action) = Q.eligible (Q.replay e.limits pc.log) a
let drive (e:setup) = pc:control -> a:N.action{ready e pc a} -> Sched.code control
unfold let joint (e:setup) = state e.limits e.pr e.dh
unfold let choice (e:setup) = result e.limits e.pr e.dh
let pc (e:setup) (z:joint e) = observed e.index (fst z)
let enabled_joint (e:setup) = z:joint e -> a:N.action{ready e (pc e z) a} -> D.dist (choice e)

let quiet_next (e:setup) (z:joint e) (a:N.action{not (ready e (pc e z) a)}) :
  Tot (u:joint e{snd u == snd z /\ T.step e.limits e.kernel (fst z) a == D.Return (fst u) /\
    E.run (admin e.decode e.pub.certificates (Q.disclose e.kernel.credentials) e.index e.limits (pc e z) a)
      (step e) (snd z) == D.Return (E.Normal (pc e u,snd u))}) =
  admin_turn e.limits e.pub e.kernel e.decode e.index e.pr e.dh (fst z) (snd z) a (step e);
  match T.step e.limits e.kernel (fst z) a with
  | D.Return st -> st,snd z
  | D.Abort | D.Choice _ _ | D.Weighted _ _ _ -> false_elim ()

let tick (e:setup) (go:drive e) = dispatch e.decode e.pub.certificates (Q.disclose e.kernel.credentials) e.index e.limits go
let turn (e:setup) (go:enabled_joint e) (z:joint e) (a:N.action) : D.dist (choice e) =
  if ready e (pc e z) a then go z a else D.Return (Inl (quiet_next e z a))

let full (e:setup) (cmd:Sched.code control) (db:DB.state) =
  let d = E.run cmd (step e) db in
  D.mass #(E.result (control & DB.state)) d == 1.0R /\ D.supported d (Sched.live (checked e.pr))

let model (e:setup) (go:drive e) (draw:enabled_joint e)
  (normal:(pc:control -> a:N.action{ready e pc a} -> db:DB.state{checked e.pr pc db} -> Lemma (full e (go pc a) db))) :
  Walk.model Ep.local control (joint e) =
  let all (v:control) (a:N.action) (db:DB.state{checked e.pr v db}) : Lemma (full e (tick e go v a) db) =
    if ready e v a then normal v a db in
  {Walk.b=e.limits;k=e.kernel;a=e.strategy;history=(fun v -> v.log);tick=tick e go;step=step e;
   native=fst;pc=pc e;db=snd;synced=(fun z -> ());inv=checked e.pr;normal=all;turn=turn e draw}

let projects (e:setup) (go:drive e) (draw:enabled_joint e) (z:joint e) (a:N.action{ready e (pc e z) a})
  (left:T.state Ep.local -> Tot real) (right:E.result (control & DB.state) -> Tot real) =
  let law = draw z a in let out = boundary #e.limits #e.pr #e.dh e.index in
  D.expect law (fun v -> left (fst (out v))) == D.expect (T.step e.limits e.kernel (fst z) a) left /\
  D.expect law (fun v -> right (snd (out v))) == D.expect (E.run (go (pc e z) a) (step e) (snd z)) right

let local (e:setup) (go:drive e) (draw:enabled_joint e)
  (normal:(v:control -> a:N.action{ready e v a} -> db:DB.state{checked e.pr v db} -> Lemma (full e (go v a) db)))
  (active:(z:joint e -> a:N.action{ready e (pc e z) a} -> l:(T.state Ep.local -> Tot real) ->
    r:(E.result (control & DB.state) -> Tot real) -> Lemma (projects e go draw z a l r))) :
  Test.local (model e go draw normal) =
  [@@FStar.Attributes.inline_let_vc] let m = model e go draw normal in
  fun z a l r ->
    if ready e (pc e z) a then (
      active z a l r;
      [@@FStar.Attributes.inline_let_vc] let out = boundary #e.limits #e.pr #e.dh e.index in
      let each (v:choice e) : Lemma (Walk.native_of m v == fst (out v) /\ Walk.core_of m v == snd (out v)) =
        match v with | Inl (_,_) | Inr _ -> () in
      FStar.Classical.forall_intro each;
      D.expect_ext (draw z a) (fun v -> l (Walk.native_of m v)) (fun v -> l (fst (out v)));
      D.expect_ext (draw z a) (fun v -> r (Walk.core_of m v)) (fun v -> r (snd (out v)));
      assert (m.turn z a == draw z a /\ m.tick (m.pc z) a == go (pc e z) a);
      assert (D.expect (draw z a) (fun v -> l (Walk.native_of m v)) == D.expect (T.step e.limits e.kernel (fst z) a) l);
      assert (D.expect (draw z a) (fun v -> r (Walk.core_of m v)) == D.expect (E.run (go (pc e z) a) (step e) (snd z)) r);
      assert (Walk.local_law m z a l r) by (
        FStar.Tactics.norm [delta_only [`%Walk.local_law];iota;zeta];
        FStar.Tactics.grewrite (quote (m.turn z a)) (quote (draw z a));
        FStar.Tactics.grewrite (quote (m.tick (m.pc z) a)) (quote (go (pc e z) a));
        FStar.Tactics.split (); FStar.Tactics.assumption (); FStar.Tactics.assumption ()))
    else let _ = quiet_next e z a in ()

let clean (e:setup) (go:drive e) (draw:enabled_joint e)
  (normal:(v:control -> a:N.action{ready e v a} -> db:DB.state{checked e.pr v db} -> Lemma (full e (go v a) db)))
  (z:joint e) :
  Lemma (Test.ready (Origin.policy Ep.project) e.index view (Walk.aligned (model e go draw normal) z)) = ()

let origin (e:setup) : joint e =
  initial e.limits e.pr e.parse e.dh e.index;
  {T.world=N.initial e.limits;T.past=[]},DB.initial

module CoreTest = Atlas.KeySchedule.ActiveAppCoreTest
module Index = Atlas.KeySchedule.ActiveAppAcceptanceIndex

let application (#t:Type0) (e:setup) (go:drive e) (draw:enabled_joint e)
  (normal:(v:control -> a:N.action{ready e v a} -> db:DB.state{checked e.pr v db} -> Lemma (full e (go v a) db)))
  (active:(z:joint e -> a:N.action{ready e (pc e z) a} -> l:(T.state Ep.local -> Tot real) ->
    r:(E.result (control & DB.state) -> Tot real) -> Lemma (projects e go draw z a l r)))
  (r:CoreTest.reduction t{CoreTest.certified r /\ r.pr == e.pr /\ r.parse == e.parse /\
    r.dh == Atlas.KeySchedule.DH.completion e.dh /\ r.adversary.act == e.strategy /\
    O.bind r.before r.after == Test.program (model e go draw normal) r.adversary view e.limits.actions (origin e)}) :
  Lemma (let play = T.experiment e.limits e.kernel e.strategy in let track = Origin.policy Ep.project in
    SSProve.Game.gap_le (Index.part play r.adversary false e.index) (Index.part play r.adversary true e.index)
      (CoreTest.cost r +. 2.0R *. D.expect (Walk.walk (model e go draw normal) e.limits.actions (origin e))
        (Test.charge track r.reveals r.adversary e.index view))) =
  Test.application (model e go draw normal) r (Origin.policy Ep.project) e.index view e.limits.actions (origin e)
    (local e go draw normal active) (clean e go draw normal)

let turn_risk (e:setup) (risk:(z:joint e -> a:N.action{ready e (pc e z) a} -> real))
  (z:joint e) (a:N.action) = if ready e (pc e z) a then risk z a else 0.0R

private let enlarge (x y c d upper:real{d <=. upper /\ SSProve.Game.gap_le x y (c +. 2.0R *. d)}) :
  Lemma (SSProve.Game.gap_le x y (c +. 2.0R *. upper)) = ()

let application_budget (#t:Type0) (e:setup) (go:drive e) (draw:enabled_joint e)
  (normal:(v:control -> a:N.action{ready e v a} -> db:DB.state{checked e.pr v db} -> Lemma (full e (go v a) db)))
  (active:(z:joint e -> a:N.action{ready e (pc e z) a} -> l:(T.state Ep.local -> Tot real) ->
    r:(E.result (control & DB.state) -> Tot real) -> Lemma (projects e go draw z a l r)))
  (risk:(z:joint e -> a:N.action{ready e (pc e z) a} -> real))
  (bound:(z:joint e -> a:N.action{ready e (pc e z) a} -> Lemma (D.probability (draw z a) Inr? <=. risk z a)))
  (r:CoreTest.reduction t{CoreTest.certified r /\ r.pr == e.pr /\ r.parse == e.parse /\
    r.dh == Atlas.KeySchedule.DH.completion e.dh /\ r.adversary.act == e.strategy /\
    O.bind r.before r.after == Test.program (model e go draw normal) r.adversary view e.limits.actions (origin e)}) :
  Lemma (let m = model e go draw normal in let u = origin e in let fuel = e.limits.actions in
    let play = T.experiment e.limits e.kernel e.strategy in
    SSProve.Game.gap_le (Index.part play r.adversary false e.index) (Index.part play r.adversary true e.index)
      (CoreTest.cost r +. 2.0R *. (Walk.budget m (turn_risk e risk) fuel u +.
        D.expect (Walk.walk m fuel u) (Test.remainder (Origin.policy Ep.project) r.reveals r.adversary e.index view)))) =
  [@@FStar.Attributes.inline_let_vc] let m = model e go draw normal in
  let each (z:joint e) (a:N.action) : Lemma (D.probability (m.turn z a) Inr? <=. turn_risk e risk z a) =
    assert (m.turn z a == turn e draw z a) by (FStar.Tactics.trefl ());
    if ready e (pc e z) a then (
      assert (m.turn z a == draw z a); assert (turn_risk e risk z a == risk z a); bound z a;
      assert (D.probability #(Walk.branch m) (m.turn z a) Inr? <=. turn_risk e risk z a) by (
        FStar.Tactics.grewrite (quote (m.turn z a)) (quote (draw z a));
        FStar.Tactics.grewrite (quote (turn_risk e risk z a)) (quote (risk z a));
        FStar.Tactics.assumption ()))
    else (
      assert (D.probability #(choice e) (turn e draw z a) Inr? <=. turn_risk e risk z a) by (
        FStar.Tactics.norm [delta_only [`%turn;`%turn_risk];zeta;iota];
        FStar.Tactics.grewrite (quote (ready e (pc e z) a)) (quote false);
        FStar.Tactics.norm [delta_only [`%D.probability;`%D.expect;`%D.indicator];iota;zeta];
        FStar.Tactics.smt ());
      assert (D.probability #(Walk.branch m) (m.turn z a) Inr? <=. turn_risk e risk z a) by (
        FStar.Tactics.grewrite (quote (m.turn z a)) (quote (turn e draw z a)); FStar.Tactics.assumption ())) in
  application e go draw normal active r;
  let track = Origin.policy Ep.project in let fuel = e.limits.actions in let u = origin e in
  Test.charge_bound m track r.reveals r.adversary e.index view (turn_risk e risk) each fuel u;
  let play = T.experiment e.limits e.kernel e.strategy in let d = Walk.walk m fuel u in
  enlarge (Index.part play r.adversary false e.index) (Index.part play r.adversary true e.index) (CoreTest.cost r)
    (D.expect d (Test.charge track r.reveals r.adversary e.index view))
    (Walk.budget m (turn_risk e risk) fuel u +. D.expect d (Test.remainder track r.reveals r.adversary e.index view))

module Game = Atlas.KeySchedule.ActivePairStartupGame
module EH = Atlas.KeySchedule.ActiveSharedStartup
module Risk = Atlas.KeySchedule.ActiveAppTurnRisk
module JRefresh = Atlas.KeySchedule.ActiveSharedRefresh
module Crypto = Atlas.KeySchedule.ClientHelloSampling
module Focus = Atlas.KeySchedule.ActiveFocusedStartup
module Bind = Atlas.KeySchedule.ActiveAppPlanBind
module L = FStar.List.Tot

let received (j:nat) (v:control) (act:N.action) (r:Game.receipt) : control =
  {v with log=(act,r.reply)::v.log;rng=L.append v.rng r.draws;monitor=J.advance_ticket j v.monitor J.Idle;
   offers=Start.remember act r.offer v.offers;arrivals=FlightPlan.forget act v.arrivals}
let client_tick (e:setup) (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (p:Crypto.p256_public_function)
  (cfg:TLS13.Spec.StateMachine.connection_config) (v:control) (act:N.action) : Sched.code control =
  O.bind (Focus.startup policy v.rng (Game.send p cfg)) (fun r -> O.Ret (received e.index v act r))

let shares (e:setup) (z:joint e) = Atlas.KeySchedule.ActiveSeedTable.shares (Proj.trace Ep.project (fst z).past)
let exposure (e:setup) (z:joint e) (out:EH.end_of_turn) = Risk.exposed (shares e z) (snd z) out

let issued (e:setup) (z:joint e) (a:N.action) (v:Start.pair) =
  match snd v with | E.Win -> False | E.Normal (receipt,s) ->
    Store.valid e.pr s /\ Root.roots s /\ (not (exposure e z (snd v)) ==> valid e.limits e.pr e.dh (fst v) s) /\
    observed e.index (fst v) == received e.index (pc e z) a receipt

let rooted (s u:DB.state{Root.roots s /\ TLS.StateExtension.extends s u}) : Lemma (Root.roots u) =
  let zero:TLS.Store.stored = {value=TLS.Secrets.zeros 256;honest=false} in
  TLS.StateExtension.lookup s u TLS.Types.ZERO_SALT TLS.Handles.ZeroSalt {TLS.Store.value=[false];honest=false};
  TLS.StateExtension.lookup s u (TLS.Handles.name_of (TLS.Handles.NoPSK TLS.Types.SHA256)) (TLS.Handles.NoPSK TLS.Types.SHA256) zero;
  TLS.StateExtension.lookup s u TLS.Types.ZERO_IKM (TLS.Handles.ZeroIKM TLS.Types.SHA256) zero

let issuance (e:setup) (z:joint e) (a:N.action)
  (v:Start.pair{Start.related e.pr e.dh e.index (fst z) a (snd z) v /\ Q.synchronized e.limits (fst v)}) :
  Lemma (issued e z a v) =
  Slots.startup e.pr e.dh e.index (fst z) a (snd z) v;
  match snd v with | E.Win -> false_elim () | E.Normal (_,s) -> rooted (snd z) s

let at_start (e:setup) (z:joint e) (a:N.action) (v:Start.pair{issued e z a v}) : choice e =
  let u,out = v in let E.Normal (receipt,s) = out in
  if exposure e z out then Inr (u,E.Normal (received e.index (pc e z) a receipt,s)) else Inl (u,s)

let rec supported_map (#a #b:Type0) (ok:a -> prop) (f:(v:a{ok v} -> Tot b)) (d:D.dist a{D.supported d ok}) :
  Tot (D.dist b) (decreases d) =
  match d with | D.Abort -> D.Abort | D.Return x -> D.Return (f x)
  | D.Choice l r -> D.Choice (supported_map ok f l) (supported_map ok f r)
  | D.Weighted w l r -> D.Weighted w (supported_map ok f l) (supported_map ok f r)

let rec projected (#a #b:Type0) (ok:a -> prop) (f:(v:a{ok v} -> Tot b)) (d:D.dist a{D.supported d ok})
  (g:b -> Tot real) (h:a -> Tot real) :
  Lemma (requires forall (x:a{ok x}). g (f x) == h x)
    (ensures D.expect (supported_map ok f d) g == D.expect d h) (decreases d) =
  match d with | D.Weighted _ l r | D.Choice l r -> projected ok f l g h; projected ok f r g h | _ -> ()

private let rec pull (#a #b:Type0) (f:a -> Tot b) (ok:b -> prop) (d:D.dist a) :
  Lemma (requires D.supported (D.map f d) ok) (ensures D.supported d (fun v -> ok (f v))) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> pull f ok l; pull f ok r | _ -> ()

let returned (e:setup) (z:joint e) (a:N.action) (out:EH.end_of_turn) : E.result (control & DB.state) =
  match out with | E.Win -> E.Win | E.Normal (receipt,s) -> E.Normal (received e.index (pc e z) a receipt,s)

let startup_law (e:setup) (z:joint e) (a:N.action) (policy:Atlas.KeySchedule.RandomTrace.failure_policy)
  (p:Crypto.p256_public_function) (cfg:TLS13.Spec.StateMachine.connection_config) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (law:D.dist Start.pair{D.map fst law == T.step e.limits e.kernel (fst z) a /\
    D.equivalent #EH.end_of_turn (D.map snd law) (E.run (Focus.startup policy (pc e z).rng (Game.send p cfg)) (step e) (snd z)) /\
    D.supported law (Start.related e.pr e.dh e.index (fst z) a (snd z))}) :
  Tot (d:D.dist (choice e){
    (forall l. D.expect d (fun v -> l (fst (boundary #e.limits #e.pr #e.dh e.index v))) == D.expect (T.step e.limits e.kernel (fst z) a) l) /\
    (forall r. D.expect d (fun v -> r (snd (boundary #e.limits #e.pr #e.dh e.index v))) ==
      D.expect (E.run (client_tick e policy p cfg (pc e z) a) (step e) (snd z)) r) /\
    D.probability d Inr? <=. Risk.charge e.dh (shares e z) (snd z)}) =
  [@@FStar.Attributes.inline_let_vc] let ok = issued e z a in
  [@@FStar.Attributes.inline_let_vc] let stamp = at_start e z a in
  [@@FStar.Attributes.inline_let_vc] let sync = Q.synchronized #Ep.local e.limits in
  let rel = Start.related e.pr e.dh e.index (fst z) a (snd z) in
  Q.round e.limits e.kernel (fst z) a; pull #Start.pair #(T.state Ep.local) fst sync law;
  D.supported_conj law rel (fun v -> sync (fst v));
  let one (v:Start.pair) : Lemma (rel v /\ sync (fst v) ==> ok v) =
    if rel v && sync (fst v) then issuance e z a v in
  FStar.Classical.forall_intro one; D.supported_mono law (fun v -> rel v /\ sync (fst v)) ok;
  [@@FStar.Attributes.inline_let_vc] let read = returned e z a in
  [@@FStar.Attributes.inline_let_vc] let out = boundary #e.limits #e.pr #e.dh e.index in
  [@@FStar.Attributes.inline_let_vc] let cmd = Focus.startup policy (pc e z).rng (Game.send p cfg) in
  [@@FStar.Attributes.inline_let_vc] let next (receipt:Game.receipt) : Sched.code control = O.Ret (received e.index (pc e z) a receipt) in
  let each (v:Start.pair{ok v}) : Lemma (out (stamp v) == (fst v,read (snd v)) /\ Inr? (stamp v) == exposure e z (snd v)) =
    match v with | _,E.Win -> false_elim () | _,E.Normal _ -> () in
  FStar.Classical.forall_intro each;
  let left (l:T.state Ep.local -> Tot real) : Lemma (D.expect (supported_map ok stamp law) (fun v -> l (fst (out v))) ==
    D.expect (T.step e.limits e.kernel (fst z) a) l) =
    projected ok stamp law (fun v -> l (fst (out v))) (fun v -> l (fst v)); D.expect_map law fst l in
  let right (r:E.result (control & DB.state) -> Tot real) : Lemma (D.expect (supported_map ok stamp law) (fun v -> r (snd (out v))) ==
    D.expect (E.run (client_tick e policy p cfg (pc e z) a) (step e) (snd z)) r) =
    [@@FStar.Attributes.inline_let_vc] let score = Bind.scored next (step e) r in
    let at (v:EH.end_of_turn) : Lemma (score v == r (read v)) = match v with | E.Win | E.Normal (_,_) -> () in
    FStar.Classical.forall_intro at;
    projected ok stamp law (fun v -> r (snd (out v))) (fun v -> score (snd v));
    D.expect_map #Start.pair #EH.end_of_turn law snd score;
    eliminate forall (t:EH.end_of_turn -> Tot real). D.expect #EH.end_of_turn (D.map snd law) t ==
      D.expect #EH.end_of_turn (E.run cmd (step e) (snd z)) t with score;
    Bind.bound_run cmd next (step e) (snd z) r;
    assert (client_tick e policy p cfg (pc e z) a == O.bind cmd next) by (FStar.Tactics.trefl ());
    assert (D.expect (supported_map ok stamp law) (fun v -> r (snd (out v))) == D.expect #EH.end_of_turn (D.map snd law) score);
    assert (D.expect #EH.end_of_turn (E.run cmd (step e) (snd z)) score ==
      D.expect (E.run (O.bind cmd next) (step e) (snd z)) r) in
  FStar.Classical.forall_intro left; FStar.Classical.forall_intro right;
  [@@FStar.Attributes.inline_let_vc] let stale = Risk.exposed (shares e z) (snd z) in
  projected ok stamp law (D.indicator Inr?) (fun v -> D.indicator #EH.end_of_turn stale (snd v));
  D.expect_map #Start.pair #EH.end_of_turn law snd (D.indicator #EH.end_of_turn stale);
  eliminate forall (t:EH.end_of_turn -> Tot real). D.expect #EH.end_of_turn (D.map snd law) t ==
    D.expect #EH.end_of_turn (E.run cmd (step e) (snd z)) t with (D.indicator #EH.end_of_turn stale);
  Risk.checked_exposed e.pr e.parse e.dh p cfg (shares e z) (snd z) policy (pc e z).rng ();
  assert (D.probability #(choice e) (supported_map ok stamp law) Inr? == D.probability #EH.end_of_turn (D.map snd law) stale);
  assert (D.probability #EH.end_of_turn (E.run cmd (step e) (snd z)) stale <=. Risk.charge e.dh (shares e z) (snd z));
  supported_map ok stamp law

module Endpoints = Atlas.KeySchedule.ActiveClassicalEndpoints
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases

module Reader = Atlas.KeySchedule.ActiveServerHelloIngress
module Clock = Atlas.KeySchedule.ActiveServerClock
module Bytes = TLS13.Bytes

let arrival_view (j:nat) (v:control) (id offered cap:nat) (a:FlightPlan.arrival) : control =
  {v with log=(N.Drive id offered cap,N.Output Bytes.empty (Clock.public_status a.pc))::v.log;
   monitor=J.advance_ticket j v.monitor J.Idle;arrivals=(id,Some a)::v.arrivals}

let ingress_tick (j:nat) (v:control) (id offered cap:nat) (reader:Reader.reader)
  (waiting:FlightPlan.receiving) (ticks:pos) (pending physical:Bytes.bytes)
  (ahead:Bytes.bytes{Bytes.length ahead <= Atlas.KeySchedule.ActiveServerHelloRead.capacity}) : Sched.code control =
  let input = Bytes.take (min offered (Bytes.length pending)) pending in
  O.Ret (arrival_view j v id offered cap (FlightPlan.receive reader waiting ticks input physical ahead))

#push-options "--z3rlimit 40"
let ingress (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat) (#count:pos)
  (keys:U.provisioning count) (bs:list (Alias.binding keys)) (f:Endpoints.parameters pub time n)
  (clock:FStar.SizeT.t) (tail:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (e:setup{e.kernel == Endpoints.kernel keys bs f clock tail ()}) (z:joint e)
  (id offered cap:nat{cap <= (fst z).world.output_left /\ (fst z).world.work_left > 0})
  (c:Atlas.KeySchedule.ActivePairRefresh.cell (fst z) id{Reader.selected c.local /\
    None? c.local.conn.cs_model.model_handshake.hs_client_hello}) :
  Tot (u:joint e{let Ep.Server (Clock.Read ticks) = c.local.pc in
    T.step e.limits e.kernel (fst z) (N.Drive id offered cap) == D.Return (fst u) /\ snd u == snd z /\
    E.run (ingress_tick e.index (pc e z) id offered cap f.reader (FlightPlan.before c.local.conn) ticks
      c.pending c.local.physical c.local.ahead) (step e) (snd z) == D.Return (E.Normal (pc e u,snd u))}) =
  let st = fst z in let db = snd z in let x = c.local in let Ep.Server (Clock.Read ticks) = x.pc in
  let av = min offered (Bytes.length c.pending) in let input = Bytes.take av c.pending in
  let work = min e.limits.per_drive st.world.work_left in let act = N.Drive id offered cap in
  let q = Reader.issue f.reader x input cap in let a = FlightPlan.receive f.reader (FlightPlan.before x.conn) ticks input x.physical x.ahead in
  let t = Cut.Ran id c input cap work q in let next = T.driven e.kernel st id c av cap work act q in
  FlightPlan.receive_exact f.reader x input cap; FlightPlan.record f.reader id c input cap work st.past;
  Q.drive_counters e.index e.limits e.kernel st (Q.replay e.limits st.world.public_log) id c offered cap q;
  TLS.StateExtension.same_stores db db; Start.grow st next t db db;
  Slots.offer_step e.dh (Proj.trace Ep.project st.past) (Proj.tick Ep.project t) db db;
  assert (valid e.limits e.pr e.dh next db);
  assert (Start.offer_at t == None);
  assert (Start.offers_at next.past == Start.offers_at st.past);
  assert (FlightPlan.journal_at next.past == (id,Some a)::FlightPlan.journal_at st.past);
  assert (J.monitor_at e.index next.past == J.advance_ticket e.index (J.monitor_at e.index st.past) J.Idle);
  FStar.List.Tot.Properties.append_l_nil st.world.rng;
  assert (next.world.rng == st.world.rng);
  assert (next.world.public_log == (act,N.Output Bytes.empty (Clock.public_status a.pc))::st.world.public_log);
  assert (observed e.index next == arrival_view e.index (pc e z) id offered cap a);
  assert (not (Atlas.KeySchedule.ActiveServerStartupInstance.select x) /\ not (Atlas.KeySchedule.ActiveServerStartupInstance.awaits_hello x));
  assert (e.kernel.drive N.Server x st.world.rng input cap work == D.Return q);
  T.driven_step e.limits e.kernel st id offered cap c;
  next,db

#pop-options

let startup (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat) (#count:pos)
  (keys:U.provisioning count) (bs:list (Alias.binding keys)) (f:Endpoints.parameters pub time n)
  (clock:FStar.SizeT.t) (tail:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (e:setup{e.kernel == Endpoints.kernel keys bs f clock tail () /\ e.dh == f.x})
  (z:joint e) (id offered cap:nat{cap <= (fst z).world.output_left /\ (fst z).world.work_left > 0})
  (c:N.cell Ep.local{(fst z).world.at id == Some c /\ c.live /\ c.side == N.Client}) (ticks:pos)
  (ep:Game.endpoint ticks{ep == c.local /\ Atlas.KeySchedule.ActiveEndpointStartup.select ep}) :
  Tot (d:D.dist (choice e){let a = N.Drive id offered cap in let cfg = ep.conn.cs_model.model_config in
    (forall l. D.expect d (fun v -> l (fst (boundary #e.limits #e.pr #e.dh e.index v))) == D.expect (T.step e.limits e.kernel (fst z) a) l) /\
    (forall r. D.expect d (fun v -> r (snd (boundary #e.limits #e.pr #e.dh e.index v))) ==
      D.expect (E.run (client_tick e f.policy f.p256 cfg (pc e z) a) (step e) (snd z)) r) /\
    D.probability d Inr? <=. Risk.charge e.dh (shares e z) (snd z)}) =
  let law = Start.startup_draw keys bs f clock tail e.limits id offered cap (fst z) c ticks ep e.pr e.parse e.index (snd z) in
  startup_law e z (N.Drive id offered cap) f.policy f.p256 ep.conn.cs_model.model_config () law

module R = Atlas.KeySchedule.ActiveAppRefreshLedger
module Flight = Atlas.KeySchedule.ActivePairHelloGame
module Ans = Atlas.KeySchedule.Adaptive
module DH = Atlas.KeySchedule.DH

let flight_view (j:nat) (v:control) (act:N.action) (h:N.rng_history) (receipt:Flight.receipt) : control =
  {v with log=(act,receipt.reply)::v.log;rng=h;monitor=J.advance_ticket j v.monitor J.Idle;
   arrivals=FlightPlan.forget act v.arrivals}
let flight_resume (j:nat) (v:control) (act:N.action) : R.resume control =
  fun h receipt _ -> flight_view j v act h receipt
let flight_end (e:setup) (z:joint e) (act:N.action) : R.resume control =
  flight_resume e.index (pc e z) act
let marked (r:R.resumed control) = (fst r).prior_hit || (fst r).mismatch

let flight_ready (e:setup) (z:joint e) (v:R.resumed control) =
  let sample,out = v in match out with | E.Win -> False | E.Normal (ct,s) ->
    Store.valid e.pr s /\ Root.roots s /\
    (not (marked v) ==> valid e.limits e.pr e.dh sample.native s /\ ct == observed e.index sample.native)

module Slot = Atlas.KeySchedule.ActiveExponentPrefix
module Pri = Atlas.KeySchedule.ActiveSharedPreplay
module ST = Atlas.KeySchedule.ActiveSeedTable

// A clean refresh turn (no guarded hit, no probe mismatch) keeps the offer table.
let flight_valid (#a:Type0) (e:setup) (z:joint e) (act:N.action) (limit:nat) (peer:TLS13.Crypto.Spec.x25519_public)
  (finish:R.resume a) (v:R.resumed a{R.read_post e.pr e.dh (snd z) v /\
    R.pre_read e.limits e.index limit e.pr e.parse e.dh (fst z) act (snd z) peer v /\
    R.observed_read limit e.pr e.parse e.dh peer finish v /\ not (fst v).prior_hit /\ not (fst v).mismatch}) :
  Lemma (match snd v with | E.Win -> False | E.Normal (_,s) -> valid e.limits e.pr e.dh (fst v).native s) =
  let sample,out = v in match sample.core,out with | E.Normal (receipt,mid),E.Normal (ct,s) ->
  let st = sample.native in
  rooted (snd z) s;
  let tick::_ = st.past in let ts = Proj.trace Ep.project (fst z).past in
  let t = Proj.tick Ep.project tick in
  assert (Proj.trace Ep.project st.past == t::ts);
  reveal_opaque (`%R.written_core) (R.written_core e.dh (snd z) sample);
  reveal_opaque (`%R.drawn_hit) (R.drawn_hit e.dh (snd z) (fst z) sample);
  [@@FStar.Attributes.inline_let_vc] let sk = R.exponent_of sample.draw in
  assert (mid == Slot.advance e.dh (snd z) sk);
  assert (R.shares (fst z) == ST.shares ts);
  assert (match sk with | None -> True | Some k -> not (L.mem (Slot.key e.dh k) (L.append (Pri.prior (snd z)) (ST.shares ts))));
  (match receipt.Flight.issued with
   | None -> Slots.flight_offers e.pr e.parse e.dh ts t (snd z) s sk None
   | Some (y,raw) ->
     let msg = Atlas.KeySchedule.Encoding.from_bytes raw in
     if TLS13.Bytes.length raw <= limit && Atlas.KeySchedule.ActivePairPrivateGenerate.matches e.parse (DH.encode peer) y msg then (
       eliminate exists material key. sample.draw == Some material /\ e.dh.shared (Flight.exponent material) peer == Some key /\
         Atlas.KeySchedule.ActiveAppPeerFlight.readback e.pr e.parse e.dh mid s (DH.encode peer) y key raw /\
         ct == finish st.world.rng receipt (Some (R.replies e.pr
           (Atlas.KeySchedule.NoPSKExecution.make_nodes (DH.encode peer) y msg msg) mid (DH.encode peer) key raw))
       with (assert (sk == Some (Flight.exponent material));
         assert (e.dh.shared (Flight.exponent material) peer == Some key);
         R.issued_key e.dh sample y material;
         assert (y == Slot.key e.dh (Flight.exponent material));
         assert (mid == Slot.advance e.dh (snd z) (Some (Flight.exponent material)));
         Slots.flight_offers e.pr e.parse e.dh ts t (snd z) s (Some (Flight.exponent material)) (Some (peer,key,raw))))
     else Slots.flight_offers e.pr e.parse e.dh ts t (snd z) s sk None);
  assert (valid e.limits e.pr e.dh st s)
  | _ -> false_elim ()

let flight_proof (e:setup) (z:joint e) (act:N.action) (limit:nat) (peer:TLS13.Crypto.Spec.x25519_public)
  (v:R.resumed control{R.read_post e.pr e.dh (snd z) v /\
    R.pre_read e.limits e.index limit e.pr e.parse e.dh (fst z) act (snd z) peer v /\
    R.observed_read limit e.pr e.parse e.dh peer (flight_end e z act) v}) :
  Lemma (flight_ready e z v) =
  let sample,out = v in match sample.core,out with | E.Normal (receipt,mid),E.Normal (ct,s) ->
  let st = sample.native in
  rooted (snd z) s;
  if not (marked v) then (
    flight_valid e z act limit peer (flight_end e z act) v;
    match receipt.Flight.issued with | None -> () | Some (y,raw) ->
    let msg = Atlas.KeySchedule.Encoding.from_bytes raw in
    if TLS13.Bytes.length raw <= limit && Atlas.KeySchedule.ActivePairPrivateGenerate.matches e.parse (DH.encode peer) y msg then (
      eliminate exists material key. sample.draw == Some material /\ e.dh.shared (Flight.exponent material) peer == Some key /\
        Atlas.KeySchedule.ActiveAppPeerFlight.readback e.pr e.parse e.dh mid s (DH.encode peer) y key raw /\
        ct == flight_end e z act st.world.rng receipt (Some (R.replies e.pr
          (Atlas.KeySchedule.NoPSKExecution.make_nodes (DH.encode peer) y msg msg) mid (DH.encode peer) key raw)) with ()))
  | _ -> false_elim ()

let at_flight (e:setup) (z:joint e) (v:R.resumed control{flight_ready e z v}) : choice e =
  let sample,out = v in let E.Normal (ct,s) = out in
  if marked v then Inr (sample.native,out) else Inl (sample.native,s)

let flight_law (e:setup) (z:joint e) (act:N.action) (limit:nat) (peer:TLS13.Crypto.Spec.x25519_public)
  (d:D.dist (R.resumed control){D.supported d (R.read_post e.pr e.dh (snd z)) /\
    D.supported d (R.pre_read e.limits e.index limit e.pr e.parse e.dh (fst z) act (snd z) peer) /\
    D.supported d (R.observed_read limit e.pr e.parse e.dh peer (flight_end e z act))}) :
  Tot (law:D.dist (choice e){
    (forall l. D.expect law (fun v -> l (fst (boundary #e.limits #e.pr #e.dh e.index v))) == D.expect d (fun v -> l (fst v).native)) /\
    (forall r. D.expect law (fun v -> r (snd (boundary #e.limits #e.pr #e.dh e.index v))) == D.expect d (fun v -> r (snd v))) /\
    D.probability law Inr? == D.probability d marked}) =
  let a = R.read_post #control e.pr e.dh (snd z) in
  let b = R.pre_read #control e.limits e.index limit e.pr e.parse e.dh (fst z) act (snd z) peer in
  let c = R.observed_read limit e.pr e.parse e.dh peer (flight_end e z act) in
  [@@FStar.Attributes.inline_let_vc] let ok = flight_ready e z in
  [@@FStar.Attributes.inline_let_vc] let tag = at_flight e z in
  [@@FStar.Attributes.inline_let_vc] let out = boundary #e.limits #e.pr #e.dh e.index in
  D.supported_conj d a b; D.supported_conj d (fun v -> a v /\ b v) c;
  let each (v:R.resumed control) : Lemma ((a v /\ b v) /\ c v ==> ok v) =
    if a v && b v && c v then flight_proof e z act limit peer v in
  FStar.Classical.forall_intro each; D.supported_mono d (fun v -> (a v /\ b v) /\ c v) ok;
  let pair (v:R.resumed control{ok v}) : Lemma (out (tag v) == ((fst v).native,snd v) /\ Inr? (tag v) == marked v) =
    match snd v with | E.Win -> false_elim () | E.Normal _ -> () in
  FStar.Classical.forall_intro pair;
  let left (l:T.state Ep.local -> Tot real) : Lemma (D.expect (supported_map ok tag d) (fun v -> l (fst (out v))) ==
    D.expect d (fun v -> l (fst v).native)) =
    projected ok tag d (fun v -> l (fst (out v))) (fun v -> l (fst v).native) in
  let right (r:E.result (control & DB.state) -> Tot real) : Lemma (D.expect (supported_map ok tag d) (fun v -> r (snd (out v))) ==
    D.expect d (fun v -> r (snd v))) = projected ok tag d (fun v -> r (snd (out v))) (fun v -> r (snd v)) in
  FStar.Classical.forall_intro left; FStar.Classical.forall_intro right;
  projected ok tag d (D.indicator Inr?) (D.indicator marked);
  supported_map ok tag d

module Buffered = Atlas.KeySchedule.ActiveClassicalFlight
module Mixed = Atlas.KeySchedule.ActiveMixedRefresh
module Hello = Atlas.KeySchedule.ActivePairHello
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module RNG = Atlas.KeySchedule.RandomTrace
module St = Atlas.KeySchedule.ActiveClientStart

private let union_bound (d:D.dist (R.resumed control)) :
  Lemma (D.probability d marked <=. D.probability d (fun v -> R.hit (fst v)) +. D.probability d (fun v -> R.mismatch (fst v))) =
  [@@FStar.Attributes.inline_let_vc] let hit (v:R.resumed control) = R.hit (fst v) in
  [@@FStar.Attributes.inline_let_vc] let miss (v:R.resumed control) = R.mismatch (fst v) in
  let point (v:R.resumed control) : Lemma (D.indicator marked v <=. D.indicator hit v +. D.indicator miss v) =
    if hit v then (if miss v then () else ()) else (if miss v then () else ()) in
  FStar.Classical.forall_intro point;
  D.supported_all d (fun v -> D.indicator marked v <=. D.indicator hit v +. D.indicator miss v);
  D.expect_mono d (D.indicator marked) (fun v -> D.indicator hit v +. D.indicator miss v);
  D.expect_add d (D.indicator hit) (D.indicator miss)

let refresh (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat) (#count:pos)
  (keys:U.provisioning count) (bs:list (Alias.binding keys)) (f:Endpoints.parameters pub time n)
  (clock:FStar.SizeT.t) (tail:N.kernel Ep.local{X.realizes f.x /\ Crypto.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (e:setup{e.kernel == Endpoints.kernel keys bs f clock tail () /\ e.dh == f.x})
  (z:joint e) (id offered cap:nat{cap <= (fst z).world.output_left /\ (fst z).world.work_left > 0})
  (c:Atlas.KeySchedule.ActivePairRefresh.cell (fst z) id) (src:Atlas.KeySchedule.ActiveAuthBranches.source) (ticks:pos)
  (ep:Mixed.endpoint src ticks{ep == c.local /\ Buffered.selected (Alias.directory bs) ep})
  (plan:FlightPlan.flight{FlightPlan.aligned plan ep.conn})
  (peer:TLS13.Crypto.Spec.x25519_public{FlightPlan.peer plan == Some peer})
  (limit:nat{Atlas.KeySchedule.Primitives.agrees limit e.pr}) :
  Tot (law:D.dist (choice e){let act = N.Drive id offered cap in let h = (pc e z).rng in
    let cmd = R.clocked f.policy h e.parse limit peer (FlightPlan.build f.hello plan) (Flight.probe f.x peer)
      (FlightPlan.room plan) cap ticks (flight_end e z act) in
    (forall l. D.expect law (fun v -> l (fst (boundary #e.limits #e.pr #e.dh e.index v))) == D.expect (T.step e.limits e.kernel (fst z) act) l) /\
    (forall r. D.expect law (fun v -> r (snd (boundary #e.limits #e.pr #e.dh e.index v))) == D.expect (E.run cmd (step e) (snd z)) r) /\
    D.probability law Inr? <=. JRefresh.guarded_risk f.x (snd z) (R.shares (fst z)) +.
      D.probability #JRefresh.draw (RNG.ideal_source f.policy (St.representative h) 128) (Flight.probe_mismatch f.x peer)}) =
  [@@FStar.Attributes.inline_let_vc] let st = fst z in
  [@@FStar.Attributes.inline_let_vc] let db = snd z in
  [@@FStar.Attributes.inline_let_vc] let act = N.Drive id offered cap in
  [@@FStar.Attributes.inline_let_vc] let h = st.world.rng in
  [@@FStar.Attributes.inline_let_vc] let d = RNG.ideal_source f.policy (St.representative h) 128 in
  [@@FStar.Attributes.inline_let_vc] let done_ = flight_end e z act in
  assert (SH.ready ep.conn);
  FlightPlan.selected f.hello plan ep.conn peer ();
  let builder = FlightPlan.build f.hello plan in let ready0 = Flight.probe f.x peer in let room0 = FlightPlan.room plan in
  let raw = R.refresh_draw (Alias.directory bs) f e.limits e.kernel id offered cap st c ep ticks peer limit e.pr e.parse db builder ready0 room0 done_ in
  let cmd = R.clocked f.policy h e.parse limit peer builder ready0 room0 cap ticks done_ in
  let exact (l:T.state Ep.local -> Tot real) (r:E.result (control & DB.state) -> Tot real) :
    Lemma (D.expect raw (fun v -> l (R.native (fst v))) == D.expect (T.step e.limits e.kernel st act) l /\
      D.expect raw (fun v -> r (snd v)) == D.expect (E.run cmd (step e) db) r /\
      D.probability raw (fun v -> R.hit (fst v)) <=. JRefresh.guarded_risk f.x db (R.shares st) /\
      D.probability raw (fun v -> R.mismatch (fst v)) == D.probability #JRefresh.draw d (Flight.probe_mismatch f.x peer) /\
      D.supported raw (R.read_post e.pr f.x db) /\ D.supported raw (R.observed_read limit e.pr e.parse f.x peer done_) /\
      D.supported raw (R.pre_read e.limits e.index limit e.pr e.parse f.x st act db peer)) =
    R.clocked_refresh keys bs f clock tail () e.limits id offered cap st c src ticks ep peer e.index limit e.pr e.parse db done_ builder l r in
  exact (fun _ -> 0.0R) (fun _ -> 0.0R);
  let law = flight_law e z act limit peer raw in
  let nl (l:T.state Ep.local -> Tot real) : Lemma (D.expect law (fun v -> l (fst (boundary #e.limits #e.pr #e.dh e.index v))) ==
    D.expect (T.step e.limits e.kernel st act) l) =
    exact l (fun _ -> 0.0R);
    eliminate forall (t:T.state Ep.local -> Tot real).
      D.expect law (fun v -> t (fst (boundary #e.limits #e.pr #e.dh e.index v))) ==
      D.expect raw (fun v -> t (fst v).native) with l;
    assert ((fun (v:R.resumed control) -> l (fst v).native) ==
      (fun v -> l (R.native (fst v)))) by (FStar.Tactics.trefl ()) in
  let cr (r:E.result (control & DB.state) -> Tot real) : Lemma (D.expect law (fun v -> r (snd (boundary #e.limits #e.pr #e.dh e.index v))) ==
    D.expect (E.run cmd (step e) db) r) =
    exact (fun _ -> 0.0R) r in
  FStar.Classical.forall_intro nl; FStar.Classical.forall_intro cr;
  union_bound raw;
  law

let refresh_tick (e:setup) (codec:Buffered.functions) (policy:RNG.failure_policy) (v:control)
  (id offered cap limit:nat) : option (Sched.code control) =
  match FlightPlan.select id v.arrivals with | None -> None | Some p ->
    let act = N.Drive id offered cap in
    Some (R.clocked policy v.rng e.parse limit p.pk (FlightPlan.build codec p.flight) (Flight.probe e.dh p.pk)
      (FlightPlan.room p.flight) cap p.ticks (flight_resume e.index v act))

let selected_refresh (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat) (#count:pos)
  (keys:U.provisioning count) (bs:list (Alias.binding keys)) (f:Endpoints.parameters pub time n)
  (clock:FStar.SizeT.t) (tail:N.kernel Ep.local{X.realizes f.x /\ Crypto.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (e:setup{e.kernel == Endpoints.kernel keys bs f clock tail () /\ e.dh == f.x})
  (z:joint e) (id offered cap:nat{cap <= (fst z).world.output_left /\ (fst z).world.work_left > 0})
  (src:Atlas.KeySchedule.ActiveAuthBranches.source)
  (p:FlightPlan.selection{FlightPlan.select id (pc e z).arrivals == Some p})
  (c:Atlas.KeySchedule.ActivePairRefresh.cell (fst z) id{Atlas.KeySchedule.ActiveSessionChain.slot (fst z).world (fst z).past id /\
    Buffered.selected (Alias.directory bs) c.local})
  (ep:Mixed.endpoint src p.ticks{ep == c.local})
  (limit:nat{Atlas.KeySchedule.Primitives.agrees limit e.pr}) :
  Tot (law:D.dist (choice e){let act = N.Drive id offered cap in
    (forall l. D.expect law (fun v -> l (fst (boundary #e.limits #e.pr #e.dh e.index v))) == D.expect (T.step e.limits e.kernel (fst z) act) l) /\
    (match refresh_tick e f.hello f.policy (pc e z) id offered cap limit with | None -> False | Some cmd ->
      (forall r. D.expect law (fun v -> r (snd (boundary #e.limits #e.pr #e.dh e.index v))) == D.expect (E.run cmd (step e) (snd z)) r)) /\
    D.probability law Inr? <=. JRefresh.guarded_risk f.x (snd z) (R.shares (fst z)) +.
      D.probability #JRefresh.draw (RNG.ideal_source f.policy (St.representative (pc e z).rng) 128) (Flight.probe_mismatch f.x p.pk)}) =
  FlightPlan.current (fst z).world (fst z).past id c p;
  [@@FStar.Attributes.inline_let_vc] let act = N.Drive id offered cap in
  assert (refresh_tick e f.hello f.policy (pc e z) id offered cap limit ==
    Some (R.clocked f.policy (pc e z).rng e.parse limit p.pk (FlightPlan.build f.hello p.flight)
      (Flight.probe f.x p.pk) (FlightPlan.room p.flight) cap p.ticks (flight_end e z act))) by (
        FStar.Tactics.norm [delta_only [`%refresh_tick;`%flight_end];iota;zeta];
        FStar.Tactics.grewrite (quote (FlightPlan.select id (pc e z).arrivals)) (quote (Some #FlightPlan.selection p));
        FStar.Tactics.grewrite (quote e.dh) (quote f.x);
        FStar.Tactics.trefl ());
  refresh keys bs f clock tail () e z id offered cap c src p.ticks ep p.flight p.pk limit
