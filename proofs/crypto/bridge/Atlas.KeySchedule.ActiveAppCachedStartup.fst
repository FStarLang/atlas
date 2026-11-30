module Atlas.KeySchedule.ActiveAppCachedStartup

module C = Atlas.KeySchedule.ActiveAppController
module F = Atlas.KeySchedule.ActiveAppFlightCache
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module P = Atlas.KeySchedule.ActiveTraceProjection
module Slots = Atlas.KeySchedule.ActiveAppPeerHistory
module Risk = Atlas.KeySchedule.ActiveAppTurnRisk
module L = Atlas.KeySchedule.ActiveAppStartupLedger
module E = SSProve.Stopped
module D = SSProve.Distribution
module W = Atlas.KeySchedule.ActiveAppCachedWalk
module Q = Atlas.KeySchedule.ActiveAppQuiet
module Game = Atlas.KeySchedule.ActivePairStartupGame
module Shared = Atlas.KeySchedule.ActiveSharedStartup
module DB = TLS.Components
open FStar.Real

let retained (e:C.setup) (z:F.aligned e) (sample:L.pair) =
  let u,out = sample in match out with | E.Win -> False | E.Normal (_,db) ->
    not (Risk.exposed (C.shares e (fst z)) (snd (fst z)) out) ==> F.sound (P.trace Ep.project u.past) (snd z) db

let frame (e:C.setup) (z:F.aligned e) (a:N.action)
  (sample:L.pair{let st,db = fst z in L.related e.pr e.dh e.index st a db sample}) :
  Lemma (retained e z sample) =
  let joint,xs = z in let st,db = joint in let u,out = sample in
  Slots.startup e.pr e.dh e.index st a db sample;
  match out with | E.Win -> false_elim () | E.Normal (_,after) ->
  if not (Risk.exposed (C.shares e (fst z)) db out) then (
    let old = P.trace Ep.project st.past in let now = P.trace Ep.project u.past in
    let each (v:F.entry) (key:TLS13.Crypto.Spec.x25519_shared_secret) (bit:bool) :
      Lemma (F.tracked old v key bit db ==> F.tracked now v key bit after) =
      introduce _ ==> _ with (
        F.frame v key bit db after;
        assert (Slots.stamp now after v.peer v.own key bit)) in
    FStar.Classical.forall_intro_3 each; F.sound_map old now xs db after)

let support (e:C.setup) (z:F.aligned e) (a:N.action)
  (raw:D.dist L.pair{let st,db = fst z in D.supported raw (L.related e.pr e.dh e.index st a db)}) :
  Lemma (D.supported raw (retained e z)) =
  let st,db = fst z in let rel = L.related e.pr e.dh e.index st a db in
  let each (sample:L.pair) : Lemma (rel sample ==> retained e z sample) =
    introduce _ ==> _ with (frame e z a sample) in
  FStar.Classical.forall_intro each; D.supported_mono raw rel (retained e z)

let received (e:C.setup) (s:F.state) (a:N.action) (receipt:Game.receipt) : F.state =
  {s with base=C.received e.index s.base a receipt}

let returned (e:C.setup) (s:F.state) (a:N.action) (out:Shared.end_of_turn) : E.result (F.state & DB.state) =
  match out with | E.Win -> E.Win | E.Normal (receipt,db) -> E.Normal (received e s a receipt,db)

let usable (e:C.setup) (z:F.aligned e) (a:N.action) (v:L.pair) =
  C.issued e (fst z) a v /\ retained e z v

let pack (e:C.setup) (z:F.aligned e) (a:N.action) (v:L.pair{usable e z a v}) :
  b:W.branch e{W.boundary e b == (fst v,returned e (F.control e z) a (snd v)) /\
    Inr? b == Risk.exposed (C.shares e (fst z)) (snd (fst z)) (snd v)} =
  let u,out = v in let E.Normal (_,db) = out in
  if Risk.exposed (C.shares e (fst z)) (snd (fst z)) out then Inr (u,returned e (F.control e z) a out)
  else Inl ((u,db),snd z)

unfold let receipt_law (e:C.setup) (s:F.state) (a:N.action) (xs:list nat) (db:DB.state) (raw:D.dist Shared.end_of_turn) (law:D.dist (W.branch e)) =
  (forall (r:E.result (F.state & DB.state) -> Tot real).
    D.expect law (fun v -> r (snd (W.boundary e v))) == D.expect raw (fun out -> r (returned e s a out))) /\
  D.probability #(W.branch e) law Inr? == D.probability raw (Risk.exposed xs db)

let lift (e:C.setup) (z:F.aligned e) (a:N.action)
  (raw:D.dist L.pair{let st,db = fst z in D.map fst raw == T.step e.limits e.kernel st a /\
    D.supported raw (L.related e.pr e.dh e.index st a db)}) :
  Tot (law:D.dist (W.branch e){
    (forall l. D.expect law (fun v -> l (fst (W.boundary e v))) == D.expect (T.step e.limits e.kernel (fst (fst z)) a) l) /\
    receipt_law e (F.control e z) a (C.shares e (fst z)) (snd (fst z)) (D.map #L.pair #Shared.end_of_turn snd raw) law}) =
  let joint = fst z in let st = fst joint in let db = snd joint in
  [@@FStar.Attributes.inline_let_vc] let rel = L.related e.pr e.dh e.index st a db in
  [@@FStar.Attributes.inline_let_vc] let sync (v:L.pair) = Q.synchronized e.limits (fst v) in
  [@@FStar.Attributes.inline_let_vc] let ok = usable e z a in
  [@@FStar.Attributes.inline_let_vc] let tag = pack e z a in
  Q.round e.limits e.kernel st a;
  Atlas.KeySchedule.ActivePairStartupResidual.pull raw fst (Q.synchronized #Ep.local e.limits);
  D.supported_conj raw rel sync;
  let one (v:L.pair) : Lemma (rel v /\ sync v ==> ok v) =
    introduce _ ==> _ with (C.issuance e joint a v; frame e z a v) in
  FStar.Classical.forall_intro one; D.supported_mono raw (fun v -> rel v /\ sync v) ok;
  [@@FStar.Attributes.inline_let_vc] let law = C.supported_map ok tag raw in
  let left (l:T.state Ep.local -> Tot real) : Lemma (D.expect law (fun b -> l (fst (W.boundary e b))) == D.expect (T.step e.limits e.kernel st a) l) =
    C.projected ok tag raw (fun b -> l (fst (W.boundary e b))) (fun v -> l (fst v));
    D.expect_map raw fst l in
  let right (r:E.result (F.state & DB.state) -> Tot real) : Lemma (D.expect law (fun b -> r (snd (W.boundary e b))) ==
    D.expect (D.map snd raw) (fun out -> r (returned e (F.control e z) a out))) =
    [@@FStar.Attributes.inline_let_vc] let score out = r (returned e (F.control e z) a out) in
    C.projected ok tag raw (fun b -> r (snd (W.boundary e b))) (fun v -> score (snd v));
    D.expect_map #L.pair #Shared.end_of_turn raw snd score in
  FStar.Classical.forall_intro left; FStar.Classical.forall_intro right;
  [@@FStar.Attributes.inline_let_vc] let stale = Risk.exposed (C.shares e (fst z)) (snd (fst z)) in
  C.projected ok tag raw (D.indicator Inr?) (fun v -> D.indicator #Shared.end_of_turn stale (snd v));
  D.expect_map #L.pair #Shared.end_of_turn raw snd (D.indicator #Shared.end_of_turn stale);
  assert (D.probability #(W.branch e) law Inr? == D.probability #Shared.end_of_turn (D.map #L.pair #Shared.end_of_turn snd raw) stale);
  law

module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Alias = Atlas.KeySchedule.ActiveAliases
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Focus = Atlas.KeySchedule.ActiveFocusedStartup
module Bind = Atlas.KeySchedule.ActiveAppPlanBind
module O = SSProve.Oracle
module S = Atlas.KeySchedule.ActiveAppScheduler

let resume (e:C.setup) (s:F.state) (a:N.action) (receipt:Game.receipt) : S.code F.state =
  O.Ret (received e s a receipt)

let command (e:C.setup) (policy:Atlas.KeySchedule.RandomTrace.failure_policy)
  (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function) (cfg:TLS13.Spec.StateMachine.connection_config)
  (s:F.state) (a:N.action) : S.code F.state =
  O.bind (Focus.startup policy s.base.rng (Game.send p cfg)) (resume e s a)

unfold let score_of (e:C.setup) (s:F.state) (a:N.action) (r:E.result (F.state & DB.state) -> Tot real) (out:Shared.end_of_turn) =
  r (returned e s a out)

let scored (e:C.setup) (s:F.state) (a:N.action)
  (cmd:S.code Game.receipt) (db:DB.state) (r:E.result (F.state & DB.state) -> Tot real) :
  Lemma (D.expect (E.run (O.bind cmd (resume e s a)) (C.step e) db) r ==
    D.expect #Shared.end_of_turn (E.run cmd (C.step e) db) (score_of e s a r)) =
  [@@FStar.Attributes.inline_let_vc] let next = resume e s a in
  let each (out:Shared.end_of_turn) : Lemma (Bind.scored next (C.step e) r out == r (returned e s a out)) =
    match out with | E.Win | E.Normal (_,_) -> () in
  FStar.Classical.forall_intro each; Bind.bound_run cmd next (C.step e) db r;
  D.expect_ext #Shared.end_of_turn (E.run cmd (C.step e) db) (Bind.scored next (C.step e) r) (score_of e s a r)

let equivalent_at (#t:Type0) (x y:D.dist t{D.equivalent x y}) (score:t -> Tot real) :
  Lemma (D.expect x score == D.expect y score) =
  eliminate forall (test:t -> Tot real). D.expect x test == D.expect y test with score

private let cost (e:C.setup) (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function)
  (cfg:TLS13.Spec.StateMachine.connection_config) (xs:list nat) (db:DB.state)
  (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (h:N.rng_history) (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (D.probability #Shared.end_of_turn (E.run (Focus.startup policy h (Game.send p cfg)) (C.step e) db)
    (Risk.exposed xs db) <=. Risk.charge e.dh xs db) =
  Risk.checked_exposed e.pr e.parse e.dh p cfg xs db policy h ()

private let transport (e:C.setup) (s:F.state) (a:N.action) (xs:list nat) (db:DB.state) (cmd:S.code Game.receipt)
  (raw:D.dist Shared.end_of_turn{D.equivalent raw (E.run cmd (C.step e) db)})
  (bound:real{D.probability #Shared.end_of_turn (E.run cmd (C.step e) db) (Risk.exposed xs db) <=. bound})
  (law:D.dist (W.branch e){receipt_law e s a xs db raw law}) :
  Lemma ((forall (r:E.result (F.state & DB.state) -> Tot real). D.expect law (fun v -> r (snd (W.boundary e v))) ==
    D.expect (E.run (O.bind cmd (resume e s a)) (C.step e) db) r) /\ D.probability #(W.branch e) law Inr? <=. bound) =
  let test (r:E.result (F.state & DB.state) -> Tot real) : Lemma (D.expect law (fun v -> r (snd (W.boundary e v))) ==
    D.expect (E.run (O.bind cmd (resume e s a)) (C.step e) db) r) =
    [@@FStar.Attributes.inline_let_vc] let score = score_of e s a r in
    calc (==) {
      D.expect law (fun v -> r (snd (W.boundary e v)));
      == { eliminate forall (t:E.result (F.state & DB.state) -> Tot real).
             D.expect law (fun v -> t (snd (W.boundary e v))) == D.expect raw (fun out -> t (returned e s a out)) with r;
           D.expect_ext #Shared.end_of_turn raw (fun out -> r (returned e s a out)) score }
         D.expect #Shared.end_of_turn raw score;
      == { equivalent_at #Shared.end_of_turn raw (E.run cmd (C.step e) db) score }
         D.expect #Shared.end_of_turn (E.run cmd (C.step e) db) score;
      == { scored e s a cmd db r }
         D.expect (E.run (O.bind cmd (resume e s a)) (C.step e) db) r;
    } in
  FStar.Classical.forall_intro test;
  eliminate forall (t:Shared.end_of_turn -> Tot real). D.expect raw t ==
    D.expect (E.run cmd (C.step e) db) t with (D.indicator #Shared.end_of_turn (Risk.exposed xs db))

let startup (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat) (#count:pos)
  (keys:Prov.provisioning count) (bs:list (Alias.binding keys)) (f:End.parameters pub time n)
  (clock:FStar.SizeT.t) (tail:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.dh == f.x}) (z:F.aligned e)
  (id offered cap:nat{cap <= (fst (fst z)).world.output_left /\ (fst (fst z)).world.work_left > 0})
  (cell:N.cell Ep.local{(fst (fst z)).world.at id == Some cell /\ cell.live /\ cell.side == N.Client})
  (ticks:pos) (ep:Game.endpoint ticks{ep == cell.local /\ Atlas.KeySchedule.ActiveEndpointStartup.select ep}) :
  Tot (law:D.dist (W.branch e){let st,db = fst z in let act = N.Drive id offered cap in
    let cmd = command e f.policy f.p256 ep.conn.cs_model.model_config (F.control e z) act in
    (forall l. D.expect law (fun v -> l (fst (W.boundary e v))) == D.expect (T.step e.limits e.kernel st act) l) /\
    (forall r. D.expect law (fun v -> r (snd (W.boundary e v))) == D.expect (E.run cmd (C.step e) db) r) /\
    D.probability law Inr? <=. Risk.charge e.dh (C.shares e (fst z)) db}) =
  let st = fst (fst z) in let db = snd (fst z) in let s = F.control e z in let act = N.Drive id offered cap in let cfg = ep.conn.cs_model.model_config in
  let raw = L.startup_draw keys bs f clock tail e.limits id offered cap st cell ticks ep e.pr e.parse e.index db in
  let law = lift e z act raw in
  [@@FStar.Attributes.inline_let_vc] let cmd = Focus.startup f.policy s.base.rng (Game.send f.p256 cfg) in
  cost e f.p256 cfg (C.shares e (fst z)) (snd (fst z)) f.policy s.base.rng ();
  transport e (F.control e z) act (C.shares e (fst z)) (snd (fst z)) cmd (D.map #L.pair #Shared.end_of_turn snd raw) (Risk.charge e.dh (C.shares e (fst z)) db) law;
  law
