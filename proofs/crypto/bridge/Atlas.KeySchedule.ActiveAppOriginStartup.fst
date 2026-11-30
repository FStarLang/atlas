module Atlas.KeySchedule.ActiveAppOriginStartup

module A = Atlas.KeySchedule.ActiveAppWriterAgreement
module W = Atlas.KeySchedule.ActiveAppOriginWalk
module C = Atlas.KeySchedule.ActiveAppController
module Cache = Atlas.KeySchedule.ActiveAppFlightCache
module Startup = Atlas.KeySchedule.ActiveAppCachedStartup
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module Hist = Atlas.KeySchedule.ActiveAppPeerHistory
module P = Atlas.KeySchedule.ActiveTraceProjection
module Ledger = Atlas.KeySchedule.ActiveAppStartupLedger
module Risk = Atlas.KeySchedule.ActiveAppTurnRisk
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Quiet = Atlas.KeySchedule.ActiveAppQuiet
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module D = SSProve.Distribution
module E = SSProve.Stopped
module B = TLS13.Bytes
module Ag = Atlas.KeySchedule.ActiveAgreement
module S = TLS13.Spec.StateMachine
module DB = TLS.Components
module Pull = Atlas.KeySchedule.ActivePairStartupResidual
module Shared = Atlas.KeySchedule.ActiveSharedStartup
module Game = Atlas.KeySchedule.ActivePairStartupGame
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Alias = Atlas.KeySchedule.ActiveAliases
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
open FStar.Real

let unchanged (id:N.sid) (st u:T.state Ep.local) =
  forall j. j <> id ==> u.world.at j == st.world.at j

let drive (limits:N.limits) (k:N.kernel Ep.local) (st:T.state Ep.local) (id offered cap:nat)
  (c:N.cell Ep.local{st.world.at id == Some c /\ c.live /\ cap <= st.world.output_left /\ st.world.work_left > 0}) :
  Lemma (D.supported (T.step limits k st (N.Drive id offered cap)) (unchanged id st)) =
  let av = min offered (B.length c.pending) in let work = min limits.per_drive st.world.work_left in
  let act = N.Drive id offered cap in let ds = k.drive c.side c.local st.world.rng (B.take av c.pending) cap work in
  let next = T.drive_result k st id c av cap work act in
  let each (q:N.quantum Ep.local c.side av cap) : Lemma (D.supported (next q) (unchanged id st)) =
    Chain.drive_table st.world id c av cap work q;
    let u = T.driven k st id c av cap work act q in assert (next q == D.Return u) in
  FStar.Classical.forall_intro each; D.supported_all ds (fun q -> D.supported (next q) (unchanged id st));
  D.supported_bind ds next (unchanged id st); T.driven_step limits k st id offered cap c

let clean (e:C.setup) (z:W.state e) (out:Ledger.pair) =
  let u,result = out in match result with | E.Win -> False | E.Normal (_,after) ->
    not (Risk.exposed (C.shares e (fst z)) (snd (fst z)) result) ==> forall j. A.origin_at u after (snd z) j

let frame (e:C.setup) (z:W.state e) (id offered cap:nat)
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.side == N.Client}) (out:Ledger.pair) :
  Lemma (requires (let st,db = fst z in unchanged id st (fst out) /\
    Ledger.related e.pr e.dh e.index st (N.Drive id offered cap) db out))
    (ensures clean e z out) =
  let st,db = fst z in let act = N.Drive id offered cap in let u,result = out in
  Hist.startup e.pr e.dh e.index st act db out;
  let E.Normal (_,after) = result in
  if not (Risk.exposed (C.shares e (fst z)) db result) then (
    let old = P.trace Ep.project st.past in let now = P.trace Ep.project u.past in
    let each (j:N.sid) : Lemma (A.origin_at u after (snd z) j) =
      match Cache.lookup j (snd z) with | None -> () | Some slot ->
      assert (A.linked_at e z j);
      let Some cell = st.world.at j in assert (j <> id /\ u.world.at j == Some cell);
      eliminate exists (l:Ag.local) (sel:S.server_handshake_selection) (bit:bool).
        A.anchored cell.local.conn l sel /\ Cache.matches slot l /\ Cache.tracked old slot l.shared bit db
      with (
        Cache.frame slot l.shared bit db after;
        assert (Hist.stamp now after slot.peer slot.own l.shared bit);
        introduce exists (m:Ag.local) (s:S.server_handshake_selection) (b:bool).
          A.anchored cell.local.conn m s /\ Cache.matches slot m /\ Cache.tracked now slot m.shared b after
          with l sel bit and ()) in
    FStar.Classical.forall_intro each)

let usable (e:C.setup) (z:W.state e) (a:N.action) (out:Ledger.pair) =
  Startup.usable e z a out /\ clean e z out

let pack (e:C.setup) (z:W.state e) (a:N.action) (out:Ledger.pair{usable e z a out}) :
  b:W.branch e{W.boundary e b == (fst out,Startup.returned e (Cache.control e z) a (snd out)) /\
    Inr? b == Risk.exposed (C.shares e (fst z)) (snd (fst z)) (snd out)} =
  let u,result = out in let E.Normal (_,db) = result in
  if Risk.exposed (C.shares e (fst z)) (snd (fst z)) result then Inr (u,Startup.returned e (Cache.control e z) a result) else Inl ((u,db),snd z)

let lift (e:C.setup) (z:W.state e) (id offered cap:nat{let st = fst (fst z) in cap <= st.world.output_left /\ st.world.work_left > 0})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Client})
  (raw:D.dist Ledger.pair{let st,db = fst z in let a = N.Drive id offered cap in
    D.map fst raw == T.step e.limits e.kernel st a /\ D.supported raw (Ledger.related e.pr e.dh e.index st a db)}) :
  Tot (d:D.dist (W.branch e){let st = fst (fst z) in let db = snd (fst z) in let a = N.Drive id offered cap in
    (forall l. D.expect d (fun b -> l (fst (W.boundary e b))) == D.expect (T.step e.limits e.kernel st a) l) /\
    (forall r. D.expect d (fun b -> r (snd (W.boundary e b))) ==
      D.expect raw (fun out -> r (Startup.returned e (Cache.control e z) a (snd out)))) /\
    D.probability d Inr? == D.probability raw (fun out -> Risk.exposed (C.shares e (fst z)) db (snd out))}) =
  [@@FStar.Attributes.inline_let_vc] let st = fst (fst z) in
  [@@FStar.Attributes.inline_let_vc] let db = snd (fst z) in
  [@@FStar.Attributes.inline_let_vc] let a = N.Drive id offered cap in
  let rel = Ledger.related e.pr e.dh e.index st a db in
  let sync (out:Ledger.pair) = Quiet.synchronized e.limits (fst out) in
  let kept (out:Ledger.pair) = unchanged id st (fst out) in
  drive e.limits e.kernel st id offered cap c; Pull.pull raw fst (unchanged id st);
  Quiet.round e.limits e.kernel st a; Pull.pull raw fst (Quiet.synchronized #Ep.local e.limits);
  D.supported_conj raw rel sync; D.supported_conj raw (fun out -> rel out /\ sync out) kept;
  let each (out:Ledger.pair) : Lemma ((rel out /\ sync out) /\ kept out ==> usable e z a out) =
    introduce _ ==> _ with (C.issuance e (fst z) a out; Startup.frame e z a out; frame e z id offered cap c out) in
  FStar.Classical.forall_intro each;
  D.supported_mono raw (fun out -> (rel out /\ sync out) /\ kept out) (usable e z a);
  [@@FStar.Attributes.inline_let_vc] let d = C.supported_map (usable e z a) (pack e z a) raw in
  let left (l:T.state Ep.local -> Tot FStar.Real.real) : Lemma (D.expect d (fun b -> l (fst (W.boundary e b))) ==
    D.expect (T.step e.limits e.kernel st a) l) =
    C.projected (usable e z a) (pack e z a) raw (fun b -> l (fst (W.boundary e b))) (fun out -> l (fst out)); D.expect_map raw fst l in
  let right (r:E.result (Cache.state & DB.state) -> Tot FStar.Real.real) : Lemma (D.expect d (fun b -> r (snd (W.boundary e b))) ==
    D.expect raw (fun out -> r (Startup.returned e (Cache.control e z) a (snd out)))) =
    C.projected (usable e z a) (pack e z a) raw (fun b -> r (snd (W.boundary e b))) (fun out -> r (Startup.returned e (Cache.control e z) a (snd out))) in
  FStar.Classical.forall_intro left; FStar.Classical.forall_intro right;
  C.projected (usable e z a) (pack e z a) raw (D.indicator #(W.branch e) Inr?) (D.indicator #Ledger.pair (fun out -> Risk.exposed (C.shares e (fst z)) db (snd out)));
  assert (D.probability #(W.branch e) d Inr? == D.probability #Ledger.pair raw (fun out -> Risk.exposed (C.shares e (fst z)) db (snd out))); d

let startup (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat) (#count:pos)
  (keys:Prov.provisioning count) (bs:list (Alias.binding keys)) (f:End.parameters pub time n)
  (clock:FStar.SizeT.t) (tail:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.dh == f.x}) (z:W.state e)
  (id offered cap:nat{cap <= (fst (fst z)).world.output_left /\ (fst (fst z)).world.work_left > 0})
  (cell:N.cell Ep.local{(fst (fst z)).world.at id == Some cell /\ cell.live /\ cell.side == N.Client})
  (ticks:pos) (ep:Game.endpoint ticks{ep == cell.local /\ Atlas.KeySchedule.ActiveEndpointStartup.select ep}) :
  Tot (d:D.dist (W.branch e){let st = fst (fst z) in let db = snd (fst z) in let a = N.Drive id offered cap in
    let cmd = Startup.command e f.policy f.p256 ep.conn.cs_model.model_config (Cache.control e z) a in
    (forall l. D.expect d (fun b -> l (fst (W.boundary e b))) == D.expect (T.step e.limits e.kernel st a) l) /\
    (forall r. D.expect d (fun b -> r (snd (W.boundary e b))) == D.expect (E.run cmd (C.step e) db) r) /\
    D.probability d Inr? <=. Risk.charge e.dh (C.shares e (fst z)) db}) =
  [@@FStar.Attributes.inline_let_vc] let st = fst (fst z) in
  [@@FStar.Attributes.inline_let_vc] let db = snd (fst z) in
  [@@FStar.Attributes.inline_let_vc] let pc = Cache.control e z in
  [@@FStar.Attributes.inline_let_vc] let a = N.Drive id offered cap in
  [@@FStar.Attributes.inline_let_vc] let cfg = ep.conn.cs_model.model_config in
  [@@FStar.Attributes.inline_let_vc] let raw = Ledger.startup_draw keys bs f clock tail e.limits id offered cap st cell ticks ep e.pr e.parse e.index db in
  [@@FStar.Attributes.inline_let_vc] let d = lift e z id offered cap cell raw in
  [@@FStar.Attributes.inline_let_vc] let head = Atlas.KeySchedule.ActiveFocusedStartup.startup f.policy pc.base.rng (Game.send f.p256 cfg) in
  [@@FStar.Attributes.inline_let_vc] let ds = D.map #Ledger.pair #Shared.end_of_turn snd raw in
  [@@FStar.Attributes.inline_let_vc] let core = E.run head (C.step e) db in
  let right (r:E.result (Cache.state & DB.state) -> Tot real) : Lemma (D.expect d (fun b -> r (snd (W.boundary e b))) ==
    D.expect (E.run (Startup.command e f.policy f.p256 cfg pc a) (C.step e) db) r) =
    [@@FStar.Attributes.inline_let_vc] let score (out:Shared.end_of_turn) = r (Startup.returned e pc a out) in
    eliminate forall (test:E.result (Cache.state & DB.state) -> Tot real).
      D.expect d (fun b -> test (snd (W.boundary e b))) ==
      D.expect raw (fun out -> test (Startup.returned e pc a (snd out))) with r;
    D.expect_map #Ledger.pair #Shared.end_of_turn raw snd score;
    Startup.equivalent_at ds core score; Startup.scored e pc a head db r in
  FStar.Classical.forall_intro right;
  [@@FStar.Attributes.inline_let_vc] let mark = D.indicator #Shared.end_of_turn (Risk.exposed (C.shares e (fst z)) db) in
  assert (D.probability #(W.branch e) d Inr? == D.probability #Ledger.pair raw (fun out -> Risk.exposed (C.shares e (fst z)) db (snd out)));
  D.expect_ext raw (D.indicator #Ledger.pair (fun out -> Risk.exposed (C.shares e (fst z)) db (snd out))) (fun out -> mark (snd out));
  D.expect_map #Ledger.pair #Shared.end_of_turn raw snd mark; Startup.equivalent_at ds core mark;
  Risk.checked_exposed e.pr e.parse e.dh f.p256 cfg (C.shares e (fst z)) db f.policy pc.base.rng (); d
