module Atlas.KeySchedule.ActiveAppStartupLedger

module J = Atlas.KeySchedule.ActiveAppNominationJoint
module Origin = Atlas.KeySchedule.ActiveAppShareOrigin
module S = Atlas.KeySchedule.ActiveSharedStartup
module F = Atlas.KeySchedule.ActiveFocusedStartup
module Game = Atlas.KeySchedule.ActivePairStartupGame
module Seeds = Atlas.KeySchedule.ActiveSeedTable
module St = Atlas.KeySchedule.ActiveClientStart
module Samp = Atlas.KeySchedule.ClientStartupSampling
module EP = Atlas.KeySchedule.ActiveBufferedEndpoint
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Cut = Atlas.KeySchedule.ActiveCut
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Drive = Atlas.KeySchedule.ActiveSharedRefresh
module DH = Atlas.KeySchedule.DH
module Slot = Atlas.KeySchedule.ActiveExponentPrefix
module Valid = Atlas.KeySchedule.ActiveSharedSchedule
module DB = TLS.Components
module Ext = TLS.StateExtension
module X = Atlas.KeySchedule.X25519
module H = Atlas.KeySchedule.ClientHelloSampling
module E = SSProve.Stopped
module D = SSProve.Distribution
module B = TLS13.Bytes
module U = Atlas.KeySchedule.ActiveCredentialUnion
module A = Atlas.KeySchedule.ActiveAliases
module L = FStar.List.Tot
module Arrival = Atlas.KeySchedule.ActiveAppFlightPlan

let ledger (s:T.state EP.local) db = J.ledger_for (Origin.policy EP.project s) s.past db

let preserves_slots (f:X.functions) (before after:DB.state) =
  forall a. Slot.slot f before a ==> Slot.slot f after a

let write_slots (f:X.functions) (before:DB.state) (x:St.draw) :
  Lemma (preserves_slots f before (F.state f before x)) =
  match x with | None -> () | Some sk ->
    assert (F.state f before (Some sk) == Slot.advance f before (Some sk)) by (FStar.Tactics.trefl ());
    introduce forall a. Slot.slot f before a ==> Slot.slot f (F.state f before x) a
      with (if Slot.slot f before a then Slot.frame f before a x)

let grow (s u:T.state EP.local) (tick:Cut.tick EP.local{u.past == tick::s.past})
  (before after:DB.state{ledger s before /\ Ext.extends before after})
  : Lemma (requires forall w. not (J.emitted w tick)) (ensures ledger u after) =
  let past = Proj.trace EP.project s.past in let t = Proj.tick EP.project tick in
  assert (Proj.trace EP.project u.past == t::past);
  if not (Origin.preplayed (t::past)) then (
    assert (not (Origin.preplayed past) /\ not (Origin.retroactive t past));
    assert (J.ledger_for (Origin.tracked past) s.past before);
    Origin.advance EP.project s.past tick before after)

unfold type pair = T.state EP.local & S.end_of_turn

type offers = list (N.sid & TLS13.Spec.StateMachine.handshake_start)
let remember (act:N.action) (v:option TLS13.Spec.StateMachine.handshake_start) (old:offers) : offers =
  match act,v with | N.Drive id _ _,Some value -> (id,value)::old | _ -> old

let offer_at (t:Cut.tick EP.local) : option (N.sid & TLS13.Spec.StateMachine.handshake_start) =
  match t with | Cut.Quiet _ -> None | Cut.Ran id c _ _ _ q ->
    match c.side with | N.Server -> None | N.Client ->
    if Some? c.local.conn.cs_model.model_handshake.hs_start then None else
    match (Game.project q).offer with | None -> None | Some v -> Some (id,v)

let rec offers_at (ts:list (Cut.tick EP.local)) : Tot offers (decreases ts) =
  match ts with | [] -> [] | t::prior ->
    match offer_at t with | Some pair -> pair::offers_at prior | None -> offers_at prior

let related (pr:TLS.Crypto.primitives) (f:X.functions) (j:nat) (st:T.state EP.local) (act:N.action) (before:DB.state) (z:pair) =
  let u,out = z in match out with | E.Win -> False | E.Normal (receipt,after) ->
    receipt.reply == N.Output B.empty (if Some? receipt.offer then N.Running else N.Failure) /\
    u.world.public_log == (act,receipt.reply)::st.world.public_log /\
    u.world.rng == L.append st.world.rng receipt.draws /\
    offers_at u.past == remember act receipt.offer (offers_at st.past) /\
    Arrival.journal_at u.past == Arrival.forget act (Arrival.journal_at st.past) /\
    J.monitor_at j u.past == J.advance_ticket j (J.monitor_at j st.past) J.Idle /\
    (match u.past with | [] -> False | t::prior -> prior == st.past /\
      Origin.issued (Proj.tick EP.project t) == (match receipt.offer with | None -> None | Some v -> Some v.start_client_key_share_public) /\
      (exists (x:St.draw). after == F.state f before x /\
        (match Seeds.cseed (Proj.tick EP.project t) with | Some sk -> x == Some sk /\ Origin.issued (Proj.tick EP.project t) == Some (f.public sk) | None -> True))) /\
    ledger u after /\ Valid.valid pr after /\ Ext.extends before after /\ preserves_slots f before after /\
    (match receipt.offer with | None -> True | Some v -> Slot.slot f after (DH.encode v.start_client_key_share_public))

private let tables (pr:TLS.Crypto.primitives) (f:X.functions) (db:DB.state{Valid.valid pr db}) (x:St.draw) :
  Lemma (let after = F.state f db x in Ext.extends db after /\ Valid.valid pr after) =
  let after = F.state f db x in
  (match x with | None | Some _ -> ());
  assert (db.stores == after.stores);
  Ext.same_stores db after; TLS.CoreProvenance.same_stores pr 0 db after

private let share (v:option TLS13.Spec.StateMachine.handshake_start) = match v with | None -> None | Some s -> Some s.start_client_key_share_public

private let tick_share (id:N.sid) (c:N.cell EP.local{c.side == N.Client /\ c.local.conn.cs_model.model_handshake.hs_start == None})
  (bs:B.bytes) (cap work:nat) (q:N.quantum EP.local c.side (B.length bs) cap) :
  Lemma (Origin.issued (Proj.tick EP.project (Cut.Ran id c bs cap work q)) == share q.local'.conn.cs_model.model_handshake.hs_start) =
  match c.side with | N.Server -> false_elim () | N.Client ->
    match q.local'.conn.cs_model.model_handshake.hs_start with | None | Some _ -> ()

private let leaf (pr:TLS.Crypto.primitives) (f:X.functions) (p:H.p256_public_function) (j:nat)
  (b:N.limits) (k:N.kernel EP.local) (id offered cap:nat) (st:T.state EP.local{cap <= st.world.output_left})
  (c:N.cell EP.local{c.live /\ c.side == N.Client /\ st.world.at id == Some c}) (ticks:pos)
  (ep:Game.endpoint ticks{ep == c.local}) (db:DB.state{Valid.valid pr db /\ ledger st db}) (o:Samp.outcome) :
  Lemma (let av = min offered (B.length c.pending) in let act = N.Drive id offered cap in
    let q = S.quantum ticks ep f p av cap o in let u = Drive.advance b k id offered cap st c q in
    related pr f j st act db (u,S.endpoint f p ep.conn.cs_model.model_config db o)) =
  let av = min offered (B.length c.pending) in let input:B.bytes_of_len av = B.take av c.pending in
  let act = N.Drive id offered cap in let work = min b.per_drive st.world.work_left in
  let q = S.quantum ticks ep f p av cap o in let u = Drive.advance b k id offered cap st c q in
  let tick:Cut.tick EP.local = Cut.Ran id c input cap work q in
  let r,x,aux = St.unpack o in let after = F.state f db x in
  S.observed ticks ep f p av cap db o;
  tables pr f db x; write_slots f db x; grow st u tick db after;
  match c.side with | N.Server -> false_elim () | N.Client ->
  assert (q.milestones == []);
  assert (u.past == tick::st.past);
  assert (ep.conn.cs_model.model_handshake.hs_start == None);
  assert (Arrival.entry tick == None);
  assert (Arrival.journal_at (tick::st.past) == Arrival.forget act (Arrival.journal_at st.past));
  assert (offers_at (tick::st.past) == remember act (Game.project q).offer (offers_at st.past))
    by (FStar.Tactics.norm [delta_only [`%offers_at;`%offer_at;`%remember];iota;zeta]; FStar.Tactics.smt ());
  tick_share id c input cap work q;
  (match r,x,aux with | Some _,Some sk,Some _ -> DH.roundtrip (f.public sk) | _,_,_ -> ());
  assert (match Seeds.cseed (Proj.tick EP.project tick) with | Some sk -> x == Some sk /\ Origin.issued (Proj.tick EP.project tick) == Some (f.public sk) | None -> True);
  assert (share (Game.project q).offer == share q.local'.conn.cs_model.model_handshake.hs_start);
  assert (J.event_of tick == J.Idle);
  assert (u.world.public_log == (act,N.Output q.emitted q.outcome)::st.world.public_log);
  assert (u.world.rng == L.append st.world.rng q.draws)

let paired (#a #x #y:Type0) (left:a -> x) (right:a -> y) (t:a) : x & y = left t,right t
private let rec projections (#a #x #y:Type0) (d:D.dist a) (left:a -> x) (right:a -> y) :
  Lemma (let z = D.map (paired left right) d in
    D.map fst z == D.map left d /\ D.map snd z == D.map right d) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> projections l left right; projections r left right | _ -> ()

let coupling (#x #y:Type0) (native:D.dist x) (core:D.dist y) (ok:(x & y) -> prop) =
  exists (law:D.dist (x & y)). D.map fst law == native /\ D.equivalent (D.map snd law) core /\ D.supported law ok

private let witness (#x #y:Type0) (l:D.dist x) (r:D.dist y) (ok:(x & y) -> prop)
  (d:D.dist (x & y){D.map fst d == l /\ D.equivalent (D.map snd d) r /\ D.supported d ok}) :
  Lemma (coupling l r ok) =
  introduce exists (law:D.dist (x & y)). D.map fst law == l /\ D.equivalent (D.map snd law) r /\ D.supported law ok with d and ()

private let join (#a #x #y:Type0) (d:D.dist a) (left:a -> x) (right:a -> y)
  (native:D.dist x) (core:D.dist y) (ok:(x & y) -> prop) :
  Pure (D.dist (x & y)) (requires D.map left d == native /\ D.equivalent (D.map right d) core /\
    (forall t. ok (left t,right t)))
    (ensures fun law -> D.map fst law == native /\ D.equivalent (D.map snd law) core /\ D.supported law ok /\
      law == D.map (paired left right) d) =
  D.supported_all d (fun t -> ok (paired left right t)); D.supported_map d (paired left right) ok; projections d left right;
  D.map (paired left right) d

let startup_draw (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat) (#count:pos) (keys:U.provisioning count)
  (bs:list (A.binding keys)) (f:End.parameters pub time n) (clock:FStar.SizeT.t) (tail:N.kernel EP.local)
  (b:N.limits) (id offered cap:nat) (st:T.state EP.local{cap <= st.world.output_left /\ st.world.work_left > 0})
  (c:N.cell EP.local{st.world.at id == Some c /\ c.live /\ c.side == N.Client}) (ticks:pos)
  (ep:Game.endpoint ticks{ep == c.local /\ Atlas.KeySchedule.ActiveEndpointStartup.select ep})
  (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (j:nat) (db:DB.state{Valid.valid pr db /\ ledger st db}) :
  Tot (law:D.dist pair{let k = End.kernel keys bs f clock tail () in let act = N.Drive id offered cap in
    let cfg = ep.conn.cs_model.model_config in let h = st.world.rng in
    let cmd = F.startup f.policy h (Game.send f.p256 cfg) in
    D.map fst law == T.step b k st act /\
    D.equivalent #S.end_of_turn (D.map snd law) (E.run cmd (Atlas.KeySchedule.ActiveFocusedDH.step pr f.x parse) db) /\
    D.supported law (related pr f.x j st act db) /\
    law == D.map (paired (fun o -> Drive.advance b k id offered cap st c
      (S.quantum ticks ep f.x f.p256 (min offered (B.length c.pending)) cap o))
      (S.endpoint f.x f.p256 cfg db)) (St.sample f.policy h)}) =
  [@@FStar.Attributes.inline_let_vc] let k = End.kernel keys bs f clock tail () in
  [@@FStar.Attributes.inline_let_vc] let act = N.Drive id offered cap in
  [@@FStar.Attributes.inline_let_vc] let cfg = ep.conn.cs_model.model_config in
  [@@FStar.Attributes.inline_let_vc] let h = st.world.rng in
  [@@FStar.Attributes.inline_let_vc] let av = min offered (B.length c.pending) in
  [@@FStar.Attributes.inline_let_vc] let left o = Drive.advance b k id offered cap st c (S.quantum ticks ep f.x f.p256 av cap o) in
  [@@FStar.Attributes.inline_let_vc] let right = S.endpoint f.x f.p256 cfg db in
  [@@FStar.Attributes.inline_let_vc] let both (o:Samp.outcome) : pair = left o,right o in
  [@@FStar.Attributes.inline_let_vc] let d = St.sample f.policy h in
  [@@FStar.Attributes.inline_let_vc] let ok = related pr f.x j st act db in
  let each (o:Samp.outcome) : Lemma (ok (both o)) = leaf pr f.x f.p256 j b k id offered cap st c ticks ep db o in
  FStar.Classical.forall_intro each;
  Atlas.KeySchedule.ActiveClassicalStartupCut.cut keys bs f clock tail b id offered cap st c ticks ep pr parse db;
  join #Samp.outcome #(T.state EP.local) #S.end_of_turn d left right (T.step b k st act)
    (E.run (F.startup f.policy h (Game.send f.p256 cfg)) (Atlas.KeySchedule.ActiveFocusedDH.step pr f.x parse) db) ok

let startup (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat) (#count:pos) (keys:U.provisioning count)
  (bs:list (A.binding keys)) (f:End.parameters pub time n) (clock:FStar.SizeT.t) (tail:N.kernel EP.local)
  (b:N.limits) (id offered cap:nat) (st:T.state EP.local{cap <= st.world.output_left /\ st.world.work_left > 0})
  (c:N.cell EP.local{st.world.at id == Some c /\ c.live /\ c.side == N.Client}) (ticks:pos)
  (ep:Game.endpoint ticks{ep == c.local /\ Atlas.KeySchedule.ActiveEndpointStartup.select ep})
  (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (j:nat) (db:DB.state{Valid.valid pr db /\ ledger st db}) :
  Lemma (let k = End.kernel keys bs f clock tail () in let act = N.Drive id offered cap in
    let cfg = ep.conn.cs_model.model_config in let h = st.world.rng in
    let cmd = F.startup f.policy h (Game.send f.p256 cfg) in
    coupling #(T.state EP.local) #S.end_of_turn (T.step b k st act) (E.run cmd (Atlas.KeySchedule.ActiveFocusedDH.step pr f.x parse) db)
      (related pr f.x j st act db)) =
  let d = startup_draw keys bs f clock tail b id offered cap st c ticks ep pr parse j db in
  [@@FStar.Attributes.inline_let_vc] let act = N.Drive id offered cap in
  [@@FStar.Attributes.inline_let_vc] let cfg = ep.conn.cs_model.model_config in
  [@@FStar.Attributes.inline_let_vc] let l = T.step b (End.kernel keys bs f clock tail ()) st act in
  [@@FStar.Attributes.inline_let_vc] let r = E.run (F.startup f.policy st.world.rng (Game.send f.p256 cfg)) (Atlas.KeySchedule.ActiveFocusedDH.step pr f.x parse) db in
  witness #(T.state EP.local) #S.end_of_turn l r (related pr f.x j st act db) d
