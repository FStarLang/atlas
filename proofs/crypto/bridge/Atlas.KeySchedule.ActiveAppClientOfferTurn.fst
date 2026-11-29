module Atlas.KeySchedule.ActiveAppClientOfferTurn

module P = Atlas.KeySchedule.ActivePairOfferSteps
module W = Atlas.KeySchedule.ActivePairOfferWait
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module Cursor = Atlas.KeySchedule.ActivePairOfferCursor
module N = Atlas.KeySchedule.ActiveHandshake
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module OW = Atlas.KeySchedule.ActiveAppOriginWalk
module Ag = Atlas.KeySchedule.ActiveAppWriterAgreement
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module Cut = Atlas.KeySchedule.ActiveCut
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Q = Atlas.KeySchedule.ActiveAppQuiet
module L = Atlas.KeySchedule.ActiveAppStartupLedger
module H = Atlas.KeySchedule.ActiveAppPeerHistory
module Origin = Atlas.KeySchedule.ActiveAppShareOrigin
module FP = Atlas.KeySchedule.ActiveAppFlightPlan
module J = Atlas.KeySchedule.ActiveAppNominationJoint
module B = TLS13.Bytes
module SZ = FStar.SizeT
module D = SSProve.Distribution

let reply (#n:nat) (op:W.operation n) =
  match op with | W.Output r -> r | W.Input _ status -> N.Output B.empty status

let observed_event (j:nat) (s:F.state) (id offered cap:nat) (r:N.reply) (ev:J.event) : F.state =
  let pc = s.base in let act = N.Drive id offered cap in
  {s with base={pc with log=(act,r)::pc.log;monitor=J.advance_ticket j pc.monitor ev;
    arrivals=FP.forget act pc.arrivals}}

let observed (j:nat) (s:F.state) (id offered cap:nat) (r:N.reply) : F.state =
  observed_event j s id offered cap r J.Idle

private let journal (id:N.sid) (c:N.cell Ep.local{c.side == N.Client}) (input:B.bytes) (cap work:nat)
  (q:N.quantum Ep.local c.side (B.length input) cap) (past:list (Cut.tick Ep.local)) :
  Lemma (FP.journal_at (Cut.Ran id c input cap work q::past) == (id,None)::FP.journal_at past) =
  assert (FP.entry (Cut.Ran id c input cap work q) == None)

let framed (e:C.setup) (z:OW.state e) (id offered cap:nat{cap <= (fst (fst z)).world.output_left /\
  (fst (fst z)).world.work_left > 0})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Client /\
    Some? c.local.conn.cs_model.model_handshake.hs_start})
  (q:N.quantum Ep.local c.side (min offered (B.length c.pending)) cap{q.draws == []}) :
  GTot (u:OW.state e{let st,db = fst z in let act = N.Drive id offered cap in
    fst (fst u) == T.driven e.kernel st id c (min offered (B.length c.pending)) cap
      (min e.limits.per_drive st.world.work_left) act q /\
    snd (fst u) == db /\ snd u == snd z /\
    F.control e u == observed_event e.index (F.control e z) id offered cap (N.Output q.emitted q.outcome)
      (J.event_of (Cut.Ran id c (B.take (min offered (B.length c.pending)) c.pending) cap (min e.limits.per_drive (fst (fst z)).world.work_left) q))}) =
  let (st,db),xs = z in let w = st.world in let act = N.Drive id offered cap in
  let av = min offered (B.length c.pending) in let input = B.take av c.pending in let work = min e.limits.per_drive w.work_left in
  let next = T.driven e.kernel st id c av cap work act q in let head = Cut.Ran id c input cap work q in
  let past = Proj.trace Ep.project st.past in let t = Proj.tick Ep.project head in
  Q.drive_counters e.index e.limits e.kernel st (Q.replay e.limits w.public_log) id c offered cap q;
  assert (L.offer_at head == None /\ Origin.issued t == None);
  journal id c input cap work q st.past;
  FStar.List.Tot.Properties.append_l_nil w.rng;
  TLS.StateExtension.reflexive db; L.grow st next head db db; H.offer_step e.dh past t db db;
  assert (C.valid e.limits e.pr e.dh next db /\ Proj.trace Ep.project next.past == t::past);
  Atlas.KeySchedule.ActiveSessionChain.drive_table w id c av cap work q;
  let each (i:N.sid) : Lemma (Ag.origin_at next db xs i) =
    match F.lookup i xs with | None -> () | Some v ->
      assert (Ag.origin_at st db xs i);
      let Some old = w.at i in assert (i <> id /\ next.world.at i == Some old);
      Ag.preserve e.pr past t old.local old.local v v.progress db db in
  FStar.Classical.forall_intro each;
  let sound (i:N.sid) (v:F.entry) : Lemma (F.lookup i xs == Some v ==> exists k bit. F.tracked (t::past) v k bit db) =
    introduce _ ==> _ with (
      eliminate exists k bit. F.tracked past v k bit db with (
        F.advance e.pr past t v k bit db db;
        introduce exists key b. F.tracked (t::past) v key b db with k bit and ())) in
  FStar.Classical.forall_intro_2 sound; (next,db),xs

let frame (e:C.setup) (z:OW.state e) (id offered cap:nat{cap <= (fst (fst z)).world.output_left /\
  (fst (fst z)).world.work_left > 0})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Client /\
    Some? c.local.conn.cs_model.model_handshake.hs_start})
  (q:N.quantum Ep.local c.side (min offered (B.length c.pending)) cap{q.draws == [] /\ q.milestones == []}) :
  GTot (u:OW.state e{let st,db = fst z in let act = N.Drive id offered cap in
    fst (fst u) == T.driven e.kernel st id c (min offered (B.length c.pending)) cap
      (min e.limits.per_drive st.world.work_left) act q /\
    snd (fst u) == db /\ snd u == snd z /\
    F.control e u == observed e.index (F.control e z) id offered cap (N.Output q.emitted q.outcome)}) =
  framed e z id offered cap c q

let turn (e:C.setup) (p:U.profile{U.dispatch p e.kernel}) (z:OW.state e)
  (id offered cap:nat{cap <= (fst (fst z)).world.output_left /\ (fst (fst z)).world.work_left > 0})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.side == N.Client /\ c.live})
  (x:W.local{U.aligned p x c.local /\ (match x.progress with | W.Prefix (Cursor.Live _ _ _) -> True | _ -> False)}) :
  GTot (u:OW.state e{let input = B.take (min offered (B.length c.pending)) c.pending in
    T.step e.limits e.kernel (fst (fst z)) (N.Drive id offered cap) == D.Return (fst (fst u)) /\
    snd (fst u) == snd (fst z) /\ snd u == snd z /\
    (match W.turn p.cfg p.ser (SZ.v p.network) cap p.width p.clear input x with | None -> False | Some (v,op) ->
      F.control e u == observed e.index (F.control e z) id offered cap (reply op) /\
      (match (fst (fst u)).world.at id with | None -> False | Some cell ->
        U.aligned p v cell.local /\ cell.pending == B.drop (match op with | W.Output _ -> 0 | W.Input n _ -> n) c.pending))}) =
  let st = fst (fst z) in let av = min offered (B.length c.pending) in let input = B.take av c.pending in
  let work = min e.limits.per_drive st.world.work_left in let W.Prefix (Cursor.Live phase ticks offer) = x.progress in
  assert (x == P.live phase ticks offer c.local);
  let q = P.native p.cfg p.ser p.network phase ticks offer c.local p.parser p.clear [] input cap p.width p.other p.net p.app in
  assert (e.kernel.drive N.Client c.local st.world.rng input cap work == D.Return q);
  T.driven_step e.limits e.kernel st id offered cap c;
  Atlas.KeySchedule.ActiveSessionChain.drive_table st.world id c av cap work q;
  let Some (_,op) = W.turn p.cfg p.ser (SZ.v p.network) cap p.width p.clear input x in
  (match op with | W.Output _ | W.Input _ _ -> ());
  frame e z id offered cap c q

type image = {cursor:W.local;pending:B.bytes}

let advance (p:U.profile) (v:image) (offered cap:nat) =
  let av = min offered (B.length v.pending) in let input = B.take av v.pending in
  match W.turn p.cfg p.ser (SZ.v p.network) cap p.width p.clear input v.cursor with
  | None -> None
  | Some (cursor,op) ->
    let used = match op with | W.Output _ -> 0 | W.Input n _ -> n in
    Some (reply op,{cursor;pending=B.drop used v.pending})

let update (p:U.profile) (id:N.sid) (old:option image) (a:N.action) (r:N.reply) =
  match old with | None -> None | Some v ->
  match a,r with
  | N.Start _ _,N.Started i | N.Disconnect i,N.Ok -> if id = i then None else old
  | N.Feed i bs,N.Ok -> if id = i then Some {v with pending=B.append v.pending bs} else old
  | N.Drive i offered cap,N.Output _ status -> if i <> id then old else
    (match advance p v offered cap with | Some (expected,next) ->
      if r = expected && status = N.Running then Some next else None | None -> None)
  | _ -> old

let agrees (p:U.profile) (v:option image) (slot:option (N.cell Ep.local)) =
  match v with | None -> True | Some v -> match slot with | None -> False | Some c ->
    c.side == N.Client /\ c.live /\ U.aligned p v.cursor c.local /\ c.pending == v.pending

let rec replay (p:U.profile) (id:N.sid) (start:nat) (seed:option image) (h:N.history) : Tot (option image) (decreases h) =
  if FStar.List.Tot.length h <= start then seed else match h with
  | [] -> None | (a,r)::prior -> update p id (replay p id start seed prior) a r

private let predicted (#cap:nat) (p:U.profile) (v:image) (offered:nat)
  (q:N.quantum Ep.local N.Client (min offered (B.length v.pending)) cap) =
  match advance p v offered cap with | None -> True | Some (r,next) ->
    r == N.Output q.emitted q.outcome /\ U.aligned p next.cursor q.local' /\ next.pending == B.drop q.consumed v.pending

private let checked (p:U.profile) (k:N.kernel Ep.local{U.dispatch p k}) (v:image)
  (ep:Ep.local{U.aligned p v.cursor ep}) (rng:N.rng_history) (offered cap:nat) (work:pos) :
  Lemma (let av = min offered (B.length v.pending) in let input = B.take av v.pending in
    D.supported (k.drive N.Client ep rng input cap work) (predicted p v offered)) =
  [@@FStar.Attributes.inline_let_vc] let input = B.take (min offered (B.length v.pending)) v.pending in
  match v.cursor.progress with
  | W.Prefix (Cursor.Live phase ticks offer) ->
    assert (v.cursor == P.live phase ticks offer ep);
    let q = P.native p.cfg p.ser p.network phase ticks offer ep p.parser p.clear [] input cap p.width p.other p.net p.app in
    assert (k.drive N.Client ep rng input cap work == D.Return q);
    let Some (_,op) = W.turn p.cfg p.ser (SZ.v p.network) cap p.width p.clear input v.cursor in
    (match op with | W.Output _ | W.Input _ _ -> ())
  | W.Prefix Cursor.Closed | W.Received _ _ _ _ ->
    assert (advance p v offered cap == None);
    D.supported_all (k.drive N.Client ep rng input cap work) (predicted p v offered)

let tracks (p:U.profile) (id:N.sid) (start:nat) (seed:option image) (w:N.world Ep.local) =
  start <= FStar.List.Tot.length w.public_log /\ agrees p (replay p id start seed w.public_log) (w.at id)

let round (p:U.profile) (k:N.kernel Ep.local{U.dispatch p k}) (b:N.limits) (id:N.sid) (start:nat) (seed:option image)
  (w:N.world Ep.local{tracks p id start seed w}) (a:N.action) :
  Lemma (D.supported (N.step b k w a) (tracks p id start seed)) =
  let old = replay p id start seed w.public_log in let post = tracks p id start seed in
  let extend (r:N.reply) : Lemma (replay p id start seed ((a,r)::w.public_log) == update p id old a r) = () in
  FStar.Classical.forall_intro extend;
  match a with
  | N.Start role name -> (match role,N.lookup name k.credentials with
    | N.Client,None | N.Client,Some _ | N.Server,None | N.Server,Some _ -> ())
  | N.CorruptSigningKey name -> (match N.lookup name k.credentials with | None | Some _ -> ())
  | N.Feed i _ | N.Disconnect i -> (match w.at i,old with | None,_ | Some _,None | Some _,Some _ -> ())
  | N.Drive i offered cap -> match w.at i with | None -> () | Some c ->
    if c.live && cap <= w.output_left && w.work_left > 0 then (
      let av = min offered (B.length c.pending) in let input = B.take av c.pending in let work = min b.per_drive w.work_left in
      let law = k.drive c.side c.local w.rng input cap work in let answer = N.drive_answer w i c av cap work a in
      let ok (q:N.quantum Ep.local c.side av cap) = match old with | None -> True | Some v ->
        if i <> id then True else match advance p v offered cap with | None -> True | Some (r,next) ->
          r == N.Output q.emitted q.outcome /\ U.aligned p next.cursor q.local' /\ next.pending == B.drop q.consumed v.pending in
      (match old with | None -> D.supported_all law ok | Some v ->
        if i = id then (
          assert (c.side == N.Client /\ c.pending == v.pending);
          checked p k v c.local w.rng offered cap work;
          D.supported_mono law (predicted #cap p v offered) ok)
        else D.supported_all law ok);
      let each (q:N.quantum Ep.local c.side av cap) : Lemma (ok q ==> D.supported (answer q) post) =
        if ok q then (
          Atlas.KeySchedule.ActiveSessionChain.drive_table w i c av cap work q;
          let sigs = match c.side,c.intended with | N.Server,Some point -> FStar.List.Tot.append w.signatures (N.tag_attempts i point q.attempts)
            | _ -> w.signatures in
          Q.unchanged {w with signatures=sigs;work_left=w.work_left-work;output_left=w.output_left-cap;
            rng=FStar.List.Tot.append w.rng q.draws} i c.intended q.milestones;
          assert ((N.finish_drive w i c av cap work q).public_log == w.public_log);
          (match old with | None -> () | Some v -> if i = id then
            match advance p v offered cap with | None | Some _ -> ())) in
      FStar.Classical.forall_intro each;
      D.supported_mono law ok (fun q -> D.supported (answer q) post);
      D.supported_bind law answer post; N.scheduled_drive b k w i c offered cap)

let rec run (p:U.profile) (k:N.kernel Ep.local{U.dispatch p k}) (b:N.limits) (id:N.sid) (start:nat) (seed:option image)
  (a:N.strategy) (fuel:nat) (w:N.world Ep.local{tracks p id start seed w}) :
  Lemma (ensures D.supported (N.interact b k a fuel w) (tracks p id start seed)) (decreases fuel) =
  if fuel > 0 then (
    let ok = tracks p id start seed in let next = N.interact b k a (fuel-1) in let go = N.follow b k w next in
    let choice (ch:option N.action) : Lemma (D.supported (go ch) ok) =
      match ch with | None -> () | Some act ->
      round p k b id start seed w act;
      let step = N.step b k w act in
      let each (u:N.world Ep.local) : Lemma (ok u ==> D.supported (next u) ok) =
        if ok u then run p k b id start seed a (fuel-1) u in
      FStar.Classical.forall_intro each; D.supported_mono step ok (fun u -> D.supported (next u) ok);
      D.supported_bind step next ok in
    FStar.Classical.forall_intro choice;
    D.supported_all (a w.public_log) (fun ch -> D.supported (go ch) ok);
    D.supported_bind (a w.public_log) go ok; N.scheduled_round b k a fuel w)

module Start = Atlas.KeySchedule.ActivePairOfferStartup
module Game = Atlas.KeySchedule.ActivePairStartupGame
module Wait = Atlas.KeySchedule.ActiveSharedWait
module Shared = Atlas.KeySchedule.ActiveSharedStartup
module Offer = Atlas.KeySchedule.ActiveSharedOffer
module X = Atlas.KeySchedule.X25519
module PC = Atlas.KeySchedule.ClientHelloSampling
module Samp = Atlas.KeySchedule.ClientStartupSampling
module Init = Atlas.KeySchedule.ActiveClientStart

let seed (#id:N.sid) (#p:U.profile) (z:Start.cut id p) (receipt:Game.receipt) =
  match receipt.offer with | None -> None | Some _ ->
    Some {cursor=Offer.start z receipt;pending=z.cell.pending}

let from_startup (#id:N.sid) (#p:U.profile) (b:N.limits) (k:N.kernel Ep.local{U.dispatch p k})
  (z:Start.cut id p) (f:X.functions{X.realizes f}) (p256:PC.p256_public_function{PC.realizes_p256 p256})
  (v:Samp.outcome) (a:N.strategy) (fuel:nat) :
  Lemma (let w = (Wait.after b k z f p256 v).world in
    D.supported (N.interact b k a fuel w) (tracks p id (FStar.List.Tot.length w.public_log) (seed z (Offer.receipt z f p256 v)))) =
  let r,x,aux = Init.unpack v in let av = Start.available z in
  let rc = Offer.receipt z f p256 v in let q = Shared.quantum z.ticks z.ep f p256 av z.cap v in
  let w = (Wait.after b k z f p256 v).world in
  P.started p.cfg z.ticks z.ep f p256 r x aux (SZ.v p.network) av z.cap;
  Game.agrees z.ticks z.ep f p256 av z.cap r x aux;
  Atlas.KeySchedule.ActiveSessionChain.drive_table z.st.world id z.cell av z.cap (min b.per_drive z.st.world.work_left) q;
  (match rc.offer with | None -> () | Some _ -> assert (q.outcome == N.Running /\ q.consumed == 0));
  assert (agrees p (seed z rc) (w.at id));
  run p k b id (FStar.List.Tot.length w.public_log) (seed z rc) a fuel w

let command (p:U.profile) (id:N.sid) (start:nat) (origin:option image) (j:nat) (pc:F.state) (offered cap:nat) =
  match replay p id start origin pc.base.log with | None -> None | Some v ->
    match advance p v offered cap with | None -> None | Some (r,_) -> Some (observed j pc id offered cap r)

let reached (e:C.setup) (p:U.profile{U.dispatch p e.kernel}) (id:N.sid) (start:nat) (origin:option image)
  (z:OW.state e{tracks p id start origin (fst (fst z)).world}) (offered cap:nat{cap <= (fst (fst z)).world.output_left /\
    (fst (fst z)).world.work_left > 0})
  (pc:F.state{command p id start origin e.index (F.control e z) offered cap == Some pc}) :
  GTot (u:OW.state e{T.step e.limits e.kernel (fst (fst z)) (N.Drive id offered cap) == D.Return (fst (fst u)) /\
    F.control e u == pc /\ snd (fst u) == snd (fst z) /\ snd u == snd z /\ tracks p id start origin (fst (fst u)).world}) =
  let st = fst (fst z) in let Some v = replay p id start origin st.world.public_log in
  assert (agrees p (Some v) (st.world.at id));
  let Some c = st.world.at id in
  (match v.cursor.progress with | W.Prefix (Cursor.Live _ _ _) -> ()
   | W.Prefix Cursor.Closed | W.Received _ _ _ _ -> assert (advance p v offered cap == None); false_elim ());
  let u = turn e p z id offered cap c v.cursor in
  let a = N.Drive id offered cap in
  round p e.kernel e.limits id start origin st.world a;
  Atlas.KeySchedule.ActivePairStartupResidual.pull (T.step e.limits e.kernel st a)
    (fun s -> s.T.world) (tracks p id start origin);
  u

module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module E = SSProve.Stopped
module DB = TLS.Components

let continuing (#id:N.sid) (#p:U.profile) (z:Start.cut id p) (b:N.limits) (k:N.kernel Ep.local)
  (a:N.strategy) (fuel:nat) (out:L.pair) =
  let st,result = out in match result with | E.Win -> False | E.Normal (receipt,_) ->
    D.supported (N.interact b k a fuel st.world)
      (tracks p id (FStar.List.Tot.length st.world.public_log) (seed z receipt))

let sampled (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ X.realizes f.x /\ PC.realizes_p256 f.p256})
  (b:N.limits) (id:N.sid) (name:TLS13.Types.hostname)
  (z:Start.cut id (f.profiles name){z.st.world.work_left > 0 /\ Atlas.KeySchedule.ActiveEndpointStartup.select z.ep})
  (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (j:nat)
  (db:DB.state{Atlas.KeySchedule.ActiveSharedSchedule.valid pr db /\ L.ledger z.st db}) (a:N.strategy) (fuel:nat) :
  Lemma (let k = End.kernel keys bs f clock tail () in
    D.supported (L.startup_draw keys bs f clock tail b id z.offered z.cap z.st z.cell z.ticks z.ep pr parse j db)
      (continuing z b k a fuel)) =
  [@@FStar.Attributes.inline_let_vc] let k = End.kernel keys bs f clock tail () in
  End.dispatch keys bs f clock tail () name;
  [@@FStar.Attributes.inline_let_vc] let ok = continuing z b k a fuel in
  [@@FStar.Attributes.inline_let_vc] let pair = L.paired
    (fun v -> Atlas.KeySchedule.ActiveSharedRefresh.advance b k id z.offered z.cap z.st z.cell
      (Shared.quantum z.ticks z.ep f.x f.p256 (min z.offered (B.length z.cell.pending)) z.cap v))
    (Shared.endpoint f.x f.p256 z.ep.conn.cs_model.model_config db) in
  [@@FStar.Attributes.inline_let_vc] let draws = Init.sample f.policy z.st.world.rng in
  let one (v:Samp.outcome) : Lemma (ok (pair v)) = from_startup b k z f.x f.p256 v a fuel in
  FStar.Classical.forall_intro one;
  D.supported_all draws (fun v -> ok (pair v)); D.supported_map draws pair ok;
  let raw = L.startup_draw keys bs f clock tail b id z.offered z.cap z.st z.cell z.ticks z.ep pr parse j db in
  assert (raw == D.map pair draws)
