module Atlas.KeySchedule.ActiveAppClientTracks

// The native scheduler establishes ClientRegistration.tracks for every live
// client, on every tick, including ticks of other sessions. The tracked stage
// extends past the DH step into key installation (ActiveAppClientKeyed).

module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module D = SSProve.Distribution
module B = TLS13.Bytes
module L = FStar.List.Tot
module SZ = FStar.SizeT
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module Cut = Atlas.KeySchedule.ActiveCut
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Client = Atlas.KeySchedule.ActiveAppClientReplay
module Ledger = Atlas.KeySchedule.ActiveAppStartupLedger
module Reg = Atlas.KeySchedule.ActiveAppClientRegistration
module Turn = Atlas.KeySchedule.ActiveAppClientOfferTurn
module Keyed = Atlas.KeySchedule.ActiveAppClientKeyed
module Cert = Atlas.KeySchedule.ClientCertificate
module Bound = Atlas.KeySchedule.ActiveTranscriptBounds
module Seed = Atlas.KeySchedule.ActiveAppClientOfferSeed
module P = Atlas.KeySchedule.ActivePairOfferCoupling
module Q = Atlas.KeySchedule.ActiveAppQuiet
module Game = Atlas.KeySchedule.ActivePairStartupGame
module Shared = Atlas.KeySchedule.ActiveSharedStartup
module Offer = Atlas.KeySchedule.ActiveSharedOffer
module Start = Atlas.KeySchedule.ActivePairOfferStartup
module Drive = Atlas.KeySchedule.ActiveSharedRefresh
module Samp = Atlas.KeySchedule.ClientStartupSampling
module Init = Atlas.KeySchedule.ActiveClientStart
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module X = Atlas.KeySchedule.X25519
module PC = Atlas.KeySchedule.ClientHelloSampling
module StartCut = Atlas.KeySchedule.ActiveClassicalStartupCut
module Pull = Atlas.KeySchedule.ActivePairStartupResidual
module E = SSProve.Stopped
module CP = Atlas.KeySchedule.ActiveClientOfferProjection
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module DB = TLS.Components

let offers (st:T.state Ep.local) = Ledger.offers_at st.past

// A freshly allocated client has no recorded offer, so its startup offer
// becomes the oldest entry for its id.
let clear (st:T.state Ep.local) : prop =
  forall (id:N.sid). Some? (Client.fresh id st.world.public_log) ==> Reg.offer_at id (offers st) == None

let entry (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0}) (st:T.state Ep.local) (id:N.sid) : prop =
  match Reg.cut_at id st.world.public_log with | None -> True | Some c ->
    (match Reg.offer_at id (offers st) with | None -> False | Some v ->
      Keyed.tracks (profiles c.Reg.name) id c.Reg.start (Some (Keyed.Offering (Reg.image clock c v))) st.world)

let registered (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t) (st:T.state Ep.local) : prop =
  if SZ.v clock > 0 then (forall (id:N.sid). entry profiles clock st id) else True

let ok (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t) (st:T.state Ep.local) : prop =
  clear st /\ registered profiles clock st

let initial (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t) (st:T.state Ep.local) :
  Lemma (requires st.past == [] /\ st.world.public_log == []) (ensures ok profiles clock st) = ()

// The tracked image of every id registered before a tick.
let before (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t) (st:T.state Ep.local) (id:N.sid)
  (w:N.world Ep.local) : prop =
  if SZ.v clock > 0 then (match Reg.cut_at id st.world.public_log,Reg.offer_at id (offers st) with
    | Some c,Some v -> Keyed.tracks (profiles c.Reg.name) id c.Reg.start (Some (Keyed.Offering (Reg.image clock c v))) w
    | _,_ -> True)
  else True

private let rec supported_forall (#t #a:Type0) (d:D.dist a) (p:t -> a -> prop) :
  Lemma (requires forall (j:t). D.supported d (p j)) (ensures D.supported d (fun x -> forall (j:t). p j x)) (decreases d) =
  match d with
  | D.Choice l r | D.Weighted _ l r ->
    let left (j:t) : Lemma (D.supported l (p j)) = assert (D.supported d (p j)) in
    let right (j:t) : Lemma (D.supported r (p j)) = assert (D.supported d (p j)) in
    FStar.Classical.forall_intro left; FStar.Classical.forall_intro right;
    supported_forall l p; supported_forall r p
  | _ -> ()

let persist (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t) (b:N.limits)
  (k:N.kernel Ep.local{(forall name. Keyed.law (profiles name) k) /\ (forall name. Keyed.reads_law (profiles name) k) /\
    Guard.implements CP.domain k Ep.project Check.spec})
  (st:T.state Ep.local{registered profiles clock st}) (a:N.action) :
  Lemma (D.supported (T.step b k st a) (fun x -> forall (id:N.sid). before profiles clock st id x.T.world)) =
  let d = T.step b k st a in
  let one (id:N.sid) : Lemma (D.supported d (fun x -> before profiles clock st id x.T.world)) =
    if SZ.v clock > 0 then (
      match Reg.cut_at id st.world.public_log,Reg.offer_at id (offers st) with
      | Some c,Some v ->
        let ok = Keyed.tracks (profiles c.Reg.name) id c.Reg.start (Some (Keyed.Offering (Reg.image clock c v))) in
        Keyed.round (profiles c.Reg.name) k b id c.Reg.start (Some (Keyed.Offering (Reg.image clock c v))) st.world a;
        Pull.pull d (fun x -> x.T.world) ok;
        D.supported_mono d (fun x -> ok x.T.world) (fun x -> before profiles clock st id x.T.world)
      | _,_ -> D.supported_all d (fun x -> before profiles clock st id x.T.world))
    else D.supported_all d (fun x -> before profiles clock st id x.T.world) in
  FStar.Classical.forall_intro one;
  supported_forall d (fun (id:N.sid) (x:T.state Ep.local) -> before profiles clock st id x.T.world)

private let rec recorded (id:N.sid) (ts:list (Cut.tick Ep.local)) :
  Lemma (ensures Some? (Reg.offer_at id (Ledger.offers_at ts)) ==> Some? (Chain.last id ts)) (decreases ts) =
  match ts with | [] -> () | t::prior -> recorded id prior;
    match t with | Cut.Quiet _ -> () | Cut.Ran _ _ _ _ _ _ -> (match Ledger.offer_at t with | None | Some _ -> ())

let allocated (st:T.state Ep.local) (id:N.sid) :
  Lemma (Some? (Reg.offer_at id (offers st)) ==> id < st.world.next) =
  recorded id st.past; assert (Chain.slot st.world st.past id)

// Quiet ticks.

private let quiet_world (b:N.limits) (k:N.kernel Ep.local) (w:N.world Ep.local) (a:N.action{not (T.enabled b w a)}) :
  Lemma (D.supported (N.step b k w a) (fun u -> u.N.public_log == (a,Q.observed b k w a)::w.public_log)) =
  match a with
  | N.Start r name -> (match r,N.lookup name k.credentials with
    | N.Client,None | N.Client,Some _ | N.Server,None | N.Server,Some _ -> ())
  | N.CorruptSigningKey name -> (match N.lookup name k.credentials with | None | Some _ -> ())
  | N.Disconnect i | N.Feed i _ | N.Drive i _ _ -> (match w.at i with | None | Some _ -> ())

private let quiet_cut (b:N.limits) (k:N.kernel Ep.local) (w:N.world Ep.local) (a:N.action) (id:N.sid) :
  Lemma (let next = Reg.cut_at id ((a,Q.observed b k w a)::w.public_log) in
    Some? next ==> next == Reg.cut_at id w.public_log) =
  match a with | N.Start _ _ | N.Disconnect _ | N.Feed _ _ | N.Drive _ _ _ | N.CorruptSigningKey _ -> ()

private let quiet_fresh (b:N.limits) (k:N.kernel Ep.local) (w:N.world Ep.local) (a:N.action) (id:N.sid) :
  Lemma (Some? (Client.fresh id ((a,Q.observed b k w a)::w.public_log)) ==>
    Some? (Client.fresh id w.public_log) \/ id == w.next) =
  match a with | N.Start _ _ | N.Disconnect _ | N.Feed _ _ | N.Drive _ _ _ | N.CorruptSigningKey _ -> ()

let quiet_close (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t) (b:N.limits) (k:N.kernel Ep.local)
  (st:T.state Ep.local{ok profiles clock st}) (a:N.action) (x:T.state Ep.local) :
  Lemma (requires x.past == Cut.Quiet (T.disclosure k a)::st.past /\
      x.world.public_log == (a,Q.observed b k st.world a)::st.world.public_log /\
      (forall (id:N.sid). before profiles clock st id x.world))
    (ensures ok profiles clock x) =
  assert (offers x == offers st);
  let one (id:N.sid) : Lemma ((Some? (Client.fresh id x.world.public_log) ==> Reg.offer_at id (offers x) == None) /\
      (if SZ.v clock > 0 then entry profiles clock x id else True)) =
    quiet_cut b k st.world a id; quiet_fresh b k st.world a id; allocated st id;
    assert (before profiles clock st id x.world) in
  FStar.Classical.forall_intro one

// Enabled drives.

let driven_log (k:N.kernel Ep.local) (st:T.state Ep.local) (i:N.sid) (c:N.cell Ep.local)
  (n:nat{n <= B.length c.pending /\ st.world.at i == Some c /\ c.live}) (cap:nat{cap <= st.world.output_left})
  (fuel:nat{fuel <= st.world.work_left}) (a:N.action) (q:N.quantum Ep.local c.side n cap) :
  Lemma ((T.driven k st i c n cap fuel a q).world.public_log == (a,N.Output q.emitted q.outcome)::st.world.public_log) =
  let w = st.world in
  let sigs = match c.side,c.intended with
    | N.Server,Some p -> L.append w.signatures (N.tag_attempts i p q.attempts)
    | _ -> w.signatures in
  Q.unchanged {w with output_left=w.output_left-cap;work_left=w.work_left-fuel;signatures=sigs;
    rng=L.append w.rng q.draws} i c.intended q.milestones

private let tick_offers (t:Cut.tick Ep.local) (past:list (Cut.tick Ep.local)) (i id:N.sid) :
  Lemma (requires (match t with | Cut.Ran j _ _ _ _ _ -> j == i | Cut.Quiet _ -> True))
    (ensures (let next = Ledger.offers_at (t::past) in let old = Ledger.offers_at past in
      (id <> i \/ Some? (Reg.offer_at id old)) ==> Reg.offer_at id next == Reg.offer_at id old)) =
  match t with | Cut.Quiet _ -> () | Cut.Ran _ _ _ _ _ _ -> (match Ledger.offer_at t with | None -> () | Some _ -> ())

let drive_close (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t) (k:N.kernel Ep.local)
  (st:T.state Ep.local{ok profiles clock st}) (i:N.sid) (c:N.cell Ep.local)
  (n:nat{n <= B.length c.pending /\ st.world.at i == Some c /\ c.live}) (cap:nat{cap <= st.world.output_left})
  (fuel:nat{fuel <= st.world.work_left}) (offered:nat) (q:N.quantum Ep.local c.side n cap) :
  Lemma (requires (let x = T.driven k st i c n cap fuel (N.Drive i offered cap) q in
      (forall (id:N.sid). before profiles clock st id x.world) /\
      (Some? (Client.fresh i st.world.public_log) ==> (if SZ.v clock > 0 then entry profiles clock x i else True))))
    (ensures ok profiles clock (T.driven k st i c n cap fuel (N.Drive i offered cap) q)) =
  let a = N.Drive i offered cap in
  let x = T.driven k st i c n cap fuel a q in
  driven_log k st i c n cap fuel a q;
  let one (id:N.sid) : Lemma ((Some? (Client.fresh id x.world.public_log) ==> Reg.offer_at id (offers x) == None) /\
      (if SZ.v clock > 0 then entry profiles clock x id else True)) =
    tick_offers (Cut.Ran i c (B.take n c.pending) cap fuel q) st.past i id;
    assert (before profiles clock st id x.world) in
  FStar.Classical.forall_intro one

module Wait = Atlas.KeySchedule.ActiveSharedWait
module CS = TLS13.Spec.StateMachine

private let issued_reply (p:PC.p256_public_function) (cfg:CS.connection_config) (r:Atlas.KeySchedule.ActiveFocusedStartup.draw)
  (pk:option nat) (aux:Atlas.KeySchedule.ActiveFocusedStartup.draw) :
  Lemma (let rc = Game.issued p cfg r pk aux in rc.reply == N.Output B.empty (if Some? rc.offer then N.Running else N.Failure)) =
  match r,pk,aux with | Some _,Some _,Some _ -> () | _,_,_ -> ()

private let fresh_cut (i:N.sid) (h:N.history) (offered cap:nat) (bytes:B.bytes) (status:N.status) :
  Lemma (requires Some? (Client.fresh i h))
    (ensures (let Some name = Client.fresh i h in Reg.cut_at i ((N.Drive i offered cap,N.Output bytes status)::h) ==
      (if status = N.Running then Some ({Reg.name=name;Reg.start=1 + L.length h;Reg.pending=Seed.queued i h}) else None))) = ()

private let fresh_offer (t:Cut.tick Ep.local) (past:list (Cut.tick Ep.local)) (i:N.sid) (v:CS.handshake_start) :
  Lemma (requires Ledger.offer_at t == Some (i,v) /\ Reg.offer_at i (Ledger.offers_at past) == None)
    (ensures Reg.offer_at i (Ledger.offers_at (t::past)) == Some v) = ()

private let client_tick (i:N.sid) (c:N.cell Ep.local{c.side == N.Client /\ None? c.local.conn.cs_model.model_handshake.hs_start})
  (bs:B.bytes) (cap fuel:nat) (q:N.quantum Ep.local c.side (B.length bs) cap) :
  Lemma (match (Game.project #(B.length bs) #cap q).offer with
    | None -> None? (Ledger.offer_at (Cut.Ran i c bs cap fuel q))
    | Some v -> Ledger.offer_at (Cut.Ran i c bs cap fuel q) == Some (i,v)) = ()

// The checked client domain of a slot (ActiveClientOfferProjection).
let cell_dom (i:N.sid) (x:T.state Ep.local) : prop =
  match x.world.at i with | Some c -> CP.domain c.side c.local | None -> True

// A drive from a cell in the domain stays in it (implements).
private let drive_domain (b:N.limits) (k:N.kernel Ep.local{Guard.implements CP.domain k Ep.project Check.spec})
  (st:T.state Ep.local) (i offered cap:nat)
  (c:N.cell Ep.local{st.world.at i == Some c /\ c.live /\ cap <= st.world.output_left /\ st.world.work_left > 0 /\
    CP.domain c.side c.local}) :
  Lemma (D.supported (T.step b k st (N.Drive i offered cap)) (cell_dom i)) =
  let w = st.world in let n = min offered (B.length c.pending) in let fuel = min b.per_drive w.work_left in
  let a = N.Drive i offered cap in let input = B.take n c.pending in
  T.driven_step b k st i offered cap c;
  let d = k.drive c.side c.local w.rng input cap fuel in
  Guard.at CP.domain Ep.project Check.spec k c.side c.local w.rng input cap fuel;
  let one (q:N.quantum Ep.local c.side n cap) :
    Lemma (CP.domain c.side q.local' ==> D.supported (T.drive_result k st i c n cap fuel a q) (cell_dom i)) =
    Chain.drive_table w i c n cap fuel q in
  FStar.Classical.forall_intro one;
  D.supported_mono d (fun q -> CP.domain c.side q.local' /\
    Check.spec c.side (Ep.project c.local) w.rng input cap fuel (Proj.quantum Ep.project q))
    (fun q -> D.supported (T.drive_result k st i c n cap fuel a q) (cell_dom i));
  D.supported_bind d (T.drive_result k st i c n cap fuel a) (cell_dom i)

// The first drive of a fresh client samples its offer: the oldest ledger
// entry is that offer and the tracked image is the startup seed.
let startup_entry (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ X.realizes f.x /\ PC.realizes_p256 f.p256})
  (b:N.limits) (st:T.state Ep.local) (i:N.sid) (name:TLS13.Types.hostname)
  (z:Start.cut i (f.profiles name){z.st == st /\ z.ticks == SZ.v clock /\ z.skip == 0 /\ z.fuel == 0 /\
    st.world.work_left > 0 /\ z.ep == Ep.initial_client (f.profiles name).cfg clock})
  (o:Samp.outcome) :
  Lemma (requires Client.fresh i st.world.public_log == Some name /\
      z.cell.pending == Seed.queued i st.world.public_log /\ Reg.offer_at i (offers st) == None /\
      cell_dom i (Wait.after b (End.kernel keys bs f clock tail ()) z f.x f.p256 o))
    (ensures entry f.profiles clock (Wait.after b (End.kernel keys bs f clock tail ()) z f.x f.p256 o) i) =
  let k = End.kernel keys bs f clock tail () in
  End.dispatch keys bs f clock tail () name;
  let p = f.profiles name in
  let h = st.world.public_log in
  let av = Start.available z in
  let fuel = min b.per_drive st.world.work_left in
  let q = Shared.quantum z.ticks z.ep f.x f.p256 av z.cap o in
  let x = Wait.after b k z f.x f.p256 o in
  let a = N.Drive i z.offered z.cap in
  let input = B.take av z.cell.pending in
  Turn.from_startup b k z f.x f.p256 o (fun _ -> D.Return None) 0;
  assert_norm (N.interact b k (fun _ -> D.Return None) 0 x.world == D.Return x.world);
  assert (Turn.tracks p i (L.length x.world.public_log) (Turn.seed z (Offer.receipt z f.x f.p256 o)) x.world);
  driven_log k st i z.cell av z.cap fuel a q;
  assert (x.past == Cut.Ran i z.cell input z.cap fuel q::st.past);
  Shared.observed z.ticks z.ep f.x f.p256 av z.cap DB.initial o;
  let r,y,aux = Init.unpack o in
  let rc = Offer.receipt z f.x f.p256 o in
  issued_reply f.p256 p.cfg r (Atlas.KeySchedule.ActiveFocusedStartup.pk f.x y) aux;
  assert (z.ep.conn.cs_model.model_config == p.cfg);
  assert (rc == Game.project q);
  fresh_cut i h z.offered z.cap q.emitted q.outcome;
  client_tick i z.cell input z.cap fuel q;
  match Reg.cut_at i x.world.public_log with | None -> () | Some cc ->
    let Some v = rc.offer in
    fresh_offer (Cut.Ran i z.cell input z.cap fuel q) st.past i v;
    assert (Turn.seed z rc == Some (Reg.image clock cc v));
    Keyed.tracks_raise p i cc.Reg.start (Turn.seed z rc) x.world

private let initial_select (cfg:CS.connection_config{cfg.config_role == CS.ClientEndpoint}) (clock:SZ.t{SZ.v clock > 0}) :
  Lemma (Atlas.KeySchedule.ActiveEndpointStartup.select (Ep.initial_client cfg clock)) =
  let x = Ep.initial_client cfg clock in
  assert (x.conn.cs_model.model_config == cfg);
  assert (B.length x.physical == 0 /\ B.length x.ahead == 0)

let startup_post (k:N.kernel Ep.local) (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0})
  (b:N.limits) (st:T.state Ep.local) (i offered cap:nat)
  (c:N.cell Ep.local{st.world.at i == Some c /\ c.live /\ cap <= st.world.output_left}) (x:T.state Ep.local) : prop =
  exists (q:N.quantum Ep.local c.side (min offered (B.length c.pending)) cap).
    x == T.driven k st i c (min offered (B.length c.pending)) cap (min b.per_drive st.world.work_left) (N.Drive i offered cap) q /\
    (cell_dom i x ==> entry profiles clock x i)

let fresh_step (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ X.realizes f.x /\ PC.realizes_p256 f.p256})
  (b:N.limits) (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript)
  (st:T.state Ep.local{clear st /\ Seed.tracks st.world})
  (i offered cap:nat) (c:N.cell Ep.local{st.world.at i == Some c /\ c.live /\ c.side == N.Client /\
    cap <= st.world.output_left /\ st.world.work_left > 0})
  (name:TLS13.Types.hostname{Client.fresh i st.world.public_log == Some name})
  (ep:Game.endpoint (SZ.v clock){ep == c.local /\ Atlas.KeySchedule.ActiveEndpointStartup.select ep /\
    ep == Ep.initial_client (f.profiles name).cfg clock}) :
  Lemma (D.supported (T.step b (End.kernel keys bs f clock tail ()) st (N.Drive i offered cap))
    (startup_post (End.kernel keys bs f clock tail ()) f.profiles clock b st i offered cap c)) =
  let p = f.profiles name in
  assert (c.pending == Seed.queued i st.world.public_log);
  let z:Start.cut i p = {st;ticks=SZ.v clock;ep;cell=c;offered;cap;skip=0;fuel=0} in
  StartCut.cut keys bs f clock tail b i offered cap st c (SZ.v clock) ep pr parse DB.initial;
  let one (o:Samp.outcome) : Lemma (startup_post (End.kernel keys bs f clock tail ()) f.profiles clock b st i offered cap c
      (Drive.advance b (End.kernel keys bs f clock tail ()) i offered cap st c
        (Shared.quantum (SZ.v clock) ep f.x f.p256 (min offered (B.length c.pending)) cap o))) =
    let x = Wait.after b (End.kernel keys bs f clock tail ()) z f.x f.p256 o in
    introduce cell_dom i x ==> entry f.profiles clock x i
    with startup_entry keys bs f clock tail () b st i name z o in
  FStar.Classical.forall_intro one;
  D.supported_all (Init.sample f.policy st.world.rng) (fun o ->
    startup_post (End.kernel keys bs f clock tail ()) f.profiles clock b st i offered cap c
      (Drive.advance b (End.kernel keys bs f clock tail ()) i offered cap st c
        (Shared.quantum (SZ.v clock) ep f.x f.p256 (min offered (B.length c.pending)) cap o)));
  D.supported_map (Init.sample f.policy st.world.rng) (fun o -> Drive.advance b (End.kernel keys bs f clock tail ()) i offered cap st c
      (Shared.quantum (SZ.v clock) ep f.x f.p256 (min offered (B.length c.pending)) cap o))
    (startup_post (End.kernel keys bs f clock tail ()) f.profiles clock b st i offered cap c)

let round (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Ep.local{Guard.implements CP.domain tail Ep.project Check.spec})
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ X.realizes f.x /\ PC.realizes_p256 f.p256 /\ Bound.limit <= n /\
    n == Bound.limit /\ Cert.wire_bound <= f.leaf_bound /\ Atlas.KeySchedule.ActiveAppReadLocal.host_bound <= f.names /\ None? f.read_budget})
  (b:N.limits) (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript)
  (st:T.state Ep.local{ok f.profiles clock st /\ Client.tracks (End.kernel keys bs f clock tail ()) st.world /\
    Seed.tracks st.world}) (a:N.action) :
  Lemma (D.supported (T.step b (End.kernel keys bs f clock tail ()) st a) (ok f.profiles clock)) =
  let k = End.kernel keys bs f clock tail () in
  FStar.Classical.forall_intro (Keyed.kernel #pub #time #n keys bs f clock tail ());
  FStar.Classical.forall_intro (Keyed.reader_kernel #pub #time #count keys bs f clock tail ());
  Atlas.KeySchedule.ActiveClassicalClientProjection.projection keys bs f clock tail ();
  let d = T.step b k st a in
  let goal = ok f.profiles clock in
  let w = st.world in
  persist f.profiles clock b k st a;
  let kept (x:T.state Ep.local) : prop = forall (id:N.sid). before f.profiles clock st id x.T.world in
  if not (T.enabled b w a) then (
    let past (x:T.state Ep.local) : prop = x.past == Cut.Quiet (T.disclosure k a)::st.past in
    let logged (x:T.state Ep.local) : prop = x.world.public_log == (a,Q.observed b k w a)::w.public_log in
    assert (d == T.quiet b k st a);
    assert (D.supported d past);
    quiet_world b k w a;
    Pull.pull d (fun x -> x.T.world) (fun u -> u.N.public_log == (a,Q.observed b k w a)::w.public_log);
    D.supported_conj d past logged;
    D.supported_conj d (fun x -> past x /\ logged x) kept;
    let close (x:T.state Ep.local) : Lemma (requires (past x /\ logged x) /\ kept x) (ensures goal x) =
      quiet_close f.profiles clock b k st a x in
    FStar.Classical.forall_intro (FStar.Classical.move_requires close);
    D.supported_mono d (fun x -> (past x /\ logged x) /\ kept x) goal)
  else (
    let N.Drive i offered cap = a in
    let Some c = w.at i in
    let n = min offered (B.length c.pending) in let fuel = min b.per_drive w.work_left in
    let fresh_ok (x:T.state Ep.local) : prop =
      Some? (Client.fresh i w.public_log) ==> (if SZ.v clock > 0 then entry f.profiles clock x i else True) in
    let shape (x:T.state Ep.local) : prop =
      exists (q:N.quantum Ep.local c.side n cap). x == T.driven k st i c n cap fuel a q /\ fresh_ok x in
    (match Client.fresh i w.public_log with
     | Some name ->
       if SZ.v clock > 0 then (
         let p = f.profiles name in
         assert (Client.agrees k (Some name) (w.at i));
         let ep = Ep.initial_client p.cfg clock in
         initial_select p.cfg clock;
         assert (c.local == ep /\ c.side == N.Client);
         fresh_step keys bs f clock tail () b pr parse st i offered cap c name ep;
         CP.initial p.cfg clock;
         drive_domain b k st i offered cap c;
         D.supported_conj d (startup_post k f.profiles clock b st i offered cap c) (cell_dom i);
         D.supported_mono d (fun x -> startup_post k f.profiles clock b st i offered cap c x /\ cell_dom i x) shape)
       else (
         T.driven_step b k st i offered cap c;
         let law = k.drive c.side c.local w.rng (B.take n c.pending) cap fuel in
         D.supported_all law (fun q -> D.supported (T.drive_result k st i c n cap fuel a q) shape);
         D.supported_bind law (T.drive_result k st i c n cap fuel a) shape)
     | None ->
       T.driven_step b k st i offered cap c;
       let law = k.drive c.side c.local w.rng (B.take n c.pending) cap fuel in
       D.supported_all law (fun q -> D.supported (T.drive_result k st i c n cap fuel a q) shape);
       D.supported_bind law (T.drive_result k st i c n cap fuel a) shape);
    D.supported_conj d shape kept;
    let close (x:T.state Ep.local) : Lemma (requires shape x /\ kept x) (ensures goal x) =
        eliminate exists (q:N.quantum Ep.local c.side n cap). x == T.driven k st i c n cap fuel a q /\ fresh_ok x
        with drive_close f.profiles clock k st i c n cap fuel offered q in
    FStar.Classical.forall_intro (FStar.Classical.move_requires close);
    D.supported_mono d (fun x -> shape x /\ kept x) goal)

// Reachable-cell transfer.

module RD = Atlas.KeySchedule.ActiveAppReplayDomain
module Cells = Atlas.KeySchedule.ActiveAppReachableCells

private let rec cut_bound (pub:N.public_setup) (clock:SZ.t) (rd:Atlas.KeySchedule.ActiveServerHelloIngress.reader)
  (id:N.sid) (h:N.history) : Lemma (ensures Some? (Reg.cut_at id h) ==> id < RD.limit h) (decreases h) =
  match h with | [] -> () | (a,r)::prior -> cut_bound pub clock rd id prior;
    (if id >= RD.limit prior then RD.outside pub clock rd prior id);
    match a,r with | N.Start _ _,N.Started _ | N.Disconnect _,N.Ok | N.Drive _ _ _,N.Output _ _ | _,_ -> ()

let transfer (pub:N.public_setup) (rd:Atlas.KeySchedule.ActiveServerHelloIngress.reader)
  (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t)
  (x:T.state Ep.local{ok profiles clock x}) (y:T.state Ep.local{Cells.matches x y}) :
  Lemma (ok profiles clock y) =
  assert (offers x == offers y);
  if SZ.v clock > 0 then (
    let one (id:N.sid) : Lemma (entry profiles clock y id) =
      cut_bound pub clock rd id x.world.public_log;
      assert (entry profiles clock x id);
      if Some? (Reg.cut_at id x.world.public_log) then Cells.at x y id in
    FStar.Classical.forall_intro one)

// The native invariant is the controller-side registration invariant.

module C = Atlas.KeySchedule.ActiveAppController
module F = Atlas.KeySchedule.ActiveAppFlightCache
module O = Atlas.KeySchedule.ActiveAppOriginWalk

let registration (e:C.setup) (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0})
  (z:O.state e{ok profiles clock (fst (fst z))}) : Lemma (Reg.tracks e profiles clock z) =
  let st = fst (fst z) in
  assert ((F.control e z).base == C.observed e.index st);
  let one (id:N.sid) : Lemma (match Reg.registration clock id (F.control e z).base with
    | None -> True | Some (c,img) -> Turn.tracks (profiles c.Reg.name) id c.Reg.start (Some img) st.world) =
    assert (entry profiles clock st id);
    match Reg.registration clock id (F.control e z).base with | None -> () | Some (c,img) ->
      Keyed.tracks_lower (profiles c.Reg.name) id c.Reg.start (Some img) st.world in
  FStar.Classical.forall_intro one
