module Atlas.KeySchedule.ActiveAppClientOfferSeed

module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module D = SSProve.Distribution
module B = TLS13.Bytes
module C = Atlas.KeySchedule.ActiveAppController
module F = Atlas.KeySchedule.ActiveAppFlightCache
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module Client = Atlas.KeySchedule.ActiveAppClientReplay
module Seed = Atlas.KeySchedule.ActiveAppClientOfferTurn
module Q = Atlas.KeySchedule.ActiveAppQuiet
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module SZ = FStar.SizeT
module Start = Atlas.KeySchedule.ActivePairOfferStartup
module Game = Atlas.KeySchedule.ActivePairStartupGame
module W = Atlas.KeySchedule.ActivePairOfferWait
module Cursor = Atlas.KeySchedule.ActivePairOfferCursor
module Ledger = Atlas.KeySchedule.ActiveAppStartupLedger
module E = SSProve.Stopped
module Shared = Atlas.KeySchedule.ActiveSharedStartup
module Focus = Atlas.KeySchedule.ActiveFocusedStartup

let projected (raw:D.dist Ledger.pair) = D.map #Ledger.pair #Shared.end_of_turn snd raw

let marginal (e:C.setup) (policy:Atlas.KeySchedule.RandomTrace.failure_policy)
  (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function) (cfg:TLS13.Spec.StateMachine.connection_config)
  (h:N.rng_history) (db:TLS.Components.state) (raw:D.dist Ledger.pair) =
  D.equivalent (projected raw) (E.run (Focus.startup policy h (Game.send p cfg)) (C.step e) db)

// Only consulted while Client.fresh still names this allocation.
let rec queued (id:N.sid) (h:N.history) : Tot B.bytes (decreases h) =
  match h with | [] -> B.empty | (a,r)::prior ->
  match a,r with
  | N.Start _ _,N.Started i -> if i = id then B.empty else queued id prior
  | N.Feed i bs,N.Ok -> if i = id then B.append (queued id prior) bs else queued id prior
  | _ -> queued id prior

let tracks (#s:Type0) (w:N.world s) = forall id. Some? (Client.fresh id w.public_log) ==>
  (match w.at id with | None -> False | Some c -> c.pending == queued id w.public_log)

let round (#s:Type0) (b:N.limits) (k:N.kernel s) (w:N.world s{tracks w}) (a:N.action) :
  Lemma (D.supported (N.step b k w a) tracks) =
  match a with
  | N.Start role name -> (match role,N.lookup name k.credentials with
    | N.Client,None | N.Client,Some _ | N.Server,None | N.Server,Some _ -> ())
  | N.CorruptSigningKey name -> (match N.lookup name k.credentials with | None | Some _ -> ())
  | N.Feed i _ | N.Disconnect i -> (match w.at i with | None | Some _ -> ())
  | N.Drive i offered cap -> match w.at i with | None -> () | Some c ->
    if c.live && cap <= w.output_left && w.work_left > 0 then (
      let av = min offered (B.length c.pending) in let work = min b.per_drive w.work_left in
      let law = k.drive c.side c.local w.rng (B.take av c.pending) cap work in let answer = N.drive_answer w i c av cap work a in
      let each (q:N.quantum s c.side av cap) : Lemma (D.supported (answer q) tracks) =
        Chain.drive_table w i c av cap work q;
        let sigs = match c.side,c.intended with | N.Server,Some point -> FStar.List.Tot.append w.signatures (N.tag_attempts i point q.attempts)
          | _ -> w.signatures in
        Q.unchanged {w with signatures=sigs;work_left=w.work_left-work;output_left=w.output_left-cap;
          rng=FStar.List.Tot.append w.rng q.draws} i c.intended q.milestones;
        assert ((N.finish_drive w i c av cap work q).public_log == w.public_log);
        let one (id:N.sid) : Lemma (Some? (Client.fresh id ((a,N.Output q.emitted q.outcome)::w.public_log)) ==>
          (match (N.finish_drive w i c av cap work q).at id with | None -> False | Some other ->
            other.pending == queued id ((a,N.Output q.emitted q.outcome)::w.public_log))) =
          assert (Some? (Client.fresh id w.public_log) ==>
            (match w.at id with | None -> False | Some other -> other.pending == queued id w.public_log)) in
        FStar.Classical.forall_intro one in
      FStar.Classical.forall_intro each; D.supported_all law (fun q -> D.supported (answer q) tracks);
      D.supported_bind law answer tracks; N.scheduled_drive b k w i c offered cap)

let initial (#s:Type0) (b:N.limits) : Lemma (tracks (N.initial #s b)) = ()

module RD = Atlas.KeySchedule.ActiveAppReplayDomain
module Cells = Atlas.KeySchedule.ActiveAppReachableCells

let transfer (pub:N.public_setup) (clock:SZ.t) (rd:Atlas.KeySchedule.ActiveServerHelloIngress.reader)
  (x:T.state Ep.local{tracks x.world}) (y:T.state Ep.local{Cells.matches x y}) :
  Lemma (tracks y.world) =
  let one id : Lemma (Some? (Client.fresh id y.world.public_log) ==>
    (match y.world.at id with | None -> False | Some c -> c.pending == queued id y.world.public_log)) =
    if id >= RD.limit x.world.public_log then RD.outside pub clock rd x.world.public_log id
    else Cells.at x y id in
  FStar.Classical.forall_intro one

let origin (clock:SZ.t{SZ.v clock > 0}) (id:N.sid) (h:N.history) (receipt:Game.receipt) : option Seed.image =
  match receipt.offer with | None -> None | Some offer ->
    Some {Seed.cursor={W.progress=W.Prefix (Cursor.Live Cursor.StartupDrain (SZ.v clock) offer);
                        physical=B.empty;ahead=B.empty};pending=queued id h}

let replayed (e:C.setup) (p:Atlas.KeySchedule.ActivePairOfferCoupling.profile) (clock:SZ.t{SZ.v clock > 0})
  (id:N.sid) (h:N.history) (a:N.strategy) (fuel:nat) (out:Ledger.pair) =
  let u,result = out in match result with | E.Win -> False | E.Normal (receipt,_) ->
    D.supported (N.interact e.limits e.kernel a fuel u.world)
      (Seed.tracks p id (FStar.List.Tot.length h + 1) (origin clock id h receipt))

let registered (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.dh == f.x})
  (z:F.aligned e{let w = (fst (fst z)).world in Client.tracks e.kernel w /\ tracks w})
  (id offered cap:nat{Atlas.KeySchedule.ActiveAppCachedWalk.enabled e (F.control e z) (N.Drive id offered cap) /\
    Some? (Client.fresh id (F.control e z).base.log)})
  (a:N.strategy) (fuel:nat) :
  Tot (raw:D.dist Ledger.pair{let st,db = fst z in let h = (F.control e z).base.log in let Some name = Client.fresh id h in
    let p = f.profiles name in D.map fst raw == T.step e.limits e.kernel st (N.Drive id offered cap) /\
    marginal e f.policy f.p256 p.cfg st.world.rng db raw /\
    D.supported raw (Ledger.related e.pr f.x e.index st (N.Drive id offered cap) db) /\
    D.supported raw (replayed e p clock id h a fuel)}) =
  let st,db = fst z in let w = st.world in let h = w.public_log in
  let Some name = Client.fresh id h in
  assert (Client.agrees e.kernel (Some name) (w.at id));
  let Some cell = w.at id in let p = f.profiles name in
  let ep = Ep.initial_client p.cfg clock in assert (cell.local == ep);
  Q.decide e.limits e.kernel w (Q.replay e.limits h) (N.Drive id offered cap);
  let cut:Start.cut id p = {st;ticks=SZ.v clock;ep;cell;offered;cap;skip=0;fuel} in
  Seed.sampled keys bs f clock tail () e.limits id name cut e.pr e.parse e.index db a fuel;
  let raw = Ledger.startup_draw keys bs f clock tail e.limits id offered cap st cell (SZ.v clock) ep e.pr e.parse e.index db in
  let rel = Ledger.related e.pr f.x e.index st (N.Drive id offered cap) db in
  let ok = Seed.continuing cut e.limits e.kernel a fuel in
  let post = replayed e p clock id h a fuel in
  let one (out:Ledger.pair) : Lemma (rel out /\ ok out ==> post out) =
    if rel out /\ ok out then (let _,E.Normal (receipt,_) = out in
      assert (cell.pending == queued id h);
      match receipt.offer with | None | Some _ -> assert (origin clock id h receipt == Seed.seed cut receipt)) in
  FStar.Classical.forall_intro one; D.supported_conj raw rel ok;
  D.supported_mono raw (fun out -> rel out /\ ok out) post;
  let cmd = Atlas.KeySchedule.ActiveFocusedStartup.startup f.policy w.rng (Game.send f.p256 ep.conn.cs_model.model_config) in
  let rhs = E.run cmd (Atlas.KeySchedule.ActiveFocusedDH.step e.pr f.x e.parse) db in
  assert (D.equivalent (projected raw) rhs);
  assert (rhs == E.run (Atlas.KeySchedule.ActiveFocusedStartup.startup f.policy w.rng (Game.send f.p256 p.cfg)) (C.step e) db);
  assert (marginal e f.policy f.p256 p.cfg w.rng db raw);
  raw
