module Atlas.KeySchedule.ActiveAppClientLive

// Every live registered client has a tracked stage (ActiveAppClientKeyed)
// whose next drive the replay predicts. The native kernel answers every
// Running drive of a tracked offer, DH or key-installation stage with exactly
// the predicted reply, for every attacker input, so the replay never loses a
// live client: a mismatching reply would have to be a non-Running one, which
// kills the cell. This is a support fact about the native kernel; it assumes
// no cache hit and does not condition on success.

module Turn = Atlas.KeySchedule.ActiveAppClientOfferTurn
module Keyed = Atlas.KeySchedule.ActiveAppClientKeyed
module Tracks = Atlas.KeySchedule.ActiveAppClientTracks
module Reg = Atlas.KeySchedule.ActiveAppClientRegistration
module Client = Atlas.KeySchedule.ActiveAppClientReplay
module Ledger = Atlas.KeySchedule.ActiveAppStartupLedger
module ODH = Atlas.KeySchedule.ActiveAppClientOfferDH
module P = Atlas.KeySchedule.ActivePairOfferSteps
module W = Atlas.KeySchedule.ActivePairOfferWait
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module Cursor = Atlas.KeySchedule.ActivePairOfferCursor
module OWr = Atlas.KeySchedule.ActivePairOfferWrite
module Ph = Atlas.KeySchedule.ActivePairClientSetup
module Derive = Atlas.KeySchedule.ActiveClientDerivationLaw
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Bound = Atlas.KeySchedule.ActiveTranscriptBounds
module X = Atlas.KeySchedule.X25519
module PC = Atlas.KeySchedule.ClientHelloSampling
module CP = Atlas.KeySchedule.ActiveClientOfferProjection
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module Cells = Atlas.KeySchedule.ActiveAppReachableCells
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Pull = Atlas.KeySchedule.ActivePairStartupResidual
module Q = Atlas.KeySchedule.ActiveAppQuiet
module Cut = Atlas.KeySchedule.ActiveCut
module K = Atlas.KeySchedule.ActiveClientClock
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module B = TLS13.Bytes
module L = FStar.List.Tot
module SZ = FStar.SizeT
module D = SSProve.Distribution

// Stages whose next drive the replay predicts (or a protected read).
let shaped (s:Keyed.stage) : bool = match s with
  | Keyed.Offering v -> (match v.Turn.cursor.W.progress with | W.Prefix Cursor.Closed -> false | _ -> true)
  | Keyed.Keyed _ _ pc _ -> Ph.Keys? pc
  | Keyed.Reading _ _ _ _ _ -> true

let running (r:N.reply) : bool = match r with | N.Output _ N.Running -> true | _ -> false

// A Running prediction never leads to a closed cursor.

private let send_closed (cfg:TLS13.Spec.StateMachine.connection_config) (ser:Atlas.KeySchedule.HelloSerializer.client_serializer)
  (offer:TLS13.Spec.StateMachine.handshake_start) (ticks:pos) (network cap:nat) :
  Lemma (let v = OWr.send cfg ser offer ticks network cap in
    (match v.OWr.pc,v.OWr.transcript with | K.Drain _,Some _ -> True | _ -> not (running v.OWr.reply))) = ()

private let drive_closed (cfg:TLS13.Spec.StateMachine.connection_config) (ser:Atlas.KeySchedule.HelloSerializer.client_serializer)
  (network cap:nat) (s:Cursor.state) :
  Lemma (match Cursor.drive cfg ser network cap s with | None -> True | Some v ->
    running v.Cursor.reply ==> Cursor.Live? v.Cursor.post) =
  match s with
  | Cursor.Live Cursor.OfferWrite ticks offer -> if network < 1766 then () else send_closed cfg ser offer ticks network cap
  | _ -> ()

private let turn_shaped (p:U.profile) (v:Turn.image) (offered cap:nat) :
  Lemma (match Turn.advance p v offered cap with | None -> True | Some (r,next) ->
    running r ==> shaped (Keyed.Offering next)) =
  let av = min offered (B.length v.Turn.pending) in let input = B.take av v.Turn.pending in
  match v.Turn.cursor.W.progress with
  | W.Received _ _ _ _ -> ()
  | W.Prefix pc ->
    drive_closed p.U.cfg p.U.ser (SZ.v p.U.network) cap pc;
    match Cursor.drive p.U.cfg p.U.ser (SZ.v p.U.network) cap pc with
    | Some _ -> ()
    | None -> ()

let advance_shaped (p:U.profile) (s:Keyed.stage) (offered cap:nat) :
  Lemma (match Keyed.advance p s offered cap with | None -> True | Some (r,next) -> running r ==> shaped next) =
  match s with
  | Keyed.Offering v -> if ODH.deriving v.Turn.cursor then () else turn_shaped p v offered cap
  | Keyed.Keyed x raw (Ph.Keys phase ticks physical ahead) q -> ()
  | _ -> ()

let shaped_feed (s:Keyed.stage) (bs:B.bytes) : Lemma (shaped (Keyed.feed s bs) == shaped s) = ()

// Exactness: a Running drive of a tracked stage has the predicted reply.

let exact (#side:N.role) (#av #cap:nat) (p:U.profile) (s:Keyed.stage) (offered:nat) (q:N.quantum Ep.local side av cap) : prop =
  Keyed.Reading? s \/
  (q.outcome == N.Running ==> (match Keyed.advance p s offered cap with | None -> False | Some (r,_) ->
    r == N.Output q.emitted q.outcome))

private let take_length (bs:B.bytes) (n:nat{n <= B.length bs}) : Lemma (B.length (B.take n bs) == n) = ()

private let live_case (p:U.profile) (k:N.kernel Ep.local{U.dispatch p k}) (v:Turn.image{not (ODH.deriving v.Turn.cursor) /\ not (ODH.refusing v.Turn.cursor)})
  (ep:Ep.local{U.aligned p v.Turn.cursor ep}) (h:N.rng_history) (offered cap:nat) (work:pos) :
  Lemma (requires shaped (Keyed.Offering v))
    (ensures D.supported (k.drive N.Client ep h (Keyed.input (Keyed.Offering v) offered) cap work)
      (exact #N.Client #_ #cap p (Keyed.Offering v) offered)) =
  [@@FStar.Attributes.inline_let_vc] let bs = Keyed.input (Keyed.Offering v) offered in
  take_length v.Turn.pending (min offered (B.length v.Turn.pending));
  match v.Turn.cursor.W.progress with
  | W.Prefix (Cursor.Live phase ticks offer) ->
    assert (v.Turn.cursor == P.live phase ticks offer ep);
    let q = P.native p.cfg p.ser p.network phase ticks offer ep p.parser p.clear [] bs cap p.width p.other p.net p.app in
    assert (k.drive N.Client ep h bs cap work == D.Return q);
    let Some (_,op) = W.turn p.cfg p.ser (SZ.v p.network) cap p.width p.clear bs v.Turn.cursor in
    (match op with | W.Output _ | W.Input _ _ -> ())
  | W.Received _ _ _ _ -> ()

private let issue_empty (f:Atlas.KeySchedule.ActiveClassicalFlight.functions) (x:X.functions) (ep:Ep.local{Derive.ready ep})
  (av cap:nat) : Lemma ((Derive.issue f x ep av cap).emitted == B.empty) = ()

let exact_law (#pub:N.public_setup) (#time:SZ.t) (#n:nat{Bound.limit <= n}) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ X.realizes f.x})
  (name:TLS13.Types.hostname) (s:Keyed.stage) (ep:Ep.local) (h:N.rng_history) (offered cap:nat) (work:pos) :
  Lemma (requires shaped s /\ Keyed.local_agrees (f.profiles name) s ep)
    (ensures D.supported ((End.kernel keys bs f clock tail ()).drive N.Client ep h (Keyed.input s offered) cap work)
      (exact #N.Client #_ #cap (f.profiles name) s offered)) =
  let p = f.profiles name in let k = End.kernel keys bs f clock tail () in
  let bs' = Keyed.input s offered in
  take_length (Keyed.pending_of s) (min offered (B.length (Keyed.pending_of s)));
  match s with
  | Keyed.Reading _ _ _ _ _ -> D.supported_all (k.drive N.Client ep h bs' cap work) (exact #N.Client #_ #cap p s offered)
  | Keyed.Offering v ->
    if ODH.deriving v.Turn.cursor then (
      let x = v.Turn.cursor in
      ODH.selected p x ep;
      ODH.native keys bs f clock tail () name x ep h bs' cap work;
      issue_empty f.hello f.x ep (B.length bs') cap)
    else if ODH.refusing v.Turn.cursor then
      ODH.refusal keys bs f clock tail () name v.Turn.cursor ep h bs' cap work
    else (End.dispatch keys bs f clock tail () name; live_case p k v ep h offered cap work)
  | Keyed.Keyed x raw (Ph.Keys phase ticks physical ahead) pnd ->
    Keyed.key_drive keys bs f clock tail () p raw phase ticks physical ahead ep h bs' cap work

// The invariant: every live client is fresh or registered with a tracked,
// shaped stage.

let seed (clock:SZ.t{SZ.v clock > 0}) (c:Reg.cut) (v:TLS13.Spec.StateMachine.handshake_start) =
  Some (Keyed.Offering (Reg.image clock c v))

let live_w (profiles:TLS13.Types.hostname -> U.profile) (clock:SZ.t{SZ.v clock > 0}) (os:Ledger.offers)
  (w:N.world Ep.local) (id:N.sid) : prop =
  match w.at id with | None -> True | Some c ->
    (c.live /\ c.side == N.Client) ==>
      (Some? (Client.fresh id w.public_log) \/
       (match Reg.cut_at id w.public_log with | None -> False | Some cut ->
         match Reg.offer_at id os with | None -> True | Some v ->
           match Keyed.replay (profiles cut.Reg.name) id cut.Reg.start (seed clock cut v) w.public_log with
           | None -> False | Some s -> shaped s))

let live (profiles:TLS13.Types.hostname -> U.profile) (clock:SZ.t) (st:T.state Ep.local) : prop =
  if SZ.v clock > 0 then (forall (id:N.sid). live_w profiles clock (Tracks.offers st) st.world id) else True

let initial (profiles:TLS13.Types.hostname -> U.profile) (clock:SZ.t) (b:N.limits) (st:T.state Ep.local) :
  Lemma (requires st.world == N.initial b) (ensures live profiles clock st) =
  if SZ.v clock > 0 then (
    let one (id:N.sid) : Lemma (live_w profiles clock (Tracks.offers st) st.world id) =
      assert (st.world.at id == None) in
    FStar.Classical.forall_intro one)

private let rec cut_start (id:N.sid) (h:N.history) :
  Lemma (ensures (match Reg.cut_at id h with | None -> True | Some c -> c.Reg.start <= L.length h)) (decreases h) =
  match h with | [] -> () | (a,r)::prior -> cut_start id prior

private let replay_step (p:U.profile) (id:N.sid) (start:nat) (sd:option Keyed.stage) (h:N.history) (a:N.action) (r:N.reply) :
  Lemma (requires start <= L.length h)
    (ensures Keyed.replay p id start sd ((a,r)::h) == Keyed.update p id (Keyed.replay p id start sd h) a r) = ()

// Quiet ticks: a refused action, an allocation, a feed, a disconnect or a
// corruption.

private let quiet_one (profiles:TLS13.Types.hostname -> U.profile) (clock:SZ.t{SZ.v clock > 0}) (os:Ledger.offers)
  (w:N.world Ep.local) (a:N.action) (r:N.reply) (u:N.world Ep.local) (id:N.sid) :
  Lemma (requires live_w profiles clock os w id /\ u.public_log == (a,r)::w.public_log /\
      (match a,r with
       | N.Start role _,N.Started i -> i == w.next /\ (i <> id ==> u.at id == w.at id) /\
         (i == id ==> (match u.at id with | None -> False | Some c -> c.side == role))
       | N.Feed i bs,N.Ok -> (i <> id ==> u.at id == w.at id) /\
         (i == id ==> (match w.at id,u.at id with | Some c,Some c' -> c' == {c with N.pending=B.append c.N.pending bs} | _,_ -> False))
       | N.Disconnect i,N.Ok -> (i <> id ==> u.at id == w.at id) /\
         (i == id ==> (match u.at id with | None -> True | Some c -> not c.live))
       | N.Drive _ _ _,N.Output _ _ -> False
       | _,_ -> u.at id == w.at id))
    (ensures live_w profiles clock os u id) =
  let h = w.public_log in
  match u.at id with | None -> () | Some c ->
  if c.live && c.side = N.Client then (
    match a,r with
    | N.Start _ _,N.Started i -> if i = id then () else (
      match Reg.cut_at id h with | None -> () | Some cut -> cut_start id h;
        match Reg.offer_at id os with | None -> () | Some v ->
          replay_step (profiles cut.Reg.name) id cut.Reg.start (seed clock cut v) h a r)
    | _,_ ->
      match Client.fresh id h with | Some _ -> () | None ->
      match Reg.cut_at id h with | None -> () | Some cut -> cut_start id h;
        match Reg.offer_at id os with | None -> () | Some v ->
          let p = profiles cut.Reg.name in
          replay_step p id cut.Reg.start (seed clock cut v) h a r;
          match Keyed.replay p id cut.Reg.start (seed clock cut v) h with | None -> () | Some s ->
            (match a,r with | N.Feed i bs,N.Ok -> if i = id then shaped_feed s bs | _,_ -> ()))

private let quiet_world (profiles:TLS13.Types.hostname -> U.profile) (clock:SZ.t{SZ.v clock > 0}) (os:Ledger.offers)
  (b:N.limits) (k:N.kernel Ep.local) (w:N.world Ep.local{forall (id:N.sid). live_w profiles clock os w id})
  (a:N.action{not (T.enabled b w a)}) :
  Lemma (D.supported (N.step b k w a) (fun u -> forall (id:N.sid). live_w profiles clock os u id)) =
  let goal (u:N.world Ep.local) : prop = forall (id:N.sid). live_w profiles clock os u id in
  let refused (u:N.world Ep.local{u == {w with N.public_log=(a,N.Refused)::w.public_log}}) : Lemma (goal u) =
    FStar.Classical.forall_intro (FStar.Classical.move_requires (quiet_one profiles clock os w a N.Refused u)) in
  match a with
  | N.Start role name ->
    if w.next >= b.sessions then refused ({w with N.public_log=(a,N.Refused)::w.public_log}) else (
      let fin (intended:option N.point{role = N.Server ==> Some? intended}) (local:Ep.local) : Lemma
        (goal (let c = {N.side=role; N.intended=intended; N.local=local; N.pending=B.empty; N.live=true} in
          let u = N.put ({w with N.next=w.next+1}) w.next c in {u with N.public_log=(a,N.Started w.next)::u.public_log})) =
        let c = {N.side=role; N.intended=intended; N.local=local; N.pending=B.empty; N.live=true} in
        let u0 = N.put ({w with N.next=w.next+1}) w.next c in
        let u = {u0 with N.public_log=(a,N.Started w.next)::u0.public_log} in
        FStar.Classical.forall_intro (FStar.Classical.move_requires (quiet_one profiles clock os w a (N.Started w.next) u)) in
      match role,N.lookup name k.N.credentials with
      | N.Client,None -> fin None (k.N.init_client name)
      | N.Client,Some cred -> fin (Some cred.N.verification_point) (k.N.init_client name)
      | N.Server,None -> refused ({w with N.public_log=(a,N.Refused)::w.public_log})
      | N.Server,Some cred -> fin (Some cred.N.verification_point) (k.N.init_server name cred))
  | N.CorruptSigningKey name -> (match N.lookup name k.N.credentials with
    | None -> refused ({w with N.public_log=(a,N.Refused)::w.public_log})
    | Some cred ->
      let u = {w with N.exposed=cred.N.verification_point::w.N.exposed;N.public_log=(a,N.Disclosed cred.N.scalar)::w.public_log} in
      FStar.Classical.forall_intro (FStar.Classical.move_requires (quiet_one profiles clock os w a (N.Disclosed cred.N.scalar) u)))
  | N.Feed i bytes -> (match w.at i with
    | Some c -> if c.live && B.length bytes <= w.input_left then (
        let u0 = N.put ({w with N.input_left=w.input_left - B.length bytes}) i ({c with N.pending=B.append c.N.pending bytes}) in
        let u = {u0 with N.public_log=(a,N.Ok)::u0.public_log} in
        FStar.Classical.forall_intro (FStar.Classical.move_requires (quiet_one profiles clock os w a N.Ok u)))
      else refused ({w with N.public_log=(a,N.Refused)::w.public_log})
    | None -> refused ({w with N.public_log=(a,N.Refused)::w.public_log}))
  | N.Disconnect i -> (match w.at i with
    | Some c -> if c.live then (
        let u0 = N.put w i ({c with N.live=false}) in
        let u = {u0 with N.public_log=(a,N.Ok)::u0.public_log} in
        FStar.Classical.forall_intro (FStar.Classical.move_requires (quiet_one profiles clock os w a N.Ok u)))
      else refused ({w with N.public_log=(a,N.Refused)::w.public_log})
    | None -> refused ({w with N.public_log=(a,N.Refused)::w.public_log}))
  | N.Drive i _ _ -> (match w.at i with
    | Some _ -> refused ({w with N.public_log=(a,N.Refused)::w.public_log})
    | None -> refused ({w with N.public_log=(a,N.Refused)::w.public_log}))

// Enabled drives.

private let tick_offers (t:Cut.tick Ep.local) (past:list (Cut.tick Ep.local)) (i id:N.sid) :
  Lemma (requires (match t with | Cut.Ran j _ _ _ _ _ -> j == i | Cut.Quiet _ -> True))
    (ensures (let next = Ledger.offers_at (t::past) in let old = Ledger.offers_at past in
      (id <> i \/ Some? (Reg.offer_at id old)) ==> Reg.offer_at id next == Reg.offer_at id old)) =
  match t with | Cut.Quiet _ -> () | Cut.Ran _ _ _ _ _ _ -> (match Ledger.offer_at t with | None -> () | Some _ -> ())

// The obligation the kernel law discharges for the driven session.
let premise (profiles:TLS13.Types.hostname -> U.profile) (clock:SZ.t{SZ.v clock > 0}) (st:T.state Ep.local)
  (i:N.sid) (offered:nat) (#side:N.role) (#n #cap:nat) (q:N.quantum Ep.local side n cap) : prop =
  match Reg.cut_at i st.world.public_log,Reg.offer_at i (Tracks.offers st) with
  | Some cut,Some v -> None? (Client.fresh i st.world.public_log) ==>
    (match Keyed.replay (profiles cut.Reg.name) i cut.Reg.start (seed clock cut v) st.world.public_log with
     | Some s -> exact (profiles cut.Reg.name) s offered q | None -> True)
  | _,_ -> True

#push-options "--z3rlimit 40"
private let driven_one (profiles:TLS13.Types.hostname -> U.profile) (clock:SZ.t{SZ.v clock > 0}) (k:N.kernel Ep.local)
  (st:T.state Ep.local{live profiles clock st /\ Tracks.ok profiles clock st})
  (i:N.sid) (c:N.cell Ep.local) (n:nat{n <= B.length c.pending /\ st.world.at i == Some c /\ c.live})
  (cap:nat{cap <= st.world.output_left}) (fuel:nat{fuel <= st.world.work_left}) (offered:nat)
  (q:N.quantum Ep.local c.side n cap{premise profiles clock st i offered q}) (id:N.sid) :
  Lemma (let x = T.driven k st i c n cap fuel (N.Drive i offered cap) q in live_w profiles clock (Tracks.offers x) x.world id) =
  let a = N.Drive i offered cap in
  let x = T.driven k st i c n cap fuel a q in
  let w = st.world in let h = w.public_log in let r = N.Output q.emitted q.outcome in
  Tracks.driven_log k st i c n cap fuel a q;
  Chain.drive_table w i c n cap fuel q;
  tick_offers (Cut.Ran i c (B.take n c.pending) cap fuel q) st.past i id;
  assert (live_w profiles clock (Tracks.offers st) w id);
  assert (x.world.public_log == (a,r)::h);
  if id <> i then (
    assert (x.world.at id == w.at id);
    match x.world.at id with | None -> () | Some cc ->
    match Client.fresh id h with | Some _ -> () | None ->
    match Reg.cut_at id h with | None -> () | Some cut -> cut_start id h;
      match Reg.offer_at id (Tracks.offers st) with | None -> () | Some v ->
        replay_step (profiles cut.Reg.name) id cut.Reg.start (seed clock cut v) h a r)
  else if q.outcome = N.Running && c.side = N.Client then (
    match Client.fresh i h with
    | Some name -> ()
    | None ->
      let Some cut = Reg.cut_at i h in cut_start i h;
      assert (Tracks.entry profiles clock st i);
      let Some v = Reg.offer_at i (Tracks.offers st) in
      let p = profiles cut.Reg.name in
      replay_step p i cut.Reg.start (seed clock cut v) h a r;
      let Some s = Keyed.replay p i cut.Reg.start (seed clock cut v) h in
      advance_shaped p s offered cap;
      match s with | Keyed.Reading _ _ _ _ _ -> () | _ ->
        let Some (expected,next) = Keyed.advance p s offered cap in
        assert (expected == r))
#pop-options

private let rec supported_forall (#t #a:Type0) (d:D.dist a) (p:t -> a -> prop) :
  Lemma (requires forall (j:t). D.supported d (p j)) (ensures D.supported d (fun x -> forall (j:t). p j x)) (decreases d) =
  match d with
  | D.Choice l r | D.Weighted _ l r ->
    let left (j:t) : Lemma (D.supported l (p j)) = assert (D.supported d (p j)) in
    let right (j:t) : Lemma (D.supported r (p j)) = assert (D.supported d (p j)) in
    FStar.Classical.forall_intro left; FStar.Classical.forall_intro right;
    supported_forall l p; supported_forall r p
  | _ -> ()

#push-options "--z3rlimit 60"
let round (#pub:N.public_setup) (#time:SZ.t) (#n:nat{Bound.limit <= n}) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ X.realizes f.x})
  (b:N.limits) (st:T.state Ep.local{live f.profiles clock st /\ Tracks.ok f.profiles clock st}) (a:N.action) :
  Lemma (D.supported (T.step b (End.kernel keys bs f clock tail ()) st a) (live f.profiles clock)) =
  let k = End.kernel keys bs f clock tail () in
  let d = T.step b k st a in
  if SZ.v clock = 0 then D.supported_all d (live f.profiles clock) else (
  let w = st.world in
  let os = Tracks.offers st in
  if not (T.enabled b w a) then (
    let past (x:T.state Ep.local) : prop = x.past == Cut.Quiet (T.disclosure k a)::st.past in
    let good (u:N.world Ep.local) : prop = forall (id:N.sid). live_w f.profiles clock os u id in
    assert (d == T.quiet b k st a);
    assert (D.supported d past);
    quiet_world f.profiles clock os b k w a;
    Pull.pull d (fun x -> x.T.world) good;
    D.supported_conj d past (fun x -> good x.T.world);
    D.supported_mono d (fun x -> past x /\ good x.T.world) (live f.profiles clock))
  else (
    let N.Drive i offered cap = a in
    let Some c = w.at i in
    let m = min offered (B.length c.pending) in let fuel = min b.per_drive w.work_left in
    T.driven_step b k st i offered cap c;
    let law = k.drive c.side c.local w.rng (B.take m c.pending) cap fuel in
    let pre (q:N.quantum Ep.local c.side m cap) : prop = premise f.profiles clock st i offered q in
    (match Reg.cut_at i w.public_log,Reg.offer_at i os with
     | Some cut,Some v ->
       if None? (Client.fresh i w.public_log) then (
         let p = f.profiles cut.Reg.name in
         match Keyed.replay p i cut.Reg.start (seed clock cut v) w.public_log with
         | Some s ->
           assert (Tracks.entry f.profiles clock st i);
           assert (Keyed.agrees p (Some s) (w.at i));
           if Keyed.Reading? s then D.supported_all law pre
           else (
             assert (shaped s);
             assert (c.side == N.Client /\ c.pending == Keyed.pending_of s);
             exact_law keys bs f clock tail () cut.Reg.name s c.local w.rng offered cap fuel;
             assert (B.take m c.pending == Keyed.input s offered);
             D.supported_mono law (exact #N.Client #m #cap p s offered) pre)
         | None -> D.supported_all law pre)
       else D.supported_all law pre
     | _,_ -> D.supported_all law pre);
    let each (q:N.quantum Ep.local c.side m cap) :
      Lemma (requires pre q) (ensures D.supported (T.drive_result k st i c m cap fuel a q) (live f.profiles clock)) =
        FStar.Classical.forall_intro (driven_one f.profiles clock k st i c m cap fuel offered q) in
    FStar.Classical.forall_intro (FStar.Classical.move_requires each);
    D.supported_mono law pre (fun q -> D.supported (T.drive_result k st i c m cap fuel a q) (live f.profiles clock));
    D.supported_bind law (T.drive_result k st i c m cap fuel a) (live f.profiles clock)))
#pop-options

let transfer (profiles:TLS13.Types.hostname -> U.profile) (clock:SZ.t)
  (x:T.state Ep.local{live profiles clock x}) (y:T.state Ep.local{Cells.matches x y}) :
  Lemma (live profiles clock y) =
  assert (Tracks.offers x == Tracks.offers y);
  if SZ.v clock > 0 then (
    let one (id:N.sid) : Lemma (live_w profiles clock (Tracks.offers y) y.world id) =
      Cells.cell x y id; assert (live_w profiles clock (Tracks.offers x) x.world id) in
    FStar.Classical.forall_intro one)
