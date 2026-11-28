module Atlas.KeySchedule.ActiveAppClientKeyed

// Extends the offer-stage replay of ActiveAppClientOfferTurn past the
// client's DH step. A derivation drive answered by (empty, Running) moves the
// tracked client to the key-installation cursor of ActivePairClientSetup, and
// every later key-installation drive is predicted by Ph.key_next. The
// predictions are support facts about the native kernel: no cache hit, no
// restriction on attacker input, and no conditioning on success.

module Turn = Atlas.KeySchedule.ActiveAppClientOfferTurn
module ODH = Atlas.KeySchedule.ActiveAppClientOfferDH
module P = Atlas.KeySchedule.ActivePairOfferSteps
module W = Atlas.KeySchedule.ActivePairOfferWait
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module Cursor = Atlas.KeySchedule.ActivePairOfferCursor
module Ph = Atlas.KeySchedule.ActivePairClientSetup
module Exact = Atlas.KeySchedule.ActivePairSetupInstall
module Prefix = Atlas.KeySchedule.ClientInstallationPrefix
module DP = Atlas.KeySchedule.ClientDerivationPrefix
module Room = Atlas.KeySchedule.ActivePairReaderRoom
module Bound = Atlas.KeySchedule.ActiveTranscriptBounds
module Start = Atlas.KeySchedule.ActiveEndpointStartup
module Derive = Atlas.KeySchedule.ActiveClientDerivationLaw
module Setup = Atlas.KeySchedule.ActiveClientSetupLaw
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module X = Atlas.KeySchedule.X25519
module N = Atlas.KeySchedule.ActiveHandshake
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module Q = Atlas.KeySchedule.ActiveAppQuiet
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module B = TLS13.Bytes
module SZ = FStar.SizeT
module D = SSProve.Distribution
module Hello = Atlas.KeySchedule.ClientHelloSampling
module HS = Atlas.KeySchedule.ActiveClientHelloStable
module CP = Atlas.KeySchedule.ActiveClientOfferProjection
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module Proj = Atlas.KeySchedule.ActiveTraceProjection

noeq type stage =
  | Offering : Turn.image -> stage
  | Keyed : raw:B.bytes -> pc:Ph.cursor -> pending:B.bytes -> stage
  // Protected reads: the reply and the consumed prefix depend on the
  // handshake traffic key, so the public replay keeps only the transcript.
  | Reading : raw:B.bytes -> stage

let pending_of (s:stage) = match s with | Offering v -> v.Turn.pending | Keyed _ _ q -> q | Reading _ -> B.empty

let pinned (s:stage) = not (Reading? s)

// Stages whose next drive is a protected read (or later).
let reads (s:stage) : option B.bytes = match s with
  | Keyed raw (Ph.Installed _) _ | Reading raw -> Some raw | _ -> None

let feed (s:stage) (bs:B.bytes) = match s with
  | Offering v -> Offering ({v with Turn.pending=B.append v.Turn.pending bs})
  | Keyed raw pc q -> Keyed raw pc (B.append q bs)
  | Reading raw -> Reading raw

// The installed key-schedule origin is existential: the stage records only
// public data (the ServerHello transcript and the cursor).
let keyed (cfg:CS.connection_config) (raw:B.bytes) (pc:Ph.cursor) (ep:Ep.local) : prop =
  exists (origin:CS.connection_state{Prefix.pending origin}).
    Some? origin.cs_model.model_handshake.hs_start /\
    Exact.projection cfg raw origin /\ Exact.next cfg raw origin pc ep N.Running

private let start_frame (origin:CS.connection_state{Prefix.pending origin}) (phase:nat{phase <= 2}) :
  Lemma ((Prefix.state origin phase).cs_model.model_handshake.hs_start == origin.cs_model.model_handshake.hs_start) =
  reveal_opaque (`%Prefix.state) Prefix.state

// A keyed client still holds its startup offer.
let started (cfg:CS.connection_config) (raw:B.bytes) (pc:Ph.cursor) (ep:Ep.local) :
  Lemma (requires keyed cfg raw pc ep /\ (Ph.Keys? pc \/ Ph.Installed? pc))
    (ensures Some? ep.conn.cs_model.model_handshake.hs_start) =
  eliminate exists (origin:CS.connection_state{Prefix.pending origin}).
    Some? origin.cs_model.model_handshake.hs_start /\
    Exact.projection cfg raw origin /\ Exact.next cfg raw origin pc ep N.Running
  with (match pc with
    | Ph.Keys (Ph.Install i) _ _ _ | Ph.Keys (Ph.DrainKeys i) _ _ _ -> start_frame origin i
    | Ph.Keys Ph.Probe _ _ _ | Ph.Installed _ -> start_frame origin 2
    | _ -> ())

// After installation the client keeps its ServerHello transcript, offer and
// shared secret (HS.fixed relative to the installed origin), hence its
// handshake-key address (HS.address) and traffic secret (ActiveTargetMaterial).
let reading (cfg:CS.connection_config) (raw:B.bytes) (ep:Ep.local) : prop =
  HS.entered ep.conn.cs_model /\
  (exists (origin:CS.connection_state{Prefix.pending origin}).
    Exact.projection cfg raw origin /\ HS.fixed (Prefix.state origin 2).cs_model ep.conn.cs_model)

let derived (v:Turn.image) : option stage =
  match v.Turn.cursor.W.progress with
  | W.Received sh raw ticks _ -> if Some? (CS.server_hello_kex sh) then
      Some (Keyed raw (Ph.Keys (Ph.DrainKeys 0) ticks v.Turn.cursor.W.physical v.Turn.cursor.W.ahead) (B.drop 0 v.Turn.pending))
    else None
  | _ -> None

let advance (p:U.profile) (s:stage) (offered cap:nat) : option (N.reply & stage) =
  match s with
  | Offering v ->
    if ODH.deriving v.Turn.cursor then
      (match derived v with | None -> None | Some next -> Some (N.Output B.empty N.Running,next))
    else (match Turn.advance p v offered cap with | None -> None | Some (r,next) -> Some (r,Offering next))
  | Keyed raw (Ph.Keys phase ticks physical ahead) q ->
    let pc,status = Ph.key_next p.cfg raw phase ticks physical ahead in
    Some (N.Output B.empty status,Keyed raw pc (B.drop 0 q))
  | Keyed _ _ _ | Reading _ -> None

let update (p:U.profile) (id:N.sid) (old:option stage) (a:N.action) (r:N.reply) : option stage =
  match old with | None -> None | Some s ->
  match a,r with
  | N.Start _ _,N.Started i | N.Disconnect i,N.Ok -> if id = i then None else old
  | N.Feed i bs,N.Ok -> if id = i then Some (feed s bs) else old
  | N.Drive i offered cap,N.Output _ status -> if i <> id then old else
    (match reads s with Some raw -> if status = N.Running then Some (Reading raw) else None | None ->
    match advance p s offered cap with | Some (expected,next) ->
      if r = expected && status = N.Running then Some next else None | None -> None)
  | _ -> old

let rec replay (p:U.profile) (id:N.sid) (start:nat) (seed:option stage) (h:N.history) : Tot (option stage) (decreases h) =
  if FStar.List.Tot.length h <= start then seed else match h with
  | [] -> None | (a,r)::prior -> update p id (replay p id start seed prior) a r

let local_agrees (p:U.profile) (s:stage) (ep:Ep.local) : prop = match s with
  | Offering v -> U.aligned p v.Turn.cursor ep
  | Keyed raw pc _ -> keyed p.cfg raw pc ep
  | Reading raw -> reading p.cfg raw ep

let agrees (p:U.profile) (s:option stage) (slot:option (N.cell Ep.local)) : prop =
  match s with | None -> True | Some s -> match slot with | None -> False | Some c ->
    c.side == N.Client /\ c.live /\ CP.domain N.Client c.local /\ local_agrees p s c.local /\
    (pinned s ==> c.pending == pending_of s)

let tracks (p:U.profile) (id:N.sid) (start:nat) (seed:option stage) (w:N.world Ep.local) : prop =
  start <= FStar.List.Tot.length w.public_log /\ agrees p (replay p id start seed w.public_log) (w.at id)

// Projection to the offer stage.

let lower (s:option stage) : option Turn.image = match s with | Some (Offering v) -> Some v | _ -> None
let lift (s:option Turn.image) : option stage = match s with | Some v -> Some (Offering v) | None -> None

private let received_none (p:U.profile) (v:Turn.image) (offered cap:nat) :
  Lemma (requires W.Received? v.Turn.cursor.W.progress) (ensures Turn.advance p v offered cap == None) = ()

let update_lower (p:U.profile) (id:N.sid) (old:option stage) (a:N.action) (r:N.reply) :
  Lemma (lower (update p id old a r) == Turn.update p id (lower old) a r) =
  match old with | None -> () | Some (Keyed _ _ _) | Some (Reading _) -> () | Some (Offering v) ->
  match a,r with
  | N.Drive i offered cap,N.Output _ status ->
    if i = id && ODH.deriving v.Turn.cursor then received_none p v offered cap
  | _ -> ()

let rec replay_lower (p:U.profile) (id:N.sid) (start:nat) (seed:option Turn.image) (h:N.history) :
  Lemma (ensures lower (replay p id start (lift seed) h) == Turn.replay p id start seed h) (decreases h) =
  if FStar.List.Tot.length h <= start then (match seed with | None | Some _ -> ()) else match h with
  | [] -> () | (a,r)::prior ->
    replay_lower p id start seed prior; update_lower p id (replay p id start (lift seed) prior) a r

let tracks_lower (p:U.profile) (id:N.sid) (start:nat) (seed:option Turn.image) (w:N.world Ep.local) :
  Lemma (requires tracks p id start (lift seed) w) (ensures Turn.tracks p id start seed w) =
  replay_lower p id start seed w.public_log;
  match replay p id start (lift seed) w.public_log with | None | Some (Keyed _ _ _) | Some (Reading _) | Some (Offering _) -> ()

let tracks_raise (p:U.profile) (id:N.sid) (start:nat) (seed:option Turn.image) (w:N.world Ep.local) :
  Lemma (requires Turn.tracks p id start seed w /\ FStar.List.Tot.length w.public_log == start /\
      (match w.at id with | Some c -> CP.domain c.side c.local | None -> True))
    (ensures tracks p id start (lift seed) w) =
  match seed with | None | Some _ -> ()

// Kernel law.

let input (s:stage) (offered:nat) = B.take (min offered (B.length (pending_of s))) (pending_of s)

let predicted (#av #cap:nat) (p:U.profile) (s:stage) (offered:nat)
  (q:N.quantum Ep.local N.Client av cap) : prop =
  match reads s with
  | Some raw -> q.outcome == N.Running ==> reading p.cfg raw q.local'
  | None ->
  match advance p s offered cap with | None -> True | Some (r,next) ->
    (av == min offered (B.length (pending_of s)) /\ r == N.Output q.emitted q.outcome /\ q.outcome == N.Running) ==>
      (local_agrees p next q.local' /\ pending_of next == B.drop q.consumed (pending_of s))

// Reads are predicted for every input: the consumed bytes are not public.
let law (p:U.profile) (k:N.kernel Ep.local) : prop =
  forall (s:stage) (ep:Ep.local) (h:N.rng_history) (offered cap:nat) (work:pos) (bs:B.bytes).
    local_agrees p s ep /\ CP.domain N.Client ep /\ (pinned s ==> bs == input s offered) ==>
      D.supported (k.drive N.Client ep h bs cap work) (predicted #(B.length bs) #cap p s offered)

private let take_length (bs:B.bytes) (n:nat{n <= B.length bs}) : Lemma (B.length (B.take n bs) == n) = ()

private let offer_case (p:U.profile) (k:N.kernel Ep.local{U.dispatch p k}) (v:Turn.image{not (ODH.deriving v.Turn.cursor)})
  (ep:Ep.local{U.aligned p v.Turn.cursor ep}) (h:N.rng_history) (offered cap:nat) (work:pos) :
  Lemma (D.supported (k.drive N.Client ep h (input (Offering v) offered) cap work) (predicted #_ #cap p (Offering v) offered)) =
  [@@FStar.Attributes.inline_let_vc] let bs = input (Offering v) offered in
  match v.Turn.cursor.W.progress with
  | W.Prefix (Cursor.Live phase ticks offer) ->
    assert (v.Turn.cursor == P.live phase ticks offer ep);
    let q = P.native p.cfg p.ser p.network phase ticks offer ep p.parser p.clear [] bs cap p.width p.other p.net p.app in
    assert (k.drive N.Client ep h bs cap work == D.Return q);
    let Some (_,op) = W.turn p.cfg p.ser (SZ.v p.network) cap p.width p.clear bs v.Turn.cursor in
    (match op with | W.Output _ | W.Input _ _ -> ())
  | W.Prefix Cursor.Closed | W.Received _ _ _ _ ->
    assert (advance p (Offering v) offered cap == None);
    D.supported_all (k.drive N.Client ep h bs cap work) (predicted #_ #cap p (Offering v) offered)

private let derive_case (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ X.realizes f.x})
  (name:TLS13.Types.hostname) (v:Turn.image{ODH.deriving v.Turn.cursor})
  (ep:Ep.local{U.aligned (f.profiles name) v.Turn.cursor ep}) (h:N.rng_history) (offered cap:nat) (work:pos) :
  Lemma (D.supported ((End.kernel keys bs f clock tail ()).drive N.Client ep h (input (Offering v) offered) cap work)
    (predicted #_ #cap (f.profiles name) (Offering v) offered)) =
  let p = f.profiles name in let x = v.Turn.cursor in
  let av = min offered (B.length v.Turn.pending) in let bs' = input (Offering v) offered in
  take_length v.Turn.pending av;
  ODH.selected p x ep;
  ODH.native keys bs f clock tail () name x ep h bs' cap work;
  Derive.native f.hello f.x ep [] B.empty av cap;
  let q = Derive.issue f.hello f.x ep av cap in
  let W.Received sh raw ticks _ = x.W.progress in
  assert (DP.pending ep.conn);
  let base = Atlas.KeySchedule.ActivePairOfferView.projection p.cfg Cursor.StartupDrain in
  assert (Atlas.KeySchedule.ActivePairReceiveState.view ep.conn ==
    {base with transcript=raw;meta={base.meta with control=CS.ControlHandshaking CS.HsServerHelloReceived}});
  match Derive.shared f.hello f.x ep with
  | None -> ()
  | Some ss ->
    let origin = q.local'.conn in
    assert (origin == CM.derived_shared_secret_state ep.conn ss);
    introduce forall pc physical ahead.
      (Ph.installed p.cfg raw pc physical ahead).projection ==
        Some (Atlas.KeySchedule.ActivePairReceiveState.view (Prefix.state origin 2))
    with Ph.installed_exact p.cfg ep.conn ss raw pc physical ahead;
    Ph.installed_exact p.cfg ep.conn ss raw (Atlas.KeySchedule.ActiveClientClock.Tick 1) B.empty B.empty;
    Prefix.initial_state origin;
    let pc = Ph.Keys (Ph.DrainKeys 0) ticks x.W.physical x.W.ahead in
    assert (Exact.next p.cfg raw origin pc q.local' N.Running);
    assert (keyed p.cfg raw pc q.local');
    assert (reads (Offering v) == None);
    assert (local_agrees p (Keyed raw pc (B.drop 0 v.Turn.pending)) q.local')

// Entering the read phase: the installed state is its own fixed origin.
let enter (p:U.profile) (s:stage) (raw:B.bytes) (ep:Ep.local) :
  Lemma (requires local_agrees p s ep /\ reads s == Some raw) (ensures reading p.cfg raw ep) =
  match s with
  | Reading _ -> ()
  | Keyed _ (Ph.Installed rd) _ ->
    eliminate exists (origin:CS.connection_state{Prefix.pending origin}).
      Some? origin.cs_model.model_handshake.hs_start /\
      Exact.projection p.cfg raw origin /\ Exact.next p.cfg raw origin (Ph.Installed rd) ep N.Running
    with (Prefix.state_frame origin 2; Prefix.phase_control origin 2;
      introduce exists (o:CS.connection_state{Prefix.pending o}).
        Exact.projection p.cfg raw o /\ HS.fixed (Prefix.state o 2).cs_model ep.conn.cs_model
      with origin and ())

// Every drive the checked client contract admits keeps the read invariant;
// this covers the protected-read, validation, signature, Finished and any
// residual kernel branch alike.
let keep (p:U.profile) (k:N.kernel Ep.local{Guard.implements CP.domain k Ep.project Check.spec})
  (raw:B.bytes) (ep:Ep.local{reading p.cfg raw ep /\ CP.domain N.Client ep}) (h:N.rng_history) (bs:B.bytes) (cap work:nat) :
  Lemma (D.supported (k.drive N.Client ep h bs cap work) (fun q -> reading p.cfg raw q.local')) =
  Guard.at CP.domain Ep.project Check.spec k N.Client ep h bs cap work;
  let d = k.drive N.Client ep h bs cap work in
  let one (q:N.quantum Ep.local N.Client (B.length bs) cap) : Lemma
    (CP.domain N.Client q.local' /\ Check.spec N.Client (Ep.project ep) h bs cap work (Proj.quantum Ep.project q) ==>
      reading p.cfg raw q.local') =
    if CP.domain N.Client q.local' /\ Check.spec N.Client (Ep.project ep) h bs cap work (Proj.quantum Ep.project q) then (
      HS.action ep.conn (Proj.quantum Ep.project q);
      eliminate exists (origin:CS.connection_state{Prefix.pending origin}).
        Exact.projection p.cfg raw origin /\ HS.fixed (Prefix.state origin 2).cs_model ep.conn.cs_model
      with (HS.fixed_trans (Prefix.state origin 2).cs_model ep.conn.cs_model q.local'.conn.cs_model;
        introduce exists (o:CS.connection_state{Prefix.pending o}).
          Exact.projection p.cfg raw o /\ HS.fixed (Prefix.state o 2).cs_model q.local'.conn.cs_model
        with origin and ())) in
  FStar.Classical.forall_intro one;
  D.supported_mono d (fun q -> CP.domain N.Client q.local' /\
    Check.spec N.Client (Ep.project ep) h bs cap work (Proj.quantum Ep.project q)) (fun q -> reading p.cfg raw q.local')

private let room (origin:CS.connection_state{Prefix.pending origin}) (phase:Ph.phase) (ticks:pos)
  (physical:B.bytes) (ahead:Atlas.KeySchedule.ActivePairReaderState.pending)
  (ep:Ep.local{Exact.aligned origin phase ticks physical ahead ep}) :
  Lemma (not (Start.select ep) /\ B.length origin.cs_model.model_handshake.hs_transcript <= Bound.limit) =
  let i = match phase with | Ph.DrainKeys i | Ph.Install i -> i | Ph.Probe -> 2 | Ph.Derive -> false_elim () in
  Prefix.state_frame origin i; Prefix.phase_control origin i; Room.room ep.conn

private let keys_case (#pub:N.public_setup) (#time:SZ.t) (#n:nat{Bound.limit <= n}) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ X.realizes f.x})
  (p:U.profile) (raw:B.bytes) (phase:Ph.phase) (ticks:pos) (physical:B.bytes)
  (ahead:Atlas.KeySchedule.ActivePairReaderState.pending) (pnd:B.bytes)
  (ep:Ep.local{keyed p.cfg raw (Ph.Keys phase ticks physical ahead) ep}) (h:N.rng_history) (offered cap:nat) (work:pos) :
  Lemma (D.supported ((End.kernel keys bs f clock tail ()).drive N.Client ep h
      (input (Keyed raw (Ph.Keys phase ticks physical ahead) pnd) offered) cap work)
    (predicted #_ #cap p (Keyed raw (Ph.Keys phase ticks physical ahead) pnd) offered)) =
  let s = Keyed raw (Ph.Keys phase ticks physical ahead) pnd in
  let av = min offered (B.length pnd) in let bs' = input s offered in
  take_length pnd av;
  eliminate exists (origin:CS.connection_state{Prefix.pending origin}).
    Some? origin.cs_model.model_handshake.hs_start /\
    Exact.projection p.cfg raw origin /\ Exact.next p.cfg raw origin (Ph.Keys phase ticks physical ahead) ep N.Running
  with (
    room origin phase ticks physical ahead ep;
    let p' = f.profiles ep.conn.cs_model.model_config.config_server_name in
    End.client keys bs f clock tail () ep h bs' cap work;
    Setup.installed p' f.hello f.x f.protected.installs (End.checks f tail) p.cfg raw origin phase ticks ep
      h bs' cap work [] B.empty;
    let q = Exact.run p.cfg raw origin phase ticks ep.physical ep.ahead ep [] B.empty av cap in
    let pc,status = Ph.key_next p.cfg raw phase ticks physical ahead in
    if q.outcome = N.Running then assert (keyed p.cfg raw pc q.local'))

// The exact native key-installation drive, for every attacker input.
let key_drive (#pub:N.public_setup) (#time:SZ.t) (#n:nat{Bound.limit <= n}) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ X.realizes f.x})
  (p:U.profile) (raw:B.bytes) (phase:Ph.phase) (ticks:pos) (physical:B.bytes)
  (ahead:Atlas.KeySchedule.ActivePairReaderState.pending)
  (ep:Ep.local{keyed p.cfg raw (Ph.Keys phase ticks physical ahead) ep}) (h:N.rng_history) (net:B.bytes) (cap:nat) (work:pos) :
  Lemma (exists (q:N.quantum Ep.local N.Client (B.length net) cap).
    (End.kernel keys bs f clock tail ()).drive N.Client ep h net cap work == D.Return q /\
    q.consumed == 0 /\ q.emitted == B.empty /\ q.draws == [] /\ q.milestones == [] /\
    (let pc,status = Ph.key_next p.cfg raw phase ticks physical ahead in
      q.outcome == status /\ (status == N.Running ==> keyed p.cfg raw pc q.local'))) =
  eliminate exists (origin:CS.connection_state{Prefix.pending origin}).
    Some? origin.cs_model.model_handshake.hs_start /\
    Exact.projection p.cfg raw origin /\ Exact.next p.cfg raw origin (Ph.Keys phase ticks physical ahead) ep N.Running
  with (
    room origin phase ticks physical ahead ep;
    let p' = f.profiles ep.conn.cs_model.model_config.config_server_name in
    End.client keys bs f clock tail () ep h net cap work;
    Setup.installed p' f.hello f.x f.protected.installs (End.checks f tail) p.cfg raw origin phase ticks ep
      h net cap work [] B.empty;
    let q = Exact.run p.cfg raw origin phase ticks ep.physical ep.ahead ep [] B.empty (B.length net) cap in
    let pc,status = Ph.key_next p.cfg raw phase ticks physical ahead in
    (if q.outcome = N.Running then assert (keyed p.cfg raw pc q.local'));
    introduce exists (q:N.quantum Ep.local N.Client (B.length net) cap).
      (End.kernel keys bs f clock tail ()).drive N.Client ep h net cap work == D.Return q /\
      q.consumed == 0 /\ q.emitted == B.empty /\ q.draws == [] /\ q.milestones == [] /\
      (q.outcome == status /\ (status == N.Running ==> keyed p.cfg raw pc q.local')) with q and ())

let kernel (#pub:N.public_setup) (#time:SZ.t) (#n:nat{Bound.limit <= n}) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Ep.local{Guard.implements CP.domain tail Ep.project Check.spec})
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ X.realizes f.x /\ Hello.realizes_p256 f.p256}) (name:TLS13.Types.hostname) :
  Lemma (law (f.profiles name) (End.kernel keys bs f clock tail ())) =
  let p = f.profiles name in let k = End.kernel keys bs f clock tail () in
  End.dispatch keys bs f clock tail () name;
  Atlas.KeySchedule.ActiveClassicalClientProjection.projection keys bs f clock tail ();
  let one (s:stage) (ep:Ep.local) (h:N.rng_history) (offered cap:nat) (work:pos) (bs':B.bytes) :
    Lemma (local_agrees p s ep /\ CP.domain N.Client ep /\ (pinned s ==> bs' == input s offered) ==>
      D.supported (k.drive N.Client ep h bs' cap work) (predicted #(B.length bs') #cap p s offered)) =
    introduce local_agrees p s ep /\ CP.domain N.Client ep /\ (pinned s ==> bs' == input s offered) ==>
      D.supported (k.drive N.Client ep h bs' cap work) (predicted #(B.length bs') #cap p s offered)
    with (match reads s with
    | Some raw ->
      enter p s raw ep; keep p k raw ep h bs' cap work;
      D.supported_mono (k.drive N.Client ep h bs' cap work) (fun q -> reading p.cfg raw q.local')
        (predicted #(B.length bs') #cap p s offered)
    | None -> match s with
    | Offering v -> if ODH.deriving v.Turn.cursor then derive_case keys bs f clock tail () name v ep h offered cap work
      else offer_case p k v ep h offered cap work
    | Keyed raw (Ph.Keys phase ticks physical ahead) pnd ->
      keys_case keys bs f clock tail () p raw phase ticks physical ahead pnd ep h offered cap work
    | Keyed _ _ _ -> D.supported_all (k.drive N.Client ep h bs' cap work) (predicted #(B.length bs') #cap p s offered)) in
  introduce forall (s:stage) (ep:Ep.local) (h:N.rng_history) (offered cap:nat) (work:pos) (bs':B.bytes).
      local_agrees p s ep /\ CP.domain N.Client ep /\ (pinned s ==> bs' == input s offered) ==>
      D.supported (k.drive N.Client ep h bs' cap work) (predicted #(B.length bs') #cap p s offered)
  with one s ep h offered cap work bs'

// Scheduler rounds, for every action including other sessions' turns.

let round (p:U.profile) (k:N.kernel Ep.local{law p k /\ Guard.implements CP.domain k Ep.project Check.spec})
  (b:N.limits) (id:N.sid) (start:nat) (seed:option stage)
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
      let av = min offered (B.length c.pending) in let bs = B.take av c.pending in let work = min b.per_drive w.work_left in
      let dl = k.drive c.side c.local w.rng bs cap work in let answer = N.drive_answer w i c av cap work a in
      let ok (q:N.quantum Ep.local c.side av cap) = match old with | None -> True | Some s ->
        if i <> id then True else CP.domain c.side q.local' /\ (match reads s with
        | Some raw -> q.outcome == N.Running ==> reading p.cfg raw q.local'
        | None -> match advance p s offered cap with | None -> True | Some (r,next) ->
          (r == N.Output q.emitted q.outcome /\ q.outcome == N.Running) ==>
            (local_agrees p next q.local' /\ pending_of next == B.drop q.consumed (pending_of s))) in
      (match old with | None -> D.supported_all dl ok | Some s ->
        if i = id then (
          assert (c.side == N.Client /\ (pinned s ==> c.pending == pending_of s) /\ local_agrees p s c.local);
          assert (CP.domain N.Client c.local);
          assert (pinned s ==> bs == input s offered);
          assert (D.supported (k.drive N.Client c.local w.rng bs cap work) (predicted #(B.length bs) #cap p s offered));
          Guard.at CP.domain Ep.project Check.spec k c.side c.local w.rng bs cap work;
          D.supported_conj dl (fun q -> CP.domain c.side q.local' /\
            Check.spec c.side (Ep.project c.local) w.rng bs cap work (Proj.quantum Ep.project q))
            (predicted #(B.length bs) #cap p s offered);
          D.supported_mono dl (fun q -> (CP.domain c.side q.local' /\
            Check.spec c.side (Ep.project c.local) w.rng bs cap work (Proj.quantum Ep.project q)) /\
            predicted #(B.length bs) #cap p s offered q) ok)
        else D.supported_all dl ok);
      let each (q:N.quantum Ep.local c.side av cap) : Lemma (ok q ==> D.supported (answer q) post) =
        if ok q then (
          Atlas.KeySchedule.ActiveSessionChain.drive_table w i c av cap work q;
          let sigs = match c.side,c.intended with | N.Server,Some point -> FStar.List.Tot.append w.signatures (N.tag_attempts i point q.attempts)
            | _ -> w.signatures in
          Q.unchanged {w with signatures=sigs;work_left=w.work_left-work;output_left=w.output_left-cap;
            rng=FStar.List.Tot.append w.rng q.draws} i c.intended q.milestones;
          assert ((N.finish_drive w i c av cap work q).public_log == w.public_log);
          (match old with | None -> () | Some s -> if i = id then
            match reads s with | Some _ -> () | None ->
            match advance p s offered cap with | None | Some _ -> ())) in
      FStar.Classical.forall_intro each;
      D.supported_mono dl ok (fun q -> D.supported (answer q) post);
      D.supported_bind dl answer post; N.scheduled_drive b k w i c offered cap)

let rec run (p:U.profile) (k:N.kernel Ep.local{law p k /\ Guard.implements CP.domain k Ep.project Check.spec})
  (b:N.limits) (id:N.sid) (start:nat) (seed:option stage)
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
