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

module V = Atlas.KeySchedule.ActivePairReaderState
module J = Atlas.KeySchedule.ActivePairJointState
module RS = Atlas.KeySchedule.ActiveAppReadSim
module RL = Atlas.KeySchedule.ActiveAppReadLocal
module RW = Atlas.KeySchedule.ActiveAppReadWait
module Cert = Atlas.KeySchedule.ClientCertificate
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module TK = TLS13.Keys
module Cr = TLS13.Crypto.Spec
module RK = Atlas.KeySchedule.ActiveAppClientReadKey
module Lem = TLS13.ConnectionState.Lemmas
module WS = Atlas.KeySchedule.ActiveClientWriterStable
module PA = Atlas.KeySchedule.ActiveClientPostAccept

// Public events of the protected-read phase, newest first.
noeq type event =
  | Fed : B.bytes -> event
  | Drove : offered:nat -> reply:N.reply -> event

// Keyed and Reading stages keep the ServerHello cursor of the DH step (the
// anchor), which locates the matching flight-cache entry after the offer
// stage is gone. Reading keeps the installed reader state, the pending input
// at installation and the public trail since: the reader state and the
// pending input depend on the handshake traffic key, so the replay keeps
// only public data and `sim` recomputes them for each candidate key.
noeq type stage =
  | Offering : Turn.image -> stage
  | Keyed : anchor:W.local -> raw:B.bytes -> pc:Ph.cursor -> pending:B.bytes -> stage
  | Reading : anchor:W.local -> raw:B.bytes -> rd:V.result -> q0:B.bytes -> trail:list event -> stage

let pending_of (s:stage) = match s with | Offering v -> v.Turn.pending | Keyed _ _ _ q -> q | Reading _ _ _ q _ -> q

let pinned (s:stage) = match s with | Reading _ _ _ _ trail -> Nil? trail | _ -> true

// Stages whose next drive is a protected read (or later).
let reads (s:stage) : option B.bytes = match s with
  | Reading _ raw _ _ _ -> Some raw | _ -> None

let feed (s:stage) (bs:B.bytes) = match s with
  | Offering v -> Offering ({v with Turn.pending=B.append v.Turn.pending bs})
  | Keyed x raw pc q -> Keyed x raw pc (B.append q bs)
  | Reading x raw rd q trail -> Reading x raw rd q (Fed bs::trail)

// The key-holding replay of the read trail.
let rec sim (t:RS.tools) (p:U.profile) (alg:TLS13.Crypto.Spec.aead_alg) (ks:TLS13.Crypto.Spec.secret)
  (rd:V.result) (q:B.bytes) (trail:list event) : Tot (option (V.result & B.bytes)) (decreases trail) =
  match trail with
  | [] -> Some (rd,q)
  | e::older -> match sim t p alg ks rd q older with | None -> None | Some (r,qq) ->
    match e with
    | Fed bs -> Some (r,B.append qq bs)
    | Drove offered reply -> RL.advance t p alg ks r qq offered reply

// The replay continues past the drain that accepts the server Finished: the
// client then runs the public phase machine of ActiveClientPostAccept, which
// moves on every Running drive and consumes no input.
let rec after (t:RS.tools) (p:U.profile) (alg:TLS13.Crypto.Spec.aead_alg) (ks:TLS13.Crypto.Spec.secret)
  (rd:V.result) (q:B.bytes) (trail:list event) : Tot (option (PA.post & B.bytes)) (decreases trail) =
  match trail with
  | [] -> None
  | e::older -> match after t p alg ks rd q older with
    | Some (ps,qq) -> (match e with
      | Fed bs -> Some (ps,B.append qq bs)
      | Drove _ reply -> (match reply with | N.Output _ N.Running -> Some (PA.next ps,B.drop 0 qq) | _ -> None))
    | None -> match e with
      | Fed _ -> None
      | Drove offered reply -> match sim t p alg ks rd q older with | None -> None | Some (r,qq) ->
        match PA.accept_post t p alg ks r with
        | Some ps -> if reply = N.Output B.empty N.Running then Some (ps,B.drop 0 qq) else None
        | None -> match PA.accept_net t p alg ks r qq offered with
          | Some (ps,q') -> if reply = N.Output B.empty N.Running then Some (ps,q') else None
          | None -> None

let finish_post (t:RS.tools) (p:U.profile) (alg:TLS13.Crypto.Spec.aead_alg) (ks:TLS13.Crypto.Spec.secret) (rd:V.result) :
  Lemma (requires Some? (RS.finish t p alg ks rd)) (ensures None? (RL.post t p rd)) = ()

let wait_post (t:RS.tools) (p:U.profile) (alg:TLS13.Crypto.Spec.aead_alg) (ks:TLS13.Crypto.Spec.secret) (rd:V.result)
  (q:B.bytes) (offered:nat) :
  Lemma (requires Some? (RW.finish t p alg ks rd q offered)) (ensures None? (RL.post t p rd)) = ()

// The two replays never both continue.
let rec after_sim (t:RS.tools) (p:U.profile) (alg:TLS13.Crypto.Spec.aead_alg) (ks:TLS13.Crypto.Spec.secret)
  (rd:V.result) (q:B.bytes) (trail:list event) :
  Lemma (ensures Some? (after t p alg ks rd q trail) ==> None? (sim t p alg ks rd q trail)) (decreases trail) =
  match trail with
  | [] -> ()
  | e::older -> after_sim t p alg ks rd q older;
    match after t p alg ks rd q older with | Some _ -> () | None ->
    match e with | Fed _ -> () | Drove offered reply ->
    match sim t p alg ks rd q older with | None -> () | Some (r,qq) ->
    match PA.accept_post t p alg ks r with
    | None -> (match PA.accept_net t p alg ks r qq offered with | None -> () | Some _ ->
      PA.net_finish t p alg ks r qq offered; RW.finish_step t p alg ks r qq offered; wait_post t p alg ks r qq offered)
    | Some _ ->
      PA.accept_finish t p alg ks r; RS.finish_step t p alg ks r qq offered; finish_post t p alg ks r

// A drive from read state r that none of the simulator's cases covers: not
// a replayed protected read or probe, not a passing local check and not a
// drain or read that verifies the server Finished (which either enters the
// post-accept phase machine or ends the session, see finish_running).
let uncovered (t:RS.tools) (p:U.profile) (alg:TLS13.Crypto.Spec.aead_alg) (ks:TLS13.Crypto.Spec.secret)
  (r:V.result) (qq:B.bytes) (offered:nat) : bool =
  None? (RS.step t p alg ks r qq offered) && None? (RL.post t p r) &&
  None? (RS.finish t p alg ks r) && None? (RW.finish t p alg ks r qq offered)

// A verifying drain or read that does not enter the phase machine ends the
// session: the only Running outcome has ticks left.
let finish_running (t:RS.tools) (p:U.profile) (alg:TLS13.Crypto.Spec.aead_alg) (ks:TLS13.Crypto.Spec.secret) (rd:V.result) :
  Lemma (requires (match RS.finish t p alg ks rd with Some (st,_) -> st == N.Running | None -> False))
    (ensures Some? (PA.accept_post t p alg ks rd)) = ()

let wait_running (t:RS.tools) (p:U.profile) (alg:TLS13.Crypto.Spec.aead_alg) (ks:TLS13.Crypto.Spec.secret) (rd:V.result)
  (q:B.bytes) (offered:nat) :
  Lemma (requires (match RW.finish t p alg ks rd q offered with Some (st,_,_,_) -> st == N.Running | None -> False))
    (ensures Some? (PA.accept_net t p alg ks rd q offered)) = ()

// No held reader state of the profile has an uncovered drive (established
// separately, from the configuration and PKI premises).
let covering (p:U.profile) : prop =
  forall (t:RS.tools) (g:J.reading) (r:V.result) (ep:Ep.local) (q:B.bytes) (offered:nat).
    (g.profile == p /\ RS.held g r ep) ==> not (uncovered t p g.alg g.ks r q offered)

// The trail reached such a drive: the only way both replays stop while the
// session is still live.
let rec escaped (t:RS.tools) (p:U.profile) (alg:TLS13.Crypto.Spec.aead_alg) (ks:TLS13.Crypto.Spec.secret)
  (rd:V.result) (q:B.bytes) (trail:list event) : Tot bool (decreases trail) =
  match trail with
  | [] -> false
  | e::older -> escaped t p alg ks rd q older ||
    (match e with
     | Fed _ -> false
     | Drove offered _ -> None? (after t p alg ks rd q older) &&
       (match sim t p alg ks rd q older with | None -> false | Some (r,qq) -> uncovered t p alg ks r qq offered))

let whole (t:RS.tools) (p:U.profile) (alg:TLS13.Crypto.Spec.aead_alg) (ks:TLS13.Crypto.Spec.secret)
  (rd:V.result) (q:B.bytes) (trail:list event) : prop =
  Some? (sim t p alg ks rd q trail) \/ Some? (after t p alg ks rd q trail) \/
  (escaped t p alg ks rd q trail /\ ~(covering p))

// The installed key-schedule origin is existential: the stage records only
// public data (the ServerHello transcript and the cursor).
let keyed (cfg:CS.connection_config) (raw:B.bytes) (pc:Ph.cursor) (ep:Ep.local) : prop =
  exists (origin:CS.connection_state{Prefix.pending origin}).
    Some? origin.cs_model.model_handshake.hs_start /\ origin.cs_model.model_config == cfg /\
    Exact.projection cfg raw origin /\ Exact.next cfg raw origin pc ep N.Running

private let start_frame (origin:CS.connection_state{Prefix.pending origin}) (phase:nat{phase <= 2}) :
  Lemma ((Prefix.state origin phase).cs_model.model_handshake.hs_start == origin.cs_model.model_handshake.hs_start) =
  reveal_opaque (`%Prefix.state) Prefix.state

// A keyed client still holds its startup offer.
let started (cfg:CS.connection_config) (raw:B.bytes) (pc:Ph.cursor) (ep:Ep.local) :
  Lemma (requires keyed cfg raw pc ep /\ (Ph.Keys? pc \/ Ph.Installed? pc))
    (ensures Some? ep.conn.cs_model.model_handshake.hs_start) =
  eliminate exists (origin:CS.connection_state{Prefix.pending origin}).
    Some? origin.cs_model.model_handshake.hs_start /\ origin.cs_model.model_config == cfg /\
    Exact.projection cfg raw origin /\ Exact.next cfg raw origin pc ep N.Running
  with (match pc with
    | Ph.Keys (Ph.Install i) _ _ _ | Ph.Keys (Ph.DrainKeys i) _ _ _ -> start_frame origin i
    | Ph.Keys Ph.Probe _ _ _ | Ph.Installed _ -> start_frame origin 2
    | _ -> ())

// After installation the client keeps its ServerHello transcript, offer and
// shared secret (HS.fixed relative to the installed origin), hence its
// handshake-key address (HS.address) and traffic secret (ActiveTargetMaterial).
// Its record writer also stays keyed at the handshake epoch with sequence 0
// until it sends its Finished (WS.good).
let reading (cfg:CS.connection_config) (raw:B.bytes) (ep:Ep.local) : prop =
  HS.entered ep.conn.cs_model /\ Some? ep.conn.cs_model.model_handshake.hs_keys.ks_shared_secret /\
  WS.good ep.conn.cs_model /\
  (exists (origin:CS.connection_state{Prefix.pending origin}).
    Exact.projection cfg raw origin /\ HS.fixed (Prefix.state origin 2).cs_model ep.conn.cs_model)

// The client keeps the hellos, offer and shared secret of its DH-step state,
// which was aligned with the anchor. ActiveAppClientPrimaryDH.matched needs
// only that state, so the anchor locates the session's cache entry later.
let anchored (p:U.profile) (x:W.local) (ep:Ep.local) : prop =
  ODH.deriving x /\ HS.entered ep.conn.cs_model /\
  (exists (c0:Ep.local). U.aligned p x c0 /\ Derive.selected c0 /\ HS.fixed c0.conn.cs_model ep.conn.cs_model)

let anchor (s:stage) : option W.local = match s with
  | Offering _ -> None | Keyed x _ _ _ -> Some x | Reading x _ _ _ _ -> Some x

// The anchor every successor of s carries.
let anchor_after (s:stage) : option W.local = match s with
  | Offering v -> if ODH.deriving v.Turn.cursor then Some v.Turn.cursor else None | _ -> anchor s

let anchoring (p:U.profile) (a:option W.local) (ep:Ep.local) : prop =
  match a with | None -> True | Some x -> anchored p x ep

let derived (v:Turn.image) : option stage =
  match v.Turn.cursor.W.progress with
  | W.Received sh raw ticks _ -> if Some? (CS.server_hello_kex sh) then
      Some (Keyed v.Turn.cursor raw (Ph.Keys (Ph.DrainKeys 0) ticks v.Turn.cursor.W.physical v.Turn.cursor.W.ahead) (B.drop 0 v.Turn.pending))
    else None
  | _ -> None

let advance (p:U.profile) (s:stage) (offered cap:nat) : option (N.reply & stage) =
  match s with
  | Offering v ->
    if ODH.deriving v.Turn.cursor then
      (match derived v with | None -> None | Some next -> Some (N.Output B.empty N.Running,next))
    else (match Turn.advance p v offered cap with | None -> None | Some (r,next) -> Some (r,Offering next))
  | Keyed x raw (Ph.Keys phase ticks physical ahead) q ->
    (match Ph.key_next p.cfg raw phase ticks physical ahead with
     | Ph.Installed rd,status -> Some (N.Output B.empty status,Reading x raw rd (B.drop 0 q) [])
     | pc,status -> Some (N.Output B.empty status,Keyed x raw pc (B.drop 0 q)))
  | Keyed _ _ _ _ | Reading _ _ _ _ _ -> None

let update (p:U.profile) (id:N.sid) (old:option stage) (a:N.action) (r:N.reply) : option stage =
  match old with | None -> None | Some s ->
  match a,r with
  | N.Start _ _,N.Started i | N.Disconnect i,N.Ok -> if id = i then None else old
  | N.Feed i bs,N.Ok -> if id = i then Some (feed s bs) else old
  | N.Drive i offered cap,N.Output _ status -> if i <> id then old else
    (match s with
    | Reading x raw rd q0 trail -> if status = N.Running then Some (Reading x raw rd q0 (Drove offered r::trail)) else None
    | _ ->
    match advance p s offered cap with | Some (expected,next) ->
      if r = expected && status = N.Running then Some next else None | None -> None)
  | _ -> old

let rec replay (p:U.profile) (id:N.sid) (start:nat) (seed:option stage) (h:N.history) : Tot (option stage) (decreases h) =
  if FStar.List.Tot.length h <= start then seed else match h with
  | [] -> None | (a,r)::prior -> update p id (replay p id start seed prior) a r

// The server handshake traffic key a client state is committed to: a function
// of its shared secret and hellos only, so HS.fixed preserves it.
let schedule (h:CS.handshake_state) : GTot (option (Cr.aead_alg & Cr.secret)) =
  match h.hs_keys.ks_shared_secret,Corr.transcript_checkpoint_bytes Id.TH_SH h with
  | Some sh,Some hello -> Some (CS.negotiated_aead_alg h,
      TK.server_handshake_traffic_secret (TK.handshake_secret (TK.early_secret B.empty) sh) (Cr.sha256 hello))
  | _ -> None

let schedule_of (ep:Ep.local) = schedule ep.conn.cs_model.model_handshake

let schedule_fixed (m n:CS.connection_model) :
  Lemma (requires HS.fixed m n /\ Some? m.model_handshake.hs_keys.ks_shared_secret)
    (ensures schedule n.model_handshake == schedule m.model_handshake) =
  match m.model_handshake.hs_client_hello,m.model_handshake.hs_server_hello with
  | Some _,Some _ -> RK.checkpoint m n
  | _ -> ()

// The installed reader's keys are the committed ones.
let held_schedule (p:U.profile) (x:W.local) (g:J.reading) (rd:V.result) (ep:Ep.local) :
  Lemma (requires RS.held g rd ep /\ anchored p x ep)
    (ensures schedule_of ep == Some (g.alg,g.ks) /\ Some? ep.conn.cs_model.model_handshake.hs_keys.ks_shared_secret) =
  let W.Received sh raw _ _ = x.W.progress in
  eliminate exists (c0:Ep.local). U.aligned p x c0 /\ Derive.selected c0 /\ HS.fixed c0.conn.cs_model ep.conn.cs_model
  with (
    let h = ep.conn.cs_model.model_handshake in
    Lem.lemma_consistent_client_handshake_traffic_slot_shared_secret ep.conn;
    RK.checkpoint c0.conn.cs_model ep.conn.cs_model;
    let Some sh' = h.hs_keys.ks_shared_secret in
    Atlas.KeySchedule.Reachable.server_handshake_material ep.conn sh' raw (Some?.v h.hs_keys.ks_server_handshake_traffic))

// At installation the reader holds the installed reader state for the
// session's own handshake traffic secrets.
let local_core (p:U.profile) (s:stage) (ep:Ep.local) : prop = match s with
  | Offering v -> U.aligned p v.Turn.cursor ep
  | Keyed _ raw pc _ -> keyed p.cfg raw pc ep
  | Reading _ raw rd _ trail -> reading p.cfg raw ep /\
    (Nil? trail ==> (exists (g:J.reading). g.profile == p /\ RS.held g rd ep))

let local_agrees (p:U.profile) (s:stage) (ep:Ep.local) : prop =
  local_core p s ep /\ anchoring p (anchor s) ep

// For every executable tool set, the trail replayed with the session's
// handshake traffic secret gives its reader state and pending input, until
// the first drive the simulator does not cover.
let followed (g:J.reading) (a:option (PA.post & B.bytes)) (c:N.cell Ep.local) : prop =
  match a with | None -> True | Some (ps,qq) -> PA.held Bound.limit g.alg g.kc ps c.local /\ c.pending == qq

let simulated (p:U.profile) (s:stage) (c:N.cell Ep.local) : prop = match s with
  | Reading _ _ rd q0 trail -> forall (t:RS.tools). exists (g:J.reading). g.profile == p /\
    schedule_of c.local == Some (g.alg,g.ks) /\
    (match sim t p g.alg g.ks rd q0 trail with | None -> True | Some (r,qq) -> RS.held g r c.local /\ c.pending == qq) /\
    followed g (after t p g.alg g.ks rd q0 trail) c /\ whole t p g.alg g.ks rd q0 trail
  | _ -> True

let agrees (p:U.profile) (s:option stage) (slot:option (N.cell Ep.local)) : prop =
  match s with | None -> True | Some s -> match slot with | None -> False | Some c ->
    c.side == N.Client /\ c.live /\ CP.domain N.Client c.local /\ local_agrees p s c.local /\
    (pinned s ==> c.pending == pending_of s) /\ simulated p s c

let tracks (p:U.profile) (id:N.sid) (start:nat) (seed:option stage) (w:N.world Ep.local) : prop =
  start <= FStar.List.Tot.length w.public_log /\ agrees p (replay p id start seed w.public_log) (w.at id)

// Projection to the offer stage.

let lower (s:option stage) : option Turn.image = match s with | Some (Offering v) -> Some v | _ -> None
let lift (s:option Turn.image) : option stage = match s with | Some v -> Some (Offering v) | None -> None

private let received_none (p:U.profile) (v:Turn.image) (offered cap:nat) :
  Lemma (requires W.Received? v.Turn.cursor.W.progress) (ensures Turn.advance p v offered cap == None) = ()

let update_lower (p:U.profile) (id:N.sid) (old:option stage) (a:N.action) (r:N.reply) :
  Lemma (lower (update p id old a r) == Turn.update p id (lower old) a r) =
  match old with | None -> () | Some (Keyed _ _ _ _) | Some (Reading _ _ _ _ _) -> () | Some (Offering v) ->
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
  match replay p id start (lift seed) w.public_log with
  | None | Some (Keyed _ _ _ _) | Some (Reading _ _ _ _ _) | Some (Offering _) -> ()

let tracks_raise (p:U.profile) (id:N.sid) (start:nat) (seed:option Turn.image) (w:N.world Ep.local) :
  Lemma (requires Turn.tracks p id start seed w /\ FStar.List.Tot.length w.public_log == start /\
      (match w.at id with | Some c -> CP.domain c.side c.local | None -> True))
    (ensures tracks p id start (lift seed) w) =
  match seed with | None | Some _ -> ()

// Kernel law.

let input (s:stage) (offered:nat) = B.take (min offered (B.length (pending_of s))) (pending_of s)

// The successor stage of `advance` carries the anchor of the source.
let advance_anchor (p:U.profile) (s:stage) (offered cap:nat) :
  Lemma (match advance p s offered cap with | None -> True | Some (_,next) -> anchor next == anchor_after s) =
  match s with
  | Keyed x raw (Ph.Keys phase ticks physical ahead) q ->
    (match Ph.key_next p.cfg raw phase ticks physical ahead with | Ph.Installed _,_ | _ -> ())
  | Offering v -> if ODH.deriving v.Turn.cursor then (match derived v with | None | Some _ -> ())
    else (match Turn.advance p v offered cap with | None | Some _ -> ())
  | _ -> ()

let core_at (#side:N.role) (#av #cap:nat) (p:U.profile) (s:stage) (offered:nat)
  (q:N.quantum Ep.local side av cap) : prop =
  match reads s with
  | Some raw -> q.outcome == N.Running ==> reading p.cfg raw q.local'
  | None ->
  match advance p s offered cap with | None -> True | Some (r,next) ->
    (av == min offered (B.length (pending_of s)) /\ r == N.Output q.emitted q.outcome /\ q.outcome == N.Running) ==>
      (local_core p next q.local' /\ pending_of next == B.drop q.consumed (pending_of s))

let predicted_at (#side:N.role) (#av #cap:nat) (p:U.profile) (s:stage) (offered:nat)
  (q:N.quantum Ep.local side av cap) : prop =
  anchoring p (anchor_after s) q.local' /\ core_at #side #av #cap p s offered q

let predicted (#av #cap:nat) (p:U.profile) (s:stage) (offered:nat) (q:N.quantum Ep.local N.Client av cap) : prop =
  predicted_at #N.Client #av #cap p s offered q

// Reads are predicted for every input: the consumed bytes are not public.
let law (p:U.profile) (k:N.kernel Ep.local) : prop =
  forall (s:stage) (ep:Ep.local) (h:N.rng_history) (offered cap:nat) (work:pos) (bs:B.bytes).
    local_agrees p s ep /\ CP.domain N.Client ep /\ (pinned s ==> bs == input s offered) ==>
      D.supported (k.drive N.Client ep h bs cap work) (predicted #(B.length bs) #cap p s offered)

// Protected reads the simulator covers are deterministic and exact.
let read_exact (p:U.profile) (k:N.kernel Ep.local) (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local)
  (q:B.bytes) (offered:nat) (h:N.rng_history) (cap:nat) (work:pos) : prop =
  (g.profile == p /\ RS.held g rd ep /\ Some? (RS.step t p g.alg g.ks rd q offered)) ==>
    (let Some (status,rd',q') = RS.step t p g.alg g.ks rd q offered in
      exists (x:N.quantum Ep.local N.Client (B.length (RS.input q offered)) cap).
      k.drive N.Client ep h (RS.input q offered) cap work == D.Return x /\
      x.emitted == B.empty /\ x.draws == [] /\ x.attempts == [] /\ x.milestones == [] /\
      x.outcome == status /\ B.drop x.consumed q == q' /\ (status == N.Running ==> RS.held g rd' x.local'))

// Local checks the simulator covers are deterministic, read nothing and emit
// nothing, for every input.
let local_exact (p:U.profile) (k:N.kernel Ep.local) (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local)
  (h:N.rng_history) (bs:B.bytes) (cap:nat) (work:pos) : prop =
  (g.profile == p /\ RS.held g rd ep /\ Some? (RL.post t p rd)) ==>
    (exists (x:N.quantum Ep.local N.Client (B.length bs) cap).
      k.drive N.Client ep h bs cap work == D.Return x /\
      x.emitted == B.empty /\ x.draws == [] /\ x.attempts == [] /\ x.milestones == [] /\ x.consumed == 0 /\
      (x.outcome == N.Running ==> RS.held g (Some?.v (RL.post t p rd)) x.local'))

// The accepting drain of a client whose writer is still at the handshake
// epoch enters the post-accept phase machine.
let accept_exact (p:U.profile) (k:N.kernel Ep.local) (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local)
  (h:N.rng_history) (bs:B.bytes) (cap:nat) (work:pos) : prop =
  (g.profile == p /\ RS.held g rd ep /\ WS.good ep.conn.cs_model /\ Some? (PA.accept_post t p g.alg g.ks rd)) ==>
    (exists (x:N.quantum Ep.local N.Client (B.length bs) cap).
      k.drive N.Client ep h bs cap work == D.Return x /\
      x.emitted == B.empty /\ x.consumed == 0 /\ x.draws == [] /\ x.attempts == [] /\ x.outcome == N.Running /\
      PA.held Bound.limit g.alg g.kc (Some?.v (PA.accept_post t p g.alg g.ks rd)) x.local')

// The accepting network read of a client whose writer is still at the
// handshake epoch enters the post-accept phase machine.
let net_exact (p:U.profile) (k:N.kernel Ep.local) (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local)
  (q:B.bytes) (offered:nat) (h:N.rng_history) (cap:nat) (work:pos) : prop =
  (g.profile == p /\ RS.held g rd ep /\ WS.good ep.conn.cs_model /\ Some? (PA.accept_net t p g.alg g.ks rd q offered)) ==>
    (let Some (ps,q') = PA.accept_net t p g.alg g.ks rd q offered in
      exists (x:N.quantum Ep.local N.Client (B.length (RS.input q offered)) cap).
      k.drive N.Client ep h (RS.input q offered) cap work == D.Return x /\
      x.emitted == B.empty /\ x.draws == [] /\ x.attempts == [] /\ x.outcome == N.Running /\
      x.consumed <= B.length q /\ B.drop x.consumed q == q' /\
      PA.held Bound.limit g.alg g.kc ps x.local')

// A verifying drain's outcome is the predicted public status.
let finish_exact (p:U.profile) (k:N.kernel Ep.local) (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local)
  (h:N.rng_history) (bs:B.bytes) (cap:nat) (work:pos) : prop =
  (g.profile == p /\ RS.held g rd ep /\ Some? (RS.finish t p g.alg g.ks rd)) ==>
    (exists (x:N.quantum Ep.local N.Client (B.length bs) cap).
      k.drive N.Client ep h bs cap work == D.Return x /\ x.outcome == fst (Some?.v (RS.finish t p g.alg g.ks rd)))

// So is a verifying network read's.
let wait_exact (p:U.profile) (k:N.kernel Ep.local) (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local)
  (q:B.bytes) (offered:nat) (h:N.rng_history) (cap:nat) (work:pos) : prop =
  (g.profile == p /\ RS.held g rd ep /\ Some? (RW.finish t p g.alg g.ks rd q offered)) ==>
    (let Some (status,_,_,_) = RW.finish t p g.alg g.ks rd q offered in
      exists (x:N.quantum Ep.local N.Client (B.length (RS.input q offered)) cap).
      k.drive N.Client ep h (RS.input q offered) cap work == D.Return x /\ x.outcome == status)

let post_exact (k:N.kernel Ep.local) (alg:Cr.aead_alg) (kc:Cr.secret) (ps:PA.post) (ep:Ep.local)
  (h:N.rng_history) (bs:B.bytes) (cap:nat) (work:pos) : prop =
  (PA.held Bound.limit alg kc ps ep /\ ep.conn.cs_model.model_config.config_role == CS.ClientEndpoint) ==>
    D.supported (k.drive N.Client ep h bs cap work) (PA.moved #(B.length bs) #cap Bound.limit alg kc ps)

let reads_law (p:U.profile) (k:N.kernel Ep.local) : prop =
  (forall (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local) (h:N.rng_history) (bs:B.bytes)
    (cap:nat) (work:pos). accept_exact p k t g rd ep h bs cap work) /\
  (forall (alg:Cr.aead_alg) (kc:Cr.secret) (ps:PA.post) (ep:Ep.local) (h:N.rng_history) (bs:B.bytes)
    (cap:nat) (work:pos). post_exact k alg kc ps ep h bs cap work) /\
  (forall (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local) (q:B.bytes) (offered:nat)
    (h:N.rng_history) (cap:nat) (work:pos). read_exact p k t g rd ep q offered h cap work) /\
  (forall (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local) (h:N.rng_history) (bs:B.bytes)
    (cap:nat) (work:pos). local_exact p k t g rd ep h bs cap work) /\
  (forall (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local) (q:B.bytes) (offered:nat)
    (h:N.rng_history) (cap:nat) (work:pos). net_exact p k t g rd ep q offered h cap work) /\
  (forall (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local) (h:N.rng_history) (bs:B.bytes)
    (cap:nat) (work:pos). finish_exact p k t g rd ep h bs cap work) /\
  (forall (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local) (q:B.bytes) (offered:nat)
    (h:N.rng_history) (cap:nat) (work:pos). wait_exact p k t g rd ep q offered h cap work)

private let take_length (bs:B.bytes) (n:nat{n <= B.length bs}) : Lemma (B.length (B.take n bs) == n) = ()

private let offer_case (p:U.profile) (k:N.kernel Ep.local{U.dispatch p k}) (v:Turn.image{not (ODH.deriving v.Turn.cursor)})
  (ep:Ep.local{U.aligned p v.Turn.cursor ep}) (h:N.rng_history) (offered cap:nat) (work:pos) :
  Lemma (D.supported (k.drive N.Client ep h (input (Offering v) offered) cap work) (core_at #N.Client #_ #cap p (Offering v) offered)) =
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
    D.supported_all (k.drive N.Client ep h bs cap work) (core_at #N.Client #_ #cap p (Offering v) offered)

private let derive_case (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ X.realizes f.x})
  (name:TLS13.Types.hostname) (v:Turn.image{ODH.deriving v.Turn.cursor})
  (ep:Ep.local{U.aligned (f.profiles name) v.Turn.cursor ep}) (h:N.rng_history) (offered cap:nat) (work:pos) :
  Lemma (D.supported ((End.kernel keys bs f clock tail ()).drive N.Client ep h (input (Offering v) offered) cap work)
    (core_at #N.Client #_ #cap (f.profiles name) (Offering v) offered)) =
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
    assert (origin.cs_model.model_config == p.cfg);
    assert (keyed p.cfg raw pc q.local');
    assert (reads (Offering v) == None);
    assert (local_core p (Keyed x raw pc (B.drop 0 v.Turn.pending)) q.local')

// Entering the read phase at the session's own handshake traffic secrets.
private let install_entry (p:U.profile) (x:W.local) (raw:B.bytes) (origin:CS.connection_state{Prefix.pending origin})
  (ticks:pos) (physical:B.bytes) (ahead:V.pending) (q0:B.bytes) (ep:Ep.local) :
  Lemma (requires SZ.fits ticks /\ origin.cs_model.model_config == p.cfg /\ Exact.projection p.cfg raw origin /\
      Exact.next p.cfg raw origin (Ph.Installed (Ph.installed p.cfg raw (Atlas.KeySchedule.ActiveClientClock.Read ticks) physical ahead)) ep N.Running)
    (ensures local_core p (Reading x raw (Ph.installed p.cfg raw (Atlas.KeySchedule.ActiveClientClock.Read ticks) physical ahead) q0 []) ep) =
  let rd = Ph.installed p.cfg raw (Atlas.KeySchedule.ActiveClientClock.Read ticks) physical ahead in
  J.probed_at p raw origin ticks physical ahead ep;
  WS.entry p.cfg raw origin rd ep N.Running;
  Lem.lemma_consistent_client_handshake_traffic_slot_shared_secret ep.conn;
  Prefix.state_frame origin 2; Prefix.phase_control origin 2;
  introduce exists (o:CS.connection_state{Prefix.pending o}).
    Exact.projection p.cfg raw o /\ HS.fixed (Prefix.state o 2).cs_model ep.conn.cs_model
  with origin and ();
  introduce exists (g:J.reading). g.profile == p /\ RS.held g rd ep with (J.origin_reading p origin) and ()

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
      HS.action ep.conn (Proj.quantum Ep.project q); WS.action ep.conn (Proj.quantum Ep.project q);
      eliminate exists (origin:CS.connection_state{Prefix.pending origin}).
        Exact.projection p.cfg raw origin /\ HS.fixed (Prefix.state origin 2).cs_model ep.conn.cs_model
      with (HS.fixed_trans (Prefix.state origin 2).cs_model ep.conn.cs_model q.local'.conn.cs_model;
        introduce exists (o:CS.connection_state{Prefix.pending o}).
          Exact.projection p.cfg raw o /\ HS.fixed (Prefix.state o 2).cs_model q.local'.conn.cs_model
        with origin and ())) in
  FStar.Classical.forall_intro one;
  D.supported_mono d (fun q -> CP.domain N.Client q.local' /\
    Check.spec N.Client (Ep.project ep) h bs cap work (Proj.quantum Ep.project q)) (fun q -> reading p.cfg raw q.local')

let same_schedule (ep:Ep.local) (#side:N.role) (#av #cap:nat) (q:N.quantum Ep.local side av cap) : prop =
  schedule_of q.local' == schedule_of ep

// Every admitted drive keeps the committed handshake key.
let kept (p:U.profile) (k:N.kernel Ep.local{Guard.implements CP.domain k Ep.project Check.spec})
  (raw:B.bytes) (ep:Ep.local{reading p.cfg raw ep /\ CP.domain N.Client ep}) (h:N.rng_history) (bs:B.bytes) (cap work:nat) :
  Lemma (D.supported (k.drive N.Client ep h bs cap work) (same_schedule ep)) =
  Guard.at CP.domain Ep.project Check.spec k N.Client ep h bs cap work;
  let d = k.drive N.Client ep h bs cap work in
  let one (q:N.quantum Ep.local N.Client (B.length bs) cap) : Lemma
    (CP.domain N.Client q.local' /\ Check.spec N.Client (Ep.project ep) h bs cap work (Proj.quantum Ep.project q) ==>
      schedule_of q.local' == schedule_of ep) =
    if CP.domain N.Client q.local' /\ Check.spec N.Client (Ep.project ep) h bs cap work (Proj.quantum Ep.project q) then (
      HS.action ep.conn (Proj.quantum Ep.project q);
      schedule_fixed ep.conn.cs_model q.local'.conn.cs_model) in
  FStar.Classical.forall_intro one;
  D.supported_mono d (fun q -> CP.domain N.Client q.local' /\
    Check.spec N.Client (Ep.project ep) h bs cap work (Proj.quantum Ep.project q)) (same_schedule ep)

// The anchor persists across every admitted drive.
let persist (p:U.profile) (k:N.kernel Ep.local{Guard.implements CP.domain k Ep.project Check.spec})
  (a:option W.local) (ep:Ep.local{anchoring p a ep /\ CP.domain N.Client ep}) (h:N.rng_history) (bs:B.bytes) (cap work:nat) :
  Lemma (D.supported (k.drive N.Client ep h bs cap work) (fun q -> anchoring p a q.local')) =
  let d = k.drive N.Client ep h bs cap work in
  match a with
  | None -> D.supported_all d (fun q -> anchoring p a q.local')
  | Some x ->
  Guard.at CP.domain Ep.project Check.spec k N.Client ep h bs cap work;
  let one (q:N.quantum Ep.local N.Client (B.length bs) cap) : Lemma
    (CP.domain N.Client q.local' /\ Check.spec N.Client (Ep.project ep) h bs cap work (Proj.quantum Ep.project q) ==>
      anchoring p a q.local') =
    if CP.domain N.Client q.local' /\ Check.spec N.Client (Ep.project ep) h bs cap work (Proj.quantum Ep.project q) then (
      HS.action ep.conn (Proj.quantum Ep.project q);
      eliminate exists (c0:Ep.local). U.aligned p x c0 /\ Derive.selected c0 /\ HS.fixed c0.conn.cs_model ep.conn.cs_model
      with (HS.fixed_trans c0.conn.cs_model ep.conn.cs_model q.local'.conn.cs_model;
        introduce exists (c1:Ep.local). U.aligned p x c1 /\ Derive.selected c1 /\ HS.fixed c1.conn.cs_model q.local'.conn.cs_model
        with c0 and ())) in
  FStar.Classical.forall_intro one;
  D.supported_mono d (fun q -> CP.domain N.Client q.local' /\
    Check.spec N.Client (Ep.project ep) h bs cap work (Proj.quantum Ep.project q)) (fun q -> anchoring p a q.local')

// The DH-step state is its own anchor.
let anchor_now (p:U.profile) (s:stage) (ep:Ep.local) :
  Lemma (requires local_agrees p s ep) (ensures anchoring p (anchor_after s) ep) =
  match s with
  | Offering v -> if ODH.deriving v.Turn.cursor then (
      let x = v.Turn.cursor in
      ODH.selected p x ep;
      introduce exists (c0:Ep.local). U.aligned p x c0 /\ Derive.selected c0 /\ HS.fixed c0.conn.cs_model ep.conn.cs_model
      with ep and ())
  | _ -> ()

private let room (origin:CS.connection_state{Prefix.pending origin}) (phase:Ph.phase) (ticks:pos)
  (physical:B.bytes) (ahead:Atlas.KeySchedule.ActivePairReaderState.pending)
  (ep:Ep.local{Exact.aligned origin phase ticks physical ahead ep}) :
  Lemma (not (Start.select ep) /\ B.length origin.cs_model.model_handshake.hs_transcript <= Bound.limit) =
  let i = match phase with | Ph.DrainKeys i | Ph.Install i -> i | Ph.Probe -> 2 | Ph.Derive -> false_elim () in
  Prefix.state_frame origin i; Prefix.phase_control origin i; Room.room ep.conn

private let keys_case (#pub:N.public_setup) (#time:SZ.t) (#n:nat{Bound.limit <= n}) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ X.realizes f.x})
  (p:U.profile) (x:W.local) (raw:B.bytes) (phase:Ph.phase) (ticks:pos) (physical:B.bytes)
  (ahead:Atlas.KeySchedule.ActivePairReaderState.pending) (pnd:B.bytes)
  (ep:Ep.local{keyed p.cfg raw (Ph.Keys phase ticks physical ahead) ep}) (h:N.rng_history) (offered cap:nat) (work:pos) :
  Lemma (D.supported ((End.kernel keys bs f clock tail ()).drive N.Client ep h
      (input (Keyed x raw (Ph.Keys phase ticks physical ahead) pnd) offered) cap work)
    (core_at #N.Client #_ #cap p (Keyed x raw (Ph.Keys phase ticks physical ahead) pnd) offered)) =
  let s = Keyed x raw (Ph.Keys phase ticks physical ahead) pnd in
  let av = min offered (B.length pnd) in let bs' = input s offered in
  take_length pnd av;
  eliminate exists (origin:CS.connection_state{Prefix.pending origin}).
    Some? origin.cs_model.model_handshake.hs_start /\ origin.cs_model.model_config == p.cfg /\
    Exact.projection p.cfg raw origin /\ Exact.next p.cfg raw origin (Ph.Keys phase ticks physical ahead) ep N.Running
  with (
    room origin phase ticks physical ahead ep;
    let p' = f.profiles ep.conn.cs_model.model_config.config_server_name in
    End.client keys bs f clock tail () ep h bs' cap work;
    Setup.installed p' f.hello f.x f.protected.installs (End.checks f tail) p.cfg raw origin phase ticks ep
      h bs' cap work [] B.empty;
    let q = Exact.run p.cfg raw origin phase ticks ep.physical ep.ahead ep [] B.empty av cap in
    let pc,status = Ph.key_next p.cfg raw phase ticks physical ahead in
    match phase with
    | Ph.Probe -> if q.outcome = N.Running then install_entry p x raw origin ticks physical ahead (B.drop 0 pnd) q.local'
    | _ -> if q.outcome = N.Running then assert (keyed p.cfg raw pc q.local'))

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
    Some? origin.cs_model.model_handshake.hs_start /\ origin.cs_model.model_config == p.cfg /\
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
    with (
    let d = k.drive N.Client ep h bs' cap work in
    let core = core_at #N.Client #(B.length bs') #cap p s offered in
    (match s with
    | Reading _ raw _ _ _ ->
      keep p k raw ep h bs' cap work;
      D.supported_mono d (fun q -> reading p.cfg raw q.local') core
    | Offering v -> if ODH.deriving v.Turn.cursor then derive_case keys bs f clock tail () name v ep h offered cap work
      else offer_case p k v ep h offered cap work
    | Keyed x raw (Ph.Keys phase ticks physical ahead) pnd ->
      keys_case keys bs f clock tail () p x raw phase ticks physical ahead pnd ep h offered cap work
    | Keyed _ _ _ _ -> D.supported_all d core);
    anchor_now p s ep;
    persist p k (anchor_after s) ep h bs' cap work;
    D.supported_conj d (fun q -> anchoring p (anchor_after s) q.local') core;
    D.supported_mono d (fun q -> anchoring p (anchor_after s) q.local' /\ core q)
      (predicted #(B.length bs') #cap p s offered)) in
  introduce forall (s:stage) (ep:Ep.local) (h:N.rng_history) (offered cap:nat) (work:pos) (bs':B.bytes).
      local_agrees p s ep /\ CP.domain N.Client ep /\ (pinned s ==> bs' == input s offered) ==>
      D.supported (k.drive N.Client ep h bs' cap work) (predicted #(B.length bs') #cap p s offered)
  with one s ep h offered cap work bs'

// The exact protected-read law of the classical kernel.
let reader_kernel (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit{Cert.wire_bound <= f.leaf_bound /\ RL.host_bound <= f.names /\ None? f.read_budget})
  (clock:SZ.t) (tail:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid}) (name:TLS13.Types.hostname) :
  Lemma (reads_law (f.profiles name) (End.kernel keys bs f clock tail ())) =
  let p = f.profiles name in let k = End.kernel keys bs f clock tail () in
  let acc (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local) (h:N.rng_history) (bs':B.bytes)
    (cap:nat) (work:pos) : Lemma (accept_exact p k t g rd ep h bs' cap work) =
    introduce (g.profile == p /\ RS.held g rd ep /\ WS.good ep.conn.cs_model /\ Some? (PA.accept_post t p g.alg g.ks rd)) ==>
      (exists (x:N.quantum Ep.local N.Client (B.length bs') cap).
        k.drive N.Client ep h bs' cap work == D.Return x /\
        x.emitted == B.empty /\ x.consumed == 0 /\ x.draws == [] /\ x.attempts == [] /\ x.outcome == N.Running /\
        PA.held Bound.limit g.alg g.kc (Some?.v (PA.accept_post t p g.alg g.ks rd)) x.local')
    with (
      assert (ep.conn.cs_model.model_config.config_server_name == name);
      PA.entry keys bs f clock tail () t g rd ep h bs' cap work) in
  FStar.Classical.forall_intro_4 (fun t g rd ep -> FStar.Classical.forall_intro_4 (acc t g rd ep));
  let post (alg:Cr.aead_alg) (kc:Cr.secret) (ps:PA.post) (ep:Ep.local) (h:N.rng_history) (bs':B.bytes)
    (cap:nat) (work:pos) : Lemma (post_exact k alg kc ps ep h bs' cap work) =
    introduce (PA.held Bound.limit alg kc ps ep /\ ep.conn.cs_model.model_config.config_role == CS.ClientEndpoint) ==>
      D.supported (k.drive N.Client ep h bs' cap work) (PA.moved #(B.length bs') #cap Bound.limit alg kc ps)
    with PA.advance keys bs f clock tail () alg kc ps ep h bs' cap work in
  FStar.Classical.forall_intro_4 (fun alg kc ps ep -> FStar.Classical.forall_intro_4 (post alg kc ps ep));
  let one (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local) (q:B.bytes) (offered:nat)
    (h:N.rng_history) (cap:nat) (work:pos) : Lemma (read_exact p k t g rd ep q offered h cap work) =
    introduce (g.profile == p /\ RS.held g rd ep /\ Some? (RS.step t p g.alg g.ks rd q offered)) ==>
      (let Some (status,rd',q') = RS.step t p g.alg g.ks rd q offered in
      exists (x:N.quantum Ep.local N.Client (B.length (RS.input q offered)) cap).
      k.drive N.Client ep h (RS.input q offered) cap work == D.Return x /\
      x.emitted == B.empty /\ x.draws == [] /\ x.attempts == [] /\ x.milestones == [] /\
      x.outcome == status /\ B.drop x.consumed q == q' /\ (status == N.Running ==> RS.held g rd' x.local'))
    with (
      assert (ep.conn.cs_model.model_config.config_server_name == name);
      RS.exact keys bs f clock tail () t g rd ep q offered h cap work) in
  introduce forall (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local) (q:B.bytes) (offered:nat)
    (h:N.rng_history) (cap:nat) (work:pos). read_exact p k t g rd ep q offered h cap work
  with one t g rd ep q offered h cap work
  ;
  let two (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local) (h:N.rng_history) (bs':B.bytes)
    (cap:nat) (work:pos) : Lemma (local_exact p k t g rd ep h bs' cap work) =
    introduce (g.profile == p /\ RS.held g rd ep /\ Some? (RL.post t p rd)) ==>
      (exists (x:N.quantum Ep.local N.Client (B.length bs') cap).
        k.drive N.Client ep h bs' cap work == D.Return x /\
        x.emitted == B.empty /\ x.draws == [] /\ x.attempts == [] /\ x.milestones == [] /\ x.consumed == 0 /\
        (x.outcome == N.Running ==> RS.held g (Some?.v (RL.post t p rd)) x.local'))
    with (
      assert (ep.conn.cs_model.model_config.config_server_name == name);
      RL.exact keys bs f clock tail () t g rd ep h bs' cap work) in
  introduce forall (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local) (h:N.rng_history) (bs':B.bytes)
    (cap:nat) (work:pos). local_exact p k t g rd ep h bs' cap work
  with two t g rd ep h bs' cap work;
  let three (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local) (q:B.bytes) (offered:nat)
    (h:N.rng_history) (cap:nat) (work:pos) : Lemma (net_exact p k t g rd ep q offered h cap work) =
    introduce (g.profile == p /\ RS.held g rd ep /\ WS.good ep.conn.cs_model /\ Some? (PA.accept_net t p g.alg g.ks rd q offered)) ==>
      (let Some (ps,q') = PA.accept_net t p g.alg g.ks rd q offered in
        exists (x:N.quantum Ep.local N.Client (B.length (RS.input q offered)) cap).
        k.drive N.Client ep h (RS.input q offered) cap work == D.Return x /\
        x.emitted == B.empty /\ x.draws == [] /\ x.attempts == [] /\ x.outcome == N.Running /\
        x.consumed <= B.length q /\ B.drop x.consumed q == q' /\
        PA.held Bound.limit g.alg g.kc ps x.local')
    with (
      assert (ep.conn.cs_model.model_config.config_server_name == name);
      PA.net_entry keys bs f clock tail () t g rd ep q offered h cap work) in
  introduce forall (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local) (q:B.bytes) (offered:nat)
    (h:N.rng_history) (cap:nat) (work:pos). net_exact p k t g rd ep q offered h cap work
  with three t g rd ep q offered h cap work;
  let four (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local) (h:N.rng_history) (bs':B.bytes)
    (cap:nat) (work:pos) : Lemma (finish_exact p k t g rd ep h bs' cap work) =
    introduce (g.profile == p /\ RS.held g rd ep /\ Some? (RS.finish t p g.alg g.ks rd)) ==>
      (exists (x:N.quantum Ep.local N.Client (B.length bs') cap).
        k.drive N.Client ep h bs' cap work == D.Return x /\ x.outcome == fst (Some?.v (RS.finish t p g.alg g.ks rd)))
    with (
      assert (ep.conn.cs_model.model_config.config_server_name == name);
      RS.finished keys bs f clock tail () t g rd ep h bs' cap work) in
  introduce forall (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local) (h:N.rng_history) (bs':B.bytes)
    (cap:nat) (work:pos). finish_exact p k t g rd ep h bs' cap work
  with four t g rd ep h bs' cap work;
  let five (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local) (q:B.bytes) (offered:nat)
    (h:N.rng_history) (cap:nat) (work:pos) : Lemma (wait_exact p k t g rd ep q offered h cap work) =
    introduce (g.profile == p /\ RS.held g rd ep /\ Some? (RW.finish t p g.alg g.ks rd q offered)) ==>
      (let Some (status,_,_,_) = RW.finish t p g.alg g.ks rd q offered in
        exists (x:N.quantum Ep.local N.Client (B.length (RS.input q offered)) cap).
        k.drive N.Client ep h (RS.input q offered) cap work == D.Return x /\ x.outcome == status)
    with (
      assert (ep.conn.cs_model.model_config.config_server_name == name);
      RW.finished keys bs f clock tail () t g rd ep q offered h cap work) in
  introduce forall (t:RS.tools) (g:J.reading) (rd:V.result) (ep:Ep.local) (q:B.bytes) (offered:nat)
    (h:N.rng_history) (cap:nat) (work:pos). wait_exact p k t g rd ep q offered h cap work
  with five t g rd ep q offered h cap work

// Scheduler rounds, for every action including other sessions' turns.

private let rec supported_forall (#a #b:Type0) (d:D.dist a) (p:b -> a -> prop) :
  Lemma (requires forall (t:b). D.supported d (p t)) (ensures D.supported d (fun x -> forall (t:b). p t x)) (decreases d) =
  match d with
  | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> supported_forall l p; supported_forall r p

// The tracked cell after a protected read the simulator replays.
let read_part (#side:N.role) (#av #cap:nat) (p:U.profile) (g:J.reading) (rd:V.result) (q0:B.bytes) (trail:list event)
  (offered:nat) (pending:B.bytes) (t:RS.tools) (q:N.quantum Ep.local side av cap) : prop =
  let tr = Drove offered (N.Output q.emitted q.outcome)::trail in
  (match sim t p g.alg g.ks rd q0 tr with
   | None -> True
   | Some (r,qq) -> q.outcome == N.Running ==> RS.held g r q.local' /\ q.consumed <= B.length pending /\ B.drop q.consumed pending == qq) /\
  (match after t p g.alg g.ks rd q0 tr with
   | None -> True
   | Some (ps,qq) -> q.outcome == N.Running ==> PA.held Bound.limit g.alg g.kc ps q.local' /\ q.consumed <= B.length pending /\ B.drop q.consumed pending == qq) /\
  (q.outcome == N.Running ==> whole t p g.alg g.ks rd q0 tr)

let read_post (#side:N.role) (#av #cap:nat) (p:U.profile) (rd:V.result) (q0:B.bytes) (trail:list event)
  (offered:nat) (pending:B.bytes) (key:option (Cr.aead_alg & Cr.secret)) (t:RS.tools) (q:N.quantum Ep.local side av cap) : prop =
  exists (g:J.reading). g.profile == p /\ key == Some (g.alg,g.ks) /\ read_part #side #av #cap p g rd q0 trail offered pending t q

#push-options "--z3rlimit 80"
private let read_one (p:U.profile) (k:N.kernel Ep.local{reads_law p k}) (x:W.local) (raw:B.bytes) (rd:V.result)
  (q0:B.bytes) (trail:list event) (c:N.cell Ep.local{c.side == N.Client /\ simulated p (Reading x raw rd q0 trail) c /\ reading p.cfg raw c.local})
  (h:N.rng_history) (offered cap:nat) (work:pos) (t:RS.tools) :
  Lemma (let bs = B.take (min offered (B.length c.pending)) c.pending in
    D.supported (k.drive N.Client c.local h bs cap work) (read_post #N.Client #(B.length bs) #cap p rd q0 trail offered c.pending (schedule_of c.local) t)) =
  let bs = B.take (min offered (B.length c.pending)) c.pending in
  let d = k.drive N.Client c.local h bs cap work in
  let key = schedule_of c.local in
  let post = read_post #N.Client #(B.length bs) #cap p rd q0 trail offered c.pending key t in
  eliminate exists (g:J.reading). g.profile == p /\ key == Some (g.alg,g.ks) /\
    (match sim t p g.alg g.ks rd q0 trail with | None -> True | Some (r,qq) -> RS.held g r c.local /\ c.pending == qq) /\
    followed g (after t p g.alg g.ks rd q0 trail) c /\ whole t p g.alg g.ks rd q0 trail
  with (
    let part = read_part #N.Client #(B.length bs) #cap p g rd q0 trail offered c.pending t in
    let witness (q:N.quantum Ep.local N.Client (B.length bs) cap) : Lemma (requires part q) (ensures post q) =
      introduce exists (g':J.reading). g'.profile == p /\ key == Some (g'.alg,g'.ks) /\
        read_part #N.Client #(B.length bs) #cap p g' rd q0 trail offered c.pending t q
      with g and () in
    FStar.Classical.forall_intro (FStar.Classical.move_requires witness);
    after_sim t p g.alg g.ks rd q0 trail;
    match after t p g.alg g.ks rd q0 trail with
    | Some (ps,qq) ->
      assert (post_exact k g.alg g.kc ps c.local h bs cap work);
      let moved = PA.moved #(B.length bs) #cap Bound.limit g.alg g.kc ps in
      assert (D.supported d moved);
      let each (q:N.quantum Ep.local N.Client (B.length bs) cap) : Lemma (requires moved q) (ensures part q) = () in
      FStar.Classical.forall_intro (FStar.Classical.move_requires each);
      D.supported_mono d moved post
    | None ->
    match sim t p g.alg g.ks rd q0 trail with
    | None -> D.supported_all d post
    | Some (r,qq) ->
      match RS.step t p g.alg g.ks r qq offered with
      | None ->
        (match RL.post t p r with
         | None ->
           (match PA.accept_post t p g.alg g.ks r with
            | None ->
              (match PA.accept_net t p g.alg g.ks r qq offered with
               | None ->
                 (match RS.finish t p g.alg g.ks r, RW.finish t p g.alg g.ks r qq offered with
                  | Some (st,_),_ ->
                    (if st = N.Running then finish_running t p g.alg g.ks r);
                    assert (finish_exact p k t g r c.local h bs cap work);
                    eliminate exists (y:N.quantum Ep.local N.Client (B.length bs) cap).
                      k.drive N.Client c.local h bs cap work == D.Return y /\ y.outcome == st
                    with assert (part y)
                  | None,Some (st,_,_,_) ->
                    (if st = N.Running then wait_running t p g.alg g.ks r qq offered);
                    assert (bs == RS.input qq offered);
                    assert (wait_exact p k t g r c.local qq offered h cap work);
                    eliminate exists (y:N.quantum Ep.local N.Client (B.length (RS.input qq offered)) cap).
                      k.drive N.Client c.local h (RS.input qq offered) cap work == D.Return y /\ y.outcome == st
                    with assert (part y)
                  | None,None ->
                    assert (uncovered t p g.alg g.ks r qq offered);
                    assert (~(covering p));
                    D.supported_all d post)
               | Some (ps,q') ->
                 assert (bs == RS.input qq offered);
                 assert (net_exact p k t g r c.local qq offered h cap work);
                 eliminate exists (y:N.quantum Ep.local N.Client (B.length (RS.input qq offered)) cap).
                   k.drive N.Client c.local h (RS.input qq offered) cap work == D.Return y /\
                   y.emitted == B.empty /\ y.draws == [] /\ y.attempts == [] /\ y.outcome == N.Running /\
                   y.consumed <= B.length qq /\ B.drop y.consumed qq == q' /\
                   PA.held Bound.limit g.alg g.kc ps y.local'
                 with assert (part y))
            | Some ps ->
              assert (accept_exact p k t g r c.local h bs cap work);
              eliminate exists (y:N.quantum Ep.local N.Client (B.length bs) cap).
                k.drive N.Client c.local h bs cap work == D.Return y /\
                y.emitted == B.empty /\ y.consumed == 0 /\ y.draws == [] /\ y.attempts == [] /\ y.outcome == N.Running /\
                PA.held Bound.limit g.alg g.kc ps y.local'
              with assert (part y))
         | Some r' ->
           (if Some? (RS.finish t p g.alg g.ks r) then finish_post t p g.alg g.ks r);
           assert (local_exact p k t g r c.local h bs cap work);
           eliminate exists (y:N.quantum Ep.local N.Client (B.length bs) cap).
             k.drive N.Client c.local h bs cap work == D.Return y /\
             y.emitted == B.empty /\ y.draws == [] /\ y.attempts == [] /\ y.milestones == [] /\ y.consumed == 0 /\
             (y.outcome == N.Running ==> RS.held g r' y.local')
           with assert (part y))
      | Some (st,r',q') ->
        (if Some? (RS.finish t p g.alg g.ks r) then RS.finish_step t p g.alg g.ks r qq offered);
        assert (bs == RS.input qq offered);
        assert (read_exact p k t g r c.local qq offered h cap work);
        eliminate exists (y:N.quantum Ep.local N.Client (B.length (RS.input qq offered)) cap).
          k.drive N.Client c.local h (RS.input qq offered) cap work == D.Return y /\
          y.emitted == B.empty /\ y.draws == [] /\ y.attempts == [] /\ y.milestones == [] /\
          y.outcome == st /\ B.drop y.consumed qq == q' /\ (st == N.Running ==> RS.held g r' y.local')
        with assert (part y))
#pop-options

private let fed (p:U.profile) (s:stage) (c:N.cell Ep.local) (bs:B.bytes) :
  Lemma (requires simulated p s c /\ (pinned s ==> c.pending == pending_of s))
    (ensures simulated p (feed s bs) ({c with N.pending=B.append c.pending bs}) /\
      (pinned (feed s bs) ==> B.append c.pending bs == pending_of (feed s bs))) =
  match s with
  | Reading x raw rd q0 trail ->
    let c' = {c with N.pending=B.append c.pending bs} in
    introduce forall (t:RS.tools). exists (g:J.reading). g.profile == p /\ schedule_of c'.local == Some (g.alg,g.ks) /\
      (match sim t p g.alg g.ks rd q0 (Fed bs::trail) with | None -> True | Some (r,qq) -> RS.held g r c'.local /\ c'.pending == qq) /\
      followed g (after t p g.alg g.ks rd q0 (Fed bs::trail)) c' /\ whole t p g.alg g.ks rd q0 (Fed bs::trail)
    with (eliminate exists (g:J.reading). g.profile == p /\ schedule_of c.local == Some (g.alg,g.ks) /\
      (match sim t p g.alg g.ks rd q0 trail with | None -> True | Some (r,qq) -> RS.held g r c.local /\ c.pending == qq) /\
      followed g (after t p g.alg g.ks rd q0 trail) c /\ whole t p g.alg g.ks rd q0 trail
      with introduce exists (g':J.reading). g'.profile == p /\ schedule_of c'.local == Some (g'.alg,g'.ks) /\
        (match sim t p g'.alg g'.ks rd q0 (Fed bs::trail) with | None -> True | Some (r,qq) -> RS.held g' r c'.local /\ c'.pending == qq) /\
        followed g' (after t p g'.alg g'.ks rd q0 (Fed bs::trail)) c' /\ whole t p g'.alg g'.ks rd q0 (Fed bs::trail)
        with g and ())
  | _ -> ()

// At installation the simulator starts from the installed reader state.
private let entered (p:U.profile) (s:stage) (c:N.cell Ep.local) :
  Lemma (requires local_core p s c.local /\ anchoring p (anchor s) c.local /\ (pinned s ==> c.pending == pending_of s) /\
      (Reading? s ==> Nil? (Reading?.trail s)))
    (ensures simulated p s c) =
  match s with
  | Reading x raw rd q0 [] ->
    introduce forall (t:RS.tools). exists (g:J.reading). g.profile == p /\ schedule_of c.local == Some (g.alg,g.ks) /\
      (match sim t p g.alg g.ks rd q0 [] with | None -> True | Some (r,qq) -> RS.held g r c.local /\ c.pending == qq) /\
      followed g (after t p g.alg g.ks rd q0 []) c /\ whole t p g.alg g.ks rd q0 []
    with (eliminate exists (g:J.reading). g.profile == p /\ RS.held g rd c.local
      with (held_schedule p x g rd c.local;
        introduce exists (g':J.reading). g'.profile == p /\ schedule_of c.local == Some (g'.alg,g'.ks) /\
        (match sim t p g'.alg g'.ks rd q0 [] with | None -> True | Some (r,qq) -> RS.held g' r c.local /\ c.pending == qq) /\
        followed g' (after t p g'.alg g'.ks rd q0 []) c /\ whole t p g'.alg g'.ks rd q0 []
        with g and ()))
  | _ -> ()

private let read_simulated (p:U.profile) (x:W.local) (raw:B.bytes) (rd:V.result) (q0:B.bytes) (trail:list event)
  (offered:nat) (c:N.cell Ep.local) (#av #cap:nat) (q:N.quantum Ep.local c.side av cap) :
  Lemma (requires q.outcome == N.Running /\ q.consumed <= B.length c.pending /\ schedule_of q.local' == schedule_of c.local /\
      (forall (t:RS.tools). read_post #c.side #av #cap p rd q0 trail offered c.pending (schedule_of c.local) t q))
    (ensures simulated p (Reading x raw rd q0 (Drove offered (N.Output q.emitted q.outcome)::trail))
      ({c with N.local=q.local'; N.live=(q.outcome = N.Running); N.pending=B.drop q.consumed c.pending})) =
  let c' = {c with N.local=q.local'; N.live=(q.outcome = N.Running); N.pending=B.drop q.consumed c.pending} in
  let tr = Drove offered (N.Output q.emitted q.outcome)::trail in
  introduce forall (t:RS.tools). exists (g:J.reading). g.profile == p /\ schedule_of c'.local == Some (g.alg,g.ks) /\
    (match sim t p g.alg g.ks rd q0 tr with | None -> True | Some (r,qq) -> RS.held g r c'.local /\ c'.pending == qq) /\
    followed g (after t p g.alg g.ks rd q0 tr) c' /\ whole t p g.alg g.ks rd q0 tr
  with (eliminate exists (g:J.reading). g.profile == p /\ schedule_of c.local == Some (g.alg,g.ks) /\
    read_part #c.side #av #cap p g rd q0 trail offered c.pending t q
    with introduce exists (g':J.reading). g'.profile == p /\ schedule_of c'.local == Some (g'.alg,g'.ks) /\
      (match sim t p g'.alg g'.ks rd q0 tr with | None -> True | Some (r,qq) -> RS.held g' r c'.local /\ c'.pending == qq) /\
      followed g' (after t p g'.alg g'.ks rd q0 tr) c' /\ whole t p g'.alg g'.ks rd q0 tr
      with g and ())

let round (p:U.profile) (k:N.kernel Ep.local{law p k /\ reads_law p k /\ Guard.implements CP.domain k Ep.project Check.spec})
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
  | N.Disconnect i -> (match w.at i,old with | None,_ | Some _,None | Some _,Some _ -> ())
  | N.Feed i bs -> (match w.at i,old with | None,_ | Some _,None -> ()
    | Some c,Some s -> if i = id then fed p s c bs)
  | N.Drive i offered cap -> match w.at i with | None -> () | Some c ->
    if c.live && cap <= w.output_left && w.work_left > 0 then (
      let av = min offered (B.length c.pending) in let bs = B.take av c.pending in let work = min b.per_drive w.work_left in
      let dl = k.drive c.side c.local w.rng bs cap work in let answer = N.drive_answer w i c av cap work a in
      let ok (q:N.quantum Ep.local c.side av cap) = match old with | None -> True | Some s ->
        if i <> id then True else CP.domain c.side q.local' /\ (match s with
        | Reading x raw rd q0 trail -> anchored p x q.local' /\ (q.outcome == N.Running ==> reading p.cfg raw q.local') /\
          schedule_of q.local' == schedule_of c.local /\
          (forall (t:RS.tools). read_post #c.side #av #cap p rd q0 trail offered c.pending (schedule_of c.local) t q)
        | _ -> predicted_at #c.side #av #cap p s offered q) in
      (match old with | None -> D.supported_all dl ok | Some s ->
        if i = id then (
          assert (c.side == N.Client /\ (pinned s ==> c.pending == pending_of s) /\ local_agrees p s c.local);
          assert (CP.domain N.Client c.local);
          assert (pinned s ==> bs == input s offered);
          let d = dl in
          assert (D.supported d (predicted #(B.length bs) #cap p s offered));
          Guard.at CP.domain Ep.project Check.spec k c.side c.local w.rng bs cap work;
          let guard = fun (q:N.quantum Ep.local c.side (B.length bs) cap) -> CP.domain c.side q.local' /\
            Check.spec c.side (Ep.project c.local) w.rng bs cap work (Proj.quantum Ep.project q) in
          assert (D.supported d guard);
          D.supported_conj d guard (predicted #(B.length bs) #cap p s offered);
          match s with
          | Reading x raw rd q0 trail ->
            let rp = read_post #N.Client #av #cap p rd q0 trail offered c.pending (schedule_of c.local) in
            assert (reading p.cfg raw c.local);
            FStar.Classical.forall_intro (read_one p k x raw rd q0 trail c w.rng offered cap work);
            supported_forall d rp;
            kept p k raw c.local w.rng bs cap work;
            let same = same_schedule c.local #c.side #(B.length bs) #cap in
            D.supported_conj d (fun q -> guard q /\ predicted #(B.length bs) #cap p s offered q) (fun q -> forall t. rp t q);
            D.supported_conj d (fun q -> (guard q /\ predicted #(B.length bs) #cap p s offered q) /\ (forall t. rp t q)) same;
            D.supported_mono d (fun q -> ((guard q /\ predicted #(B.length bs) #cap p s offered q) /\ (forall t. rp t q)) /\ same q) ok
          | _ -> D.supported_mono d (fun q -> guard q /\ predicted #(B.length bs) #cap p s offered q) ok)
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
            let c' = {c with N.local=q.local'; N.live=(q.outcome = N.Running); N.pending=B.drop q.consumed c.pending} in
            match s with
            | Reading x raw rd q0 trail -> if q.outcome = N.Running then (
              assert (q.consumed <= B.length c.pending);
              read_simulated p x raw rd q0 trail offered c q;
              let s' = Reading x raw rd q0 (Drove offered (N.Output q.emitted q.outcome)::trail) in
              assert (local_agrees p s' c'.local);
              assert (agrees p (Some s') (Some c')))
            | _ ->
            advance_anchor p s offered cap;
            match advance p s offered cap with | None -> () | Some (r,next) ->
              if r = N.Output q.emitted q.outcome && q.outcome = N.Running then entered p next c')) in
      FStar.Classical.forall_intro each;
      D.supported_mono dl ok (fun q -> D.supported (answer q) post);
      D.supported_bind dl answer post; N.scheduled_drive b k w i c offered cap)

let rec run (p:U.profile) (k:N.kernel Ep.local{law p k /\ reads_law p k /\ Guard.implements CP.domain k Ep.project Check.spec})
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
