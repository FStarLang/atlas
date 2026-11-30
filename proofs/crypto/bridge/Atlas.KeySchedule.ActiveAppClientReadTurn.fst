module Atlas.KeySchedule.ActiveAppClientReadTurn

// Controller-side dispatch for a registered client's protected reads of
// server handshake records (the Reading stage of ActiveAppClientKeyed). The
// controller does not hold the client's scalar: it takes the server handshake
// traffic secret from the session's flight-cache entry, which
// ActiveAppClientRegistration.anchored_match shows is the client's own, and
// replays the read with ActiveAppReadSim. The reply is then the native reply
// for every attacker input, at cost 0. Reads that would accept the server
// Finished, waiting-state reads, cache misses and P-256 sessions are left to
// the next dispatcher.

open FStar.Real
module Keyed = Atlas.KeySchedule.ActiveAppClientKeyed
module Reg = Atlas.KeySchedule.ActiveAppClientRegistration
module Turn = Atlas.KeySchedule.ActiveAppClientOfferTurn
module KT = Atlas.KeySchedule.ActiveAppClientKeyTurn
module Primary = Atlas.KeySchedule.ActiveAppClientPrimaryDH
module RS = Atlas.KeySchedule.ActiveAppReadSim
module RL = Atlas.KeySchedule.ActiveAppReadLocal
module RW = Atlas.KeySchedule.ActiveAppReadWait
module RK = Atlas.KeySchedule.ActiveAppClientReadKey
module J = Atlas.KeySchedule.ActivePairJointState
module V = Atlas.KeySchedule.ActivePairReaderState
module W = Atlas.KeySchedule.ActivePairOfferWait
module P = Atlas.KeySchedule.ActivePairOfferCoupling
module Steps = Atlas.KeySchedule.ActivePairOfferSteps
module HS = Atlas.KeySchedule.ActiveClientHelloStable
module Derive = Atlas.KeySchedule.ActiveClientDerivationLaw
module Bound = Atlas.KeySchedule.ActiveTranscriptBounds
module CP = Atlas.KeySchedule.ActiveClientOfferProjection
module Cert = Atlas.KeySchedule.ClientCertificate
module C = Atlas.KeySchedule.ActiveAppController
module O = Atlas.KeySchedule.ActiveAppOriginWalk
module G = Atlas.KeySchedule.ActiveAppOriginDispatch
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module F = Atlas.KeySchedule.ActiveAppFlightCache
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Q = Atlas.KeySchedule.ActiveAppQuiet
module X = Atlas.KeySchedule.Encoding
module CS = TLS13.Spec.StateMachine
module Cr = TLS13.Crypto.Spec
module Lem = TLS13.ConnectionState.Lemmas
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module B = TLS13.Bytes
module SZ = FStar.SizeT
module D = SSProve.Distribution
module Oracle = SSProve.Oracle
module E = SSProve.Stopped
module NJ = Atlas.KeySchedule.ActiveAppNominationJoint
module Names = Atlas.KeySchedule.ActiveAppClientNames
module Accept = Atlas.KeySchedule.ActiveAppReadAccept
module Replay = Atlas.KeySchedule.ActiveAppClientReplay
module Ticket = Atlas.KeySchedule.ActiveAppClientTicket
module Cut = Atlas.KeySchedule.ActiveCut
module View = Atlas.KeySchedule.ActivePairReceiveState
module PA = Atlas.KeySchedule.ActiveClientPostAccept
module CK = Atlas.KeySchedule.ActiveAppClientWriteKey

// The negotiated AEAD, read off the recorded ServerHello.
let alg_of (x:W.local) : Cr.aead_alg =
  match x.W.progress with
  | W.Received sh _ _ _ ->
    (match TLS13.Wire.Semantics.serverHello_cipher_suite sh with
     | Some cs -> CS.aead_alg_of_cipher_suite cs | None -> Cr.AEAD_CHACHA20_POLY1305)
  | _ -> Cr.AEAD_CHACHA20_POLY1305

// The P-256 shared secret of a cursor whose ServerHello picked P-256: the
// controller computes it from the startup receipt's own scalar
// (ActiveAppClientOfferDH.alternate); no Core call is involved.
let p256_of (flight:Atlas.KeySchedule.ActiveClassicalFlight.functions) (x:W.local) : option (option Cr.kex_shared_secret) =
  Atlas.KeySchedule.ActiveAppClientOfferDH.alternate flight x

let hello_of (x:W.local) : B.bytes = match x.W.progress with | W.Received _ raw _ _ -> raw | _ -> B.empty

// The server handshake traffic key the controller uses for session id with
// recorded cursor x: for P-256, the schedule on the computed shared secret;
// for X25519, the one cached for x's ServerHello coordinates.
let key_of (rt:RS.tools) (flight:Atlas.KeySchedule.ActiveClassicalFlight.functions) (id:N.sid) (x:W.local) (s:F.state) : option (Cr.aead_alg & Cr.secret) =
  match p256_of flight x with
  | Some None -> None
  | Some (Some k) -> let raw = hello_of x in
    if B.length raw <= Bound.limit then Some (alg_of x,fst (rt.RS.schedule k (rt.RS.hash raw))) else None
  | None ->
  match Primary.coordinates x,Reg.offer_at id s.F.base.C.offers with
  | Some (a,_),Some o ->
    if a = o.CS.start_client_key_share_public then
      (match Reg.search x s.F.flights with
       | Some (_,slot) -> let k = X.decode slot.F.server.TLS.Store.value in
         if B.length k = 32 then Some (alg_of x,(k <: Cr.secret)) else None
       | None -> None)
    else None
  | _ -> None

// The client handshake traffic secret for the same session.
let client_key_of (rt:RS.tools) (flight:Atlas.KeySchedule.ActiveClassicalFlight.functions) (id:N.sid) (x:W.local) (s:F.state) : option Cr.secret =
  match p256_of flight x with
  | Some None -> None
  | Some (Some k) -> let raw = hello_of x in
    if B.length raw <= Bound.limit then Some (snd (rt.RS.schedule k (rt.RS.hash raw))) else None
  | None ->
  match Primary.coordinates x,Reg.offer_at id s.F.base.C.offers with
  | Some (a,_),Some o ->
    if a = o.CS.start_client_key_share_public then
      (match Reg.search x s.F.flights with
       | Some (_,slot) -> let k = X.decode slot.F.client.TLS.Store.value in
         if B.length k = 32 then Some (k <: Cr.secret) else None
       | None -> None)
    else None
  | _ -> None

// The simulated reply and journal event, when the simulator covers the
// drive: a protected read replayed by ActiveAppReadSim, a local check
// predicted with the endpoint parameters' verifiers (ActiveAppReadLocal.status),
// or the drain that verifies the server Finished, whose acceptance event is
// predicted by ActiveAppReadAccept.verdict for the peer the session was
// started for (looked up by name in the public directory d).
// Past the server Finished the reply is the post-accept phase machine's, with
// the client Finished record computed from the cached client secret.
// `reply_keys` takes the two traffic secrets as functions of the cursor, so
// a dispatcher that obtains them from Core (a cache miss) reuses it.
let reply_keys (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n) (d:N.directory)
  (name:TLS13.Types.hostname) (id offered cap:nat) (ko:W.local -> option (Cr.aead_alg & Cr.secret))
  (kco:W.local -> option Cr.secret) (st:Keyed.stage) : option (B.bytes & N.status & NJ.event) =
  let p = f.End.profiles name in
  match st with
  | Keyed.Reading x _ rd q0 trail ->
    (match ko x with | None -> None | Some (alg,ks) ->
     match Keyed.after rt p alg ks rd q0 trail with
     | Some (ps,_) -> (match kco x with | None -> None | Some kc ->
       match PA.step f.End.client_finished alg kc ps cap with
       | Some (out,status,_) -> Some (out,status,NJ.Idle) | None -> None)
     | None ->
     match Keyed.sim rt p alg ks rd q0 trail with | None -> None | Some (r,qq) ->
     match RS.step rt p alg ks r qq offered with
     | Some (status,_,_) -> Some (B.empty,status,NJ.Idle)
     | None -> match RS.finish rt p alg ks r with
       | Some (status,v) -> (match r.V.projection with
         | Some pre -> Some (B.empty,status,NJ.Accept id (Names.point_of d name) (Accept.verdict f.End.point x pre v.View.transcript))
         | None -> None)
       | None -> match RW.finish rt p alg ks r qq offered with
       | Some (status,through,_,_) -> (match r.V.projection with
         | Some pre -> Some (B.empty,status,NJ.Accept id (Names.point_of d name) (Accept.verdict f.End.point x pre through))
         | None -> None)
       | None -> match RL.status f name rt r with | Some status -> Some (B.empty,status,NJ.Idle) | None -> None)
  | _ -> None

let cache_keys (rt:RS.tools) (flight:Atlas.KeySchedule.ActiveClassicalFlight.functions) (id:N.sid) (s:F.state)
  (x:W.local) : option (Cr.aead_alg & Cr.secret) = key_of rt flight id x s
let cache_client_keys (rt:RS.tools) (flight:Atlas.KeySchedule.ActiveClassicalFlight.functions) (id:N.sid) (s:F.state)
  (x:W.local) : option Cr.secret = client_key_of rt flight id x s

let reply (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n) (d:N.directory)
  (name:TLS13.Types.hostname) (id offered cap:nat) (s:F.state) (st:Keyed.stage) : option (B.bytes & N.status & NJ.event) =
  reply_keys rt f d name id offered cap (cache_keys rt f.End.hello id s) (cache_client_keys rt f.End.hello id s) st

let command (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0})
  (d:N.directory) (id offered cap j:nat) (s:F.state) =
  match Reg.registration clock id s.base with | None -> None | Some (c,img) ->
    let p = f.End.profiles c.Reg.name in
    match Keyed.replay p id c.Reg.start (Some (Keyed.Offering img)) s.base.log with
    | None -> None | Some st ->
    match reply rt f d c.Reg.name id offered cap s st with | None -> None | Some (out,status,ev) ->
      Some (Turn.observed_event j s id offered cap (N.Output out status) ev)

let select (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (d:N.directory) (j:nat) (s:F.state) (a:N.action) =
  match a with | N.Drive id offered cap -> command rt f clock d id offered cap j s | _ -> None

let dispatch (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (e:C.setup)
  (rest:CW.drive e) : CW.drive e =
  fun s a -> match select rt f clock e.kernel.N.credentials e.index s a with | Some next -> Oracle.Ret next | None -> rest s a

// For a P-256 session, the client's shared secret is the one the
// controller computes, and its hellos are the cursor's.
private let p256_shared (dh:Atlas.KeySchedule.X25519.functions) (p:P.profile)
  (flight:Atlas.KeySchedule.ActiveClassicalFlight.functions) (x:W.local) (ep:Ep.local) (k:Cr.kex_shared_secret) :
  Lemma (requires p256_of flight x == Some (Some k) /\ Keyed.anchored p x ep /\
      Some? ep.conn.cs_model.model_handshake.hs_keys.ks_shared_secret /\
      TLS13.Spec.StateMachine.Reachability.connection_state_consistent ep.conn /\
      ep.conn.cs_model.model_config.config_role == CS.ClientEndpoint)
    (ensures (let h = ep.conn.cs_model.model_handshake in
      (Some?.v h.hs_keys.ks_shared_secret <: B.bytes) == (k <: B.bytes) /\
      Corr.transcript_checkpoint_bytes Id.TH_SH h == Some (hello_of x) /\
      CS.negotiated_aead_alg h == alg_of x)) =
  let W.Received sh raw _ off = x.W.progress in
  eliminate exists (c0:Ep.local). P.aligned p x c0 /\ Derive.selected c0 /\ HS.fixed c0.conn.cs_model ep.conn.cs_model
  with (
    let h0 = c0.conn.cs_model.model_handshake in let h = ep.conn.cs_model.model_handshake in
    assert (Steps.current x.W.progress == Some off);
    assert (Steps.aligned p.P.cfg (SZ.v p.P.network) x c0);
    assert (Some? h0.hs_start);
    assert (h0.hs_server_hello == Some sh);
    assert (Corr.transcript_checkpoint_bytes Id.TH_SH h0 == Some raw);
    assert (h.hs_server_hello == Some sh /\ h.hs_start == h0.hs_start /\ Some? h0.hs_client_hello);
    assert (CS.negotiated_aead_alg h == alg_of x);
    Atlas.KeySchedule.ActiveAppClientOfferDH.secret p x c0 flight dh (Some k);
    Lem.lemma_consistent_shared_secret_stable_client_x25519_projection ep.conn;
    RK.checkpoint c0.conn.cs_model ep.conn.cs_model)

// The controller's key is the client's committed one.
let committed (rt:RS.tools) (e:C.setup{Atlas.KeySchedule.X25519.realizes e.dh}) (p:P.profile)
  (flight:Atlas.KeySchedule.ActiveClassicalFlight.functions) (z:O.state e) (id:N.sid) (x:W.local)
  (ep:Ep.local) (k:Cr.aead_alg & Cr.secret) :
  Lemma (requires key_of rt flight id x (F.control e z) == Some k /\ Keyed.anchored p x ep /\
      Some? ep.conn.cs_model.model_handshake.hs_keys.ks_shared_secret /\
      TLS13.Spec.StateMachine.Reachability.connection_state_consistent ep.conn /\
      ep.conn.cs_model.model_config.config_role == CS.ClientEndpoint)
    (ensures Keyed.schedule_of ep == Some k) =
  match p256_of flight x with
  | Some (Some key) -> p256_shared e.dh p flight x ep key;
    assert (rt.RS.hash (hello_of x) == Cr.sha256 (hello_of x))
  | _ ->
  let s = F.control e z in
  let Some (a,_) = Primary.coordinates x in let Some o = Reg.offer_at id s.base.offers in
  let Some (server,slot) = Reg.search x s.flights in
  let W.Received sh raw _ off = x.W.progress in
  eliminate exists (c0:Ep.local). P.aligned p x c0 /\ Derive.selected c0 /\ HS.fixed c0.conn.cs_model ep.conn.cs_model
  with (
    let h0 = c0.conn.cs_model.model_handshake in let h = ep.conn.cs_model.model_handshake in
    assert (Steps.current x.W.progress == Some off);
    assert (Steps.aligned p.P.cfg (SZ.v p.P.network) x c0);
    assert (Some? h0.hs_start);
    assert (h0.hs_server_hello == Some sh);
    assert (Corr.transcript_checkpoint_bytes Id.TH_SH h0 == Some raw);
    assert (h.hs_server_hello == Some sh /\ h.hs_start == h0.hs_start /\ Some? h0.hs_client_hello);
    assert (Reg.fits x slot /\ slot.F.transcript == raw);
    assert (dfst (Some?.v (CS.server_hello_kex sh)) == Cr.KexX25519);
    assert (k == (alg_of x,X.decode slot.F.server.TLS.Store.value));
    assert (CS.negotiated_aead_alg h == alg_of x);
    Reg.anchored_match e p flight z id x c0 server slot o;
    Lem.lemma_consistent_shared_secret_stable_client_x25519_projection ep.conn;
    match Derive.shared flight e.dh c0 with
    | None -> ()
    | Some key ->
      RK.own flight e.dh c0 ep.conn key;
      RK.checkpoint c0.conn.cs_model ep.conn.cs_model;
      assert (h.hs_keys.ks_shared_secret == Some key);
      assert (Corr.transcript_checkpoint_bytes Id.TH_SH h == Some raw);
      assert (X.decode slot.F.server.TLS.Store.value == RK.secret slot key))

// The controller's client secret is the one the client's writer holds.
let committed_client (rt:RS.tools) (e:C.setup{Atlas.KeySchedule.X25519.realizes e.dh}) (p:P.profile)
  (flight:Atlas.KeySchedule.ActiveClassicalFlight.functions) (z:O.state e) (id:N.sid) (x:W.local)
  (ep:Ep.local) (kc:Cr.secret) (alg:Cr.aead_alg) (kc':Cr.secret) :
  Lemma (requires client_key_of rt flight id x (F.control e z) == Some kc /\ Keyed.anchored p x ep /\
      Some? ep.conn.cs_model.model_handshake.hs_keys.ks_shared_secret /\
      TLS13.Spec.StateMachine.Reachability.connection_state_consistent ep.conn /\
      ep.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\
      ep.conn.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic == Some (CS.traffic_key_material_for_secret alg kc'))
    (ensures kc == kc') =
  match p256_of flight x with
  | Some (Some key) ->
    p256_shared e.dh p flight x ep key;
    assert (rt.RS.hash (hello_of x) == Cr.sha256 (hello_of x));
    Atlas.KeySchedule.Reachable.client_handshake_material ep.conn key (hello_of x) (CS.traffic_key_material_for_secret alg kc')
  | _ ->
  let s = F.control e z in
  let Some (a,_) = Primary.coordinates x in let Some o = Reg.offer_at id s.base.offers in
  let Some (server,slot) = Reg.search x s.flights in
  let W.Received sh raw _ off = x.W.progress in
  eliminate exists (c0:Ep.local). P.aligned p x c0 /\ Derive.selected c0 /\ HS.fixed c0.conn.cs_model ep.conn.cs_model
  with (
    let h0 = c0.conn.cs_model.model_handshake in let h = ep.conn.cs_model.model_handshake in
    assert (Steps.current x.W.progress == Some off);
    assert (Steps.aligned p.P.cfg (SZ.v p.P.network) x c0);
    assert (Some? h0.hs_start);
    assert (h0.hs_server_hello == Some sh);
    assert (Corr.transcript_checkpoint_bytes Id.TH_SH h0 == Some raw);
    assert (h.hs_server_hello == Some sh /\ h.hs_start == h0.hs_start /\ Some? h0.hs_client_hello);
    assert (Reg.fits x slot /\ slot.F.transcript == raw);
    assert (dfst (Some?.v (CS.server_hello_kex sh)) == Cr.KexX25519);
    CK.anchored_match e p flight z id x c0 server slot o;
    Lem.lemma_consistent_shared_secret_stable_client_x25519_projection ep.conn;
    match Derive.shared flight e.dh c0 with
    | None -> ()
    | Some key ->
      RK.own flight e.dh c0 ep.conn key;
      RK.checkpoint c0.conn.cs_model ep.conn.cs_model;
      assert (h.hs_keys.ks_shared_secret == Some key);
      assert (Corr.transcript_checkpoint_bytes Id.TH_SH h == Some raw);
      Atlas.KeySchedule.Reachable.client_handshake_material ep.conn key raw (CS.traffic_key_material_for_secret alg kc');
      assert (X.decode slot.F.client.TLS.Store.value == CK.secret slot key))

let tracks (e:C.setup) (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0}) (z:O.state e) =
  KT.tracks e profiles clock z

private let started (p:P.profile) (x:W.local) (ep:Ep.local) :
  Lemma (requires Keyed.anchored p x ep) (ensures Some? ep.conn.cs_model.model_handshake.hs_start) =
  eliminate exists (c0:Ep.local). P.aligned p x c0 /\ Derive.selected c0 /\ HS.fixed c0.conn.cs_model ep.conn.cs_model
  with ()

private let singleton (#s:Type0) (d:D.dist s{D.Return? d}) : x:s{d == D.Return x} =
  let D.Return x = d in x

private let take_length (bs:B.bytes) (n:nat{n <= B.length bs}) : Lemma (B.length (B.take n bs) == n) = ()

private let simulated_of (p:P.profile) (s:Keyed.stage) (c:N.cell Ep.local) (t:RS.tools) :
  Lemma (requires Keyed.agrees p (Some s) (Some c) /\ Keyed.Reading? s)
    (ensures (let Keyed.Reading x raw rd q0 trail = s in
      Keyed.anchored p x c.local /\ Keyed.reading p.P.cfg raw c.local /\ CP.domain N.Client c.local /\
      c.side == N.Client /\ exists (g:J.reading). g.profile == p /\
      Keyed.schedule_of c.local == Some (g.alg,g.ks) /\
      (match Keyed.sim t p g.alg g.ks rd q0 trail with | None -> True | Some (r,qq) -> RS.held g r c.local /\ c.pending == qq) /\
      Keyed.followed g (Keyed.after t p g.alg g.ks rd q0 trail) c)) = ()

// The cut's name is the session's Start name.
private let rec fresh_named (id:N.sid) (h:N.history) :
  Lemma (ensures (match Replay.fresh id h with | Some name -> Names.named id h == Some name | None -> True)) (decreases h) =
  match h with | [] -> () | _::prior -> fresh_named id prior

private let rec cut_named (id:N.sid) (h:N.history) :
  Lemma (ensures (match Reg.cut_at id h with | Some c -> Names.named id h == Some c.Reg.name | None -> True)) (decreases h) =
  match h with | [] -> () | _::prior -> cut_named id prior; fresh_named id prior

// The accepting drain: the native kernel returns the predicted status with
// one acceptance milestone whose journal event is the predicted one.
#push-options "--z3rlimit 100"
private let accept_drive (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit{Cert.wire_bound <= f.leaf_bound /\ None? f.read_budget})
  (clock:SZ.t) (tail:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (rt:RS.tools) (g:J.reading) (p:P.profile) (x:W.local) (r:V.result) (id:N.sid) (cell:N.cell Ep.local)
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (requires RS.held g r cell.local /\ g.profile == p /\ Keyed.anchored p x cell.local /\ cell.side == N.Client /\
      p == f.profiles cell.local.conn.cs_model.model_config.config_server_name /\ Some? (RS.finish rt p g.alg g.ks r))
    (ensures (let Some (status,v) = RS.finish rt p g.alg g.ks r in
      Some? r.V.projection /\ (let Some pre = r.V.projection in
      (exists (q:N.quantum Ep.local N.Client (B.length input) cap).
        (End.kernel keys bs f clock tail ()).drive N.Client cell.local h input cap work == D.Return q /\
        q.emitted == B.empty /\ q.draws == [] /\ q.outcome == status /\
        NJ.event_of (Cut.Ran id cell input cap work q) == NJ.Accept id cell.intended (Accept.verdict f.point x pre v.View.transcript))))) =
  let Some (status,v) = RS.finish rt p g.alg g.ks r in
  let ep = cell.local in let hs = ep.conn.cs_model.model_handshake in
  RS.finished keys bs f clock tail () rt g r ep h input cap work;
  assert (r.V.projection == Some (View.view ep.conn));
  Keyed.held_schedule p x g r ep;
  Lem.lemma_connection_state_consistent_shared_secret_supported_profile_key_schedule_lineage ep.conn;
  assert (Some? hs.hs_keys.ks_handshake_secret);
  Ticket.exact f.protected.installs f.point hs v.View.transcript;
  Accept.agree f.point p x ep v.View.transcript
#pop-options

// The accepting network read: the native kernel returns the predicted status
// with one acceptance milestone, through the pre-read transcript extended by
// the verified server Finished.
#push-options "--z3rlimit 100"
private let wait_drive (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit{Cert.wire_bound <= f.leaf_bound /\ None? f.read_budget})
  (clock:SZ.t) (tail:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (rt:RS.tools) (g:J.reading) (p:P.profile) (x:W.local) (r:V.result) (id:N.sid) (cell:N.cell Ep.local)
  (qq:B.bytes) (offered:nat) (h:N.rng_history) (cap:nat) (work:pos) :
  Lemma (requires RS.held g r cell.local /\ g.profile == p /\ Keyed.anchored p x cell.local /\ cell.side == N.Client /\
      p == f.profiles cell.local.conn.cs_model.model_config.config_server_name /\ Some? (RW.finish rt p g.alg g.ks r qq offered))
    (ensures (let Some (status,through,_,_) = RW.finish rt p g.alg g.ks r qq offered in
      Some? r.V.projection /\ (let Some pre = r.V.projection in
      (exists (q:N.quantum Ep.local N.Client (B.length (RS.input qq offered)) cap).
        (End.kernel keys bs f clock tail ()).drive N.Client cell.local h (RS.input qq offered) cap work == D.Return q /\
        q.emitted == B.empty /\ q.draws == [] /\ q.outcome == status /\
        NJ.event_of (Cut.Ran id cell (RS.input qq offered) cap work q) == NJ.Accept id cell.intended (Accept.verdict f.point x pre through))))) =
  let Some (status,through,_,_) = RW.finish rt p g.alg g.ks r qq offered in
  let ep = cell.local in let hs = ep.conn.cs_model.model_handshake in
  RW.finished keys bs f clock tail () rt g r ep qq offered h cap work;
  J.prepared_at g r ep;
  assert (r.V.projection == Some (View.view ep.conn));
  Keyed.held_schedule p x g r ep;
  Lem.lemma_connection_state_consistent_shared_secret_supported_profile_key_schedule_lineage ep.conn;
  assert (Some? hs.hs_keys.ks_handshake_secret);
  Ticket.exact f.protected.installs f.point hs through;
  Accept.agree f.point p x ep through
#pop-options

// The native drive is the simulated one, for any key functions that give
// the client's committed server key and its client handshake secret.
let read_drive_keys (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit{Cert.wire_bound <= f.leaf_bound /\ Atlas.KeySchedule.ActiveAppReadLocal.host_bound <= f.names /\ None? f.read_budget})
  (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x})
  (rt:RS.tools) (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.dh == f.x})
  (d:N.directory) (name:TLS13.Types.hostname) (id:N.sid) (x:W.local) (raw:B.bytes) (rd:V.result) (q0:B.bytes)
  (trail:list Keyed.event) (cell:N.cell Ep.local) (offered cap work:nat) (h:N.rng_history) (out:B.bytes) (status:N.status) (ev:NJ.event)
  (ko:W.local -> option (Cr.aead_alg & Cr.secret)) (kco:W.local -> option Cr.secret) :
  Lemma (requires (let p = f.profiles name in
      Keyed.agrees p (Some (Keyed.Reading x raw rd q0 trail)) (Some cell) /\ cell.intended == Names.point_of d name /\
      (match ko x with | Some k -> Keyed.schedule_of cell.local == Some k | None -> True) /\
      (match kco x with | Some kc -> (forall (alg:Cr.aead_alg) (kc':Cr.secret).
        cell.local.conn.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic == Some (CS.traffic_key_material_for_secret alg kc') ==> kc == kc')
       | None -> True) /\
      reply_keys rt f d name id offered cap ko kco (Keyed.Reading x raw rd q0 trail) == Some (out,status,ev) /\ work > 0))
    (ensures (let av = min offered (B.length cell.pending) in let input = B.take av cell.pending in
      let dd = e.kernel.drive cell.side cell.local h input cap work in
      D.Return? dd /\ (let D.Return q = dd in q.outcome == status /\ q.emitted == out /\
        q.draws == [] /\ NJ.event_of (Cut.Ran id cell input cap work q) == ev))) =
  let p = f.profiles name in
  let stg = Keyed.Reading x raw rd q0 trail in
  let Some (alg,ks) = ko x in
  simulated_of p stg cell rt;
  assert (Keyed.anchored p x cell.local /\ Keyed.reading p.cfg raw cell.local /\ CP.domain N.Client cell.local);
  let k = e.kernel in
  Keyed.reader_kernel keys bs f clock tail () name;
  let av = min offered (B.length cell.pending) in let input = B.take av cell.pending in
  take_length cell.pending av;
  eliminate exists (g:J.reading). g.profile == p /\ Keyed.schedule_of cell.local == Some (g.alg,g.ks) /\
    (match Keyed.sim rt p g.alg g.ks rd q0 trail with | None -> True | Some (r,qq) -> RS.held g r cell.local /\ cell.pending == qq) /\
    Keyed.followed g (Keyed.after rt p g.alg g.ks rd q0 trail) cell
  with (
    assert (g.alg == alg /\ g.ks == ks);
    match Keyed.after rt p alg ks rd q0 trail with
    | Some (ps,_) ->
      let Some kc = kco x in
      assert (PA.held Bound.limit g.alg g.kc ps cell.local);
      (if ps.PA.phase = PA.Closing then assert (PA.held Bound.limit alg kc ps cell.local)
       else assert (kc == g.kc));
      assert (cell.local.conn.cs_model.model_config.config_role == CS.ClientEndpoint);
      PA.exact keys bs f clock tail () alg kc ps cell.local h input cap work
    | None ->
    let Some (r,qq) = Keyed.sim rt p alg ks rd q0 trail in
    assert (RS.held g r cell.local /\ cell.pending == qq);
    assert (cell.local.conn.cs_model.model_config.config_server_name == name);
    match RS.step rt p alg ks r qq offered with
    | Some _ -> assert (Keyed.read_exact p k rt g r cell.local qq offered h cap work)
    | None ->
      match RS.finish rt p alg ks r with
      | Some _ -> accept_drive keys bs f clock tail () rt g p x r id cell h input cap work
      | None ->
      match RW.finish rt p alg ks r qq offered with
      | Some _ -> wait_drive keys bs f clock tail () rt g p x r id cell qq offered h cap work
      | None ->
        RL.exact keys bs f clock tail () rt g r cell.local h input cap work;
        RL.predicted keys bs f clock tail () rt g r cell.local h input cap work status)

// The native drive is the simulated one: a deterministic quantum with the
// simulated status and journal event and no output or draws.
let read_drive (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit{Cert.wire_bound <= f.leaf_bound /\ Atlas.KeySchedule.ActiveAppReadLocal.host_bound <= f.names /\ None? f.read_budget})
  (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x})
  (rt:RS.tools) (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.dh == f.x})
  (z:O.state e) (d:N.directory) (name:TLS13.Types.hostname) (id:N.sid) (x:W.local) (raw:B.bytes) (rd:V.result) (q0:B.bytes)
  (trail:list Keyed.event) (cell:N.cell Ep.local) (offered cap work:nat) (h:N.rng_history) (out:B.bytes) (status:N.status) (ev:NJ.event) :
  Lemma (requires (let p = f.profiles name in
      Keyed.agrees p (Some (Keyed.Reading x raw rd q0 trail)) (Some cell) /\ cell.intended == Names.point_of d name /\
      reply rt f d name id offered cap (F.control e z) (Keyed.Reading x raw rd q0 trail) == Some (out,status,ev) /\ work > 0))
    (ensures (let av = min offered (B.length cell.pending) in let input = B.take av cell.pending in
      let dd = e.kernel.drive cell.side cell.local h input cap work in
      D.Return? dd /\ (let D.Return q = dd in q.outcome == status /\ q.emitted == out /\
        q.draws == [] /\ NJ.event_of (Cut.Ran id cell input cap work q) == ev))) =
  let p = f.profiles name in let s = F.control e z in
  let stg = Keyed.Reading x raw rd q0 trail in
  assert (reply rt f d name id offered cap s stg ==
    reply_keys rt f d name id offered cap (cache_keys rt f.hello id s) (cache_client_keys rt f.hello id s) stg);
  let Some (alg,ks) = key_of rt f.hello id x s in
  simulated_of p stg cell rt;
  committed rt e p f.hello z id x cell.local (alg,ks);
  let client () : Lemma (match cache_client_keys rt f.hello id s x with
      | Some kc -> (forall (alg:Cr.aead_alg) (kc':Cr.secret).
        cell.local.conn.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic == Some (CS.traffic_key_material_for_secret alg kc') ==> kc == kc')
      | None -> True) =
    match client_key_of rt f.hello id x s with
    | None -> ()
    | Some kc ->
      let one (alg:Cr.aead_alg) (kc':Cr.secret) : Lemma
        (cell.local.conn.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic == Some (CS.traffic_key_material_for_secret alg kc') ==> kc == kc') =
        FStar.Classical.move_requires (committed_client rt e p f.hello z id x cell.local kc alg) kc' in
      FStar.Classical.forall_intro_2 one in
  client ();
  assert (cache_keys rt f.hello id s x == Some (alg,ks));
  read_drive_keys keys bs f clock tail () rt e d name id x raw rd q0 trail cell offered cap work h out status ev
    (cache_keys rt f.hello id s) (cache_client_keys rt f.hello id s)

#push-options "--z3rlimit 120"
let reached (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit{Cert.wire_bound <= f.leaf_bound /\ Atlas.KeySchedule.ActiveAppReadLocal.host_bound <= f.names /\ None? f.read_budget})
  (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x})
  (rt:RS.tools)
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.dh == f.x})
  (z:O.state e{tracks e f.profiles clock z /\ Reg.tracks e f.profiles clock z /\ Names.tracks e.kernel (fst (fst z)).T.world})
  (id offered cap:nat{cap <= (fst (fst z)).world.output_left /\ (fst (fst z)).world.work_left > 0})
  (pc:F.state{command rt f clock e.kernel.N.credentials id offered cap e.index (F.control e z) == Some pc}) :
  GTot (u:O.state e{T.step e.limits e.kernel (fst (fst z)) (N.Drive id offered cap) == D.Return (fst (fst u)) /\
    F.control e u == pc /\ snd (fst u) == snd (fst z) /\ snd u == snd z /\ Reg.tracks e f.profiles clock u}) =
  let s = F.control e z in let st = fst (fst z) in let w = st.world in
  let Some (c,img) = Reg.registration clock id s.base in
  let p = f.profiles c.Reg.name in
  let Some (Keyed.Reading x raw rd q0 trail) = Keyed.replay p id c.Reg.start (Some (Keyed.Offering img)) s.base.log in
  let stg = Keyed.Reading x raw rd q0 trail in
  let d = e.kernel.N.credentials in
  let Some (out,status,ev) = reply rt f d c.Reg.name id offered cap s stg in
  assert (Keyed.agrees p (Some stg) (w.at id));
  let Some cell = w.at id in
  let av = min offered (B.length cell.pending) in let input = B.take av cell.pending in
  let work = min e.limits.per_drive w.work_left in
  take_length cell.pending av;
  cut_named id s.base.log;
  Names.driven e.limits e.kernel w id cell;
  assert (cell.intended == Names.point_of d c.Reg.name);
  read_drive keys bs f clock tail () rt e z d c.Reg.name id x raw rd q0 trail cell offered cap work w.rng out status ev;
  let q : N.quantum Ep.local N.Client av cap = singleton (e.kernel.drive cell.side cell.local w.rng input cap work) in
  assert (q.outcome == status /\ q.emitted == out /\ q.draws == [] /\
    NJ.event_of (Cut.Ran id cell input cap work q) == ev);
  assert (e.kernel.drive cell.side cell.local w.rng input cap work == D.Return q);
  simulated_of p stg cell rt;
  started p x cell.local;
  T.driven_step e.limits e.kernel st id offered cap cell;
  assert (T.step e.limits e.kernel st (N.Drive id offered cap) ==
    T.drive_result e.kernel st id cell av cap work (N.Drive id offered cap) q);
  Atlas.KeySchedule.ActiveSessionChain.drive_table w id cell av cap work q;
  let u = Turn.framed e z id offered cap cell q in
  assert (T.step e.limits e.kernel st (N.Drive id offered cap) == D.Return (fst (fst u)));
  let profile (name:TLS13.Types.hostname) : Lemma (P.dispatch (f.profiles name) e.kernel) =
    End.dispatch keys bs f clock tail () name in
  FStar.Classical.forall_intro profile;
  Reg.frame e f.profiles clock z id offered cap u out status; u

#pop-options

private let exact (e:C.setup) (go:CW.drive e) (z u:O.state e)
  (a:N.action{CW.enabled e (F.control e z) a}) :
  Lemma (requires T.step e.limits e.kernel (fst (fst z)) a == D.Return (fst (fst u)) /\
    go (F.control e z) a == Oracle.Ret (F.control e u) /\ snd (fst u) == snd (fst z))
    (ensures G.coupled e go z a 0.0R (D.Return (Inl u))) = ()

let selected (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit{Cert.wire_bound <= f.leaf_bound /\ Atlas.KeySchedule.ActiveAppReadLocal.host_bound <= f.names /\ None? f.read_budget})
  (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x})
  (rt:RS.tools) (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.dh == f.x}) (rest:CW.drive e)
  (z:O.state e{tracks e f.profiles clock z /\ Reg.tracks e f.profiles clock z /\ Names.tracks e.kernel (fst (fst z)).T.world})
  (a:N.action{CW.enabled e (F.control e z) a /\ Some? (select rt f clock e.kernel.N.credentials e.index (F.control e z) a)}) :
  Tot (d:D.dist (O.branch e){G.coupled e (dispatch rt f clock e rest) z a 0.0R d /\
    D.supported d (fun b -> match b with | Inl u -> Reg.tracks e f.profiles clock u | Inr _ -> True)}) =
  let s = F.control e z in let N.Drive id offered cap = a in
  Q.decide e.limits e.kernel (fst (fst z)).world (Q.replay e.limits s.base.log) a;
  let Some pc = select rt f clock e.kernel.N.credentials e.index s a in
  let native = T.step e.limits e.kernel (fst (fst z)) a in
  let evidence () : Lemma (exists (u:O.state e). native == D.Return (fst (fst u)) /\
    F.control e u == pc /\ snd (fst u) == snd (fst z) /\ snd u == snd z /\ Reg.tracks e f.profiles clock u) =
    let witness = reached keys bs f clock tail () rt e z id offered cap pc in
    introduce exists (u:O.state e). native == D.Return (fst (fst u)) /\ F.control e u == pc /\
      snd (fst u) == snd (fst z) /\ snd u == snd z /\ Reg.tracks e f.profiles clock u with witness and () in
  evidence ();
  assert (dispatch rt f clock e rest s a == Oracle.Ret pc);
  let next = singleton native in
  let u:O.state e = ((next,snd (fst z)),snd z) in
  exact e (dispatch rt f clock e rest) z u a;
  let d:D.dist (O.branch e) = D.Return (Inl u) in d

let normal (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (e:C.setup) (rest:CW.drive e)
  (norm:CW.normalized e rest) : CW.normalized e (dispatch rt f clock e rest) =
  fun s a db -> match select rt f clock e.kernel.N.credentials e.index s a with
    | Some next -> assert (E.run (Oracle.Ret next) (C.step e) db == D.Return (E.Normal (next,db)))
    | None -> norm s a db

let served (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (e:C.setup) (rest:CW.drive e)
  (s:F.state) (a:N.action{CW.enabled e s a}) :
  Lemma (match select rt f clock e.kernel.N.credentials e.index s a with
    | Some next -> dispatch rt f clock e rest s a == Oracle.Ret next /\ next.F.flights == s.F.flights /\
      next.F.base.C.offers == s.F.base.C.offers
    | None -> dispatch rt f clock e rest s a == rest s a) = ()

// A reading client has left the offer and key stages, so neither of their
// dispatchers claims its turns.
let quiet (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (d:N.directory) (j:nat) (s:F.state) (a:N.action) :
  Lemma (requires Some? (select rt f clock d j s a))
    (ensures None? (KT.select f.End.profiles clock j s a) /\
      (match a with | N.Drive id _ _ -> (match Reg.registration clock id s.base with | None -> False | Some (c,img) ->
        Turn.replay (f.End.profiles c.Reg.name) id c.Reg.start (Some img) s.base.log == None) | _ -> False)) =
  let N.Drive id _ _ = a in
  let Some (c,img) = Reg.registration clock id s.base in
  Keyed.replay_lower (f.End.profiles c.Reg.name) id c.Reg.start (Some img) s.base.log
