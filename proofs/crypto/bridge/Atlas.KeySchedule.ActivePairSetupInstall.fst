module Atlas.KeySchedule.ActivePairSetupInstall

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module S = Atlas.KeySchedule.ActivePairClientSetup
module P = Atlas.KeySchedule.ClientInstallationPrefix
module K = Atlas.KeySchedule.ActivePairClientKeys
module Clock = Atlas.KeySchedule.ActiveClientClock
module I = Atlas.KeySchedule.ActivePairServerInstall
module R = Atlas.KeySchedule.ActivePairReaderState
module View = Atlas.KeySchedule.ActivePairReceiveState
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module RT = TLS13.Crypto.RandomTrace
module SZ = FStar.SizeT
module DH = Atlas.KeySchedule.ActiveClientDHStep
module X = Atlas.KeySchedule.X25519
module Offer = Atlas.KeySchedule.ActivePairOfferCursor
module V = Atlas.KeySchedule.ActivePairOfferView
module Enc = Atlas.KeySchedule.Encoding
module D = Atlas.KeySchedule.DH
module Plan = Atlas.KeySchedule.NoPSKExecution
module H = Atlas.KeySchedule.ActivePairHandshakeKeys
module Mat = Atlas.KeySchedule.Derivations

#set-options "--z3rlimit 10"

let aligned (origin:CS.connection_state{P.pending origin}) (phase:S.phase) (ticks:pos)
  (physical:B.bytes) (ahead:R.pending) (ep:E.local) =
  SZ.fits ticks /\ E.synchronized ep /\ Reach.connection_state_consistent ep.conn /\
  physical == ep.physical /\ ahead == ep.ahead /\
  (match phase with
   | S.Install n -> ep.conn == P.state origin n /\ ep.pc == E.Client (Clock.Tick ticks)
   | S.DrainKeys n -> ep.conn == P.state origin n /\ ep.pc == E.Client (Clock.Drain ticks)
   | S.Probe -> ep.conn == P.state origin 2 /\ ep.pc == E.Client (Clock.Tick ticks)
   | S.Derive -> False)

let projection (cfg:CS.connection_config) (raw:B.bytes) (origin:CS.connection_state{P.pending origin}) =
  forall pc physical ahead. (S.installed cfg raw pc physical ahead).projection == Some (View.view (P.state origin 2))

let next (cfg:CS.connection_config) (raw:B.bytes) (origin:CS.connection_state{P.pending origin})
  (pc:S.cursor) (ep:E.local) (out:N.status) =
  match pc with
  | S.Keys p ticks physical ahead -> out == N.Running /\ aligned origin p ticks physical ahead ep
  | S.Closed -> out == N.Failure /\ E.status ep.pc == N.Failure
  | S.Offer _ -> False
  | S.Installed rd ->
    out == N.Running /\ ep.conn == P.state origin 2 /\ E.synchronized ep /\ Reach.connection_state_consistent ep.conn /\
    rd.physical' == ep.physical /\ rd.ahead' == ep.ahead /\ ep.pc == E.Client rd.pc /\
    rd.projection == Some (View.view ep.conn) /\
    (let alg = CS.negotiated_aead_alg origin.cs_model.model_handshake in
     ep.conn.cs_model.model_record.record_write == I.record alg (K.material origin CS.TrafficWrite) /\
     ep.conn.cs_model.model_record.record_read == I.record alg (K.material origin CS.TrafficRead))

let run (cfg:CS.connection_config) (raw:B.bytes) (origin:CS.connection_state{P.pending origin /\ projection cfg raw origin})
  (phase:S.phase) (ticks:pos) (physical:B.bytes) (ahead:R.pending)
  (ep:E.local{aligned origin phase ticks physical ahead ep}) (h:RT.trace) (net:B.bytes) (av cap:nat) :
  GTot (q:N.quantum E.local N.Client av cap{q.consumed == 0 /\ q.emitted == B.empty /\ q.draws == [] /\
    q.milestones == [] /\ (let pc,status = S.key_next cfg raw phase ticks physical ahead in
      status == q.outcome /\ next cfg raw origin pc q.local' q.outcome)}) =
  match phase with
  | S.Derive -> false_elim ()
  | S.Install n ->
    K.install origin n ticks ep h net av cap;
    E.client_install ep CS.TrafficHandshake (K.direction n) h net av cap
  | S.DrainKeys n ->
    S.drain origin n ticks ep h av cap;
    if ticks > 1 then assert (SZ.fits (ticks-1));
    E.client_drain ep h av cap
  | S.Probe ->
    S.probe origin ticks ep h (B.length net) av cap;
    P.completed_keys origin;
    assert ((S.installed cfg raw (Clock.Read ticks) physical ahead).projection == Some (View.view ep.conn));
    E.client_probe ep h (B.length net) av cap

let derive (cfg:CS.connection_config) (raw:B.bytes) (f:X.functions{X.realizes f})
  (x y:C.x25519_private) (ticks:pos{SZ.fits ticks})
  (ep:E.local{E.synchronized ep /\ Reach.connection_state_consistent ep.conn /\ DH.enabled ep.conn /\
    ep.pc == E.Client (Clock.Tick ticks) /\
    (let hs = ep.conn.cs_model.model_handshake in hs.hs_transcript == raw /\
      (Some?.v hs.hs_start).start_client_key_share_private == Some x /\
      CS.server_hello_kex (Some?.v hs.hs_server_hello) == Some (|C.KexX25519,f.public y|)) /\
    (let base = V.projection cfg Offer.StartupDrain in View.view ep.conn ==
      {base with transcript=raw;meta={base.meta with control=CS.ControlHandshaking CS.HsServerHelloReceived}})})
  (h:RT.trace) (net:B.bytes) (av cap:nat) :
  Lemma (let q = E.client_dh f ep h net av cap in let origin = q.local'.conn in
    P.pending origin /\ projection cfg raw origin /\
    origin.cs_model.model_handshake.hs_client_hello == ep.conn.cs_model.model_handshake.hs_client_hello /\
    origin.cs_model.model_handshake.hs_server_hello == ep.conn.cs_model.model_handshake.hs_server_hello /\
    (let pc,status = S.key_next cfg raw S.Derive ticks ep.physical ep.ahead in
      status == q.outcome /\ next cfg raw origin pc q.local' q.outcome) /\
    Some? (f.shared x (f.public y)) /\
    (let t = Enc.from_bytes raw in let nodes = Plan.make_nodes (D.encode (f.public x)) (D.encode (f.public y)) t t in
     let kc,ks = H.answers nodes (Mat.atlas (Some?.v (f.shared x (f.public y))) raw raw) in
     K.material origin CS.TrafficWrite == I.decode kc /\ K.material origin CS.TrafficRead == I.decode ks)) =
  K.derive f ticks ep x y raw h net av cap;
  let q = E.client_dh f ep h net av cap in
  let ss = Some?.v (f.shared x (f.public y)) in
  assert (DH.shared f ep.conn == Some ss);
  P.initial_state q.local'.conn;
  introduce forall pc physical ahead.
    (S.installed cfg raw pc physical ahead).projection == Some (View.view (P.state q.local'.conn 2))
  with (S.installed_exact cfg ep.conn ss raw pc physical ahead)

module U = Atlas.KeySchedule.ActivePairOfferCoupling
module T = Atlas.KeySchedule.ActiveChronology
module Inter = Atlas.KeySchedule.ActivePairInterleaving
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Dist = SSProve.Distribution
module G = Atlas.KeySchedule.ActiveGhostScore
module Tail = Atlas.KeySchedule.ActivePairServerTailSchedule
open FStar.Real

let scheduled (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (p:U.profile) (raw:B.bytes) (phase:S.phase) (ticks:pos) (physical:B.bytes) (ahead:R.pending)
  (st:T.state E.local) (u:N.world E.local{Inter.agrees (Pair.pair client server) (Mon.erase st.world) u /\ u.work_left > 0})
  (c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (remaining:nat)
  (q:N.quantum E.local N.Client (min offered (B.length c.pending)) cap{q.draws == [] /\ q.emitted == B.empty /\
    q.consumed == 0 /\ q.outcome == snd (S.key_next p.cfg raw phase ticks physical ahead)})
  (test:S.cursor -> Inter.boundary E.local -> Tot real) :
  Lemma (let pc = S.Keys phase ticks physical ahead in let cut = Inter.DriveAt u client offered cap remaining in
    let law = S.schedule client server blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width raw pc cut in
    let n = min offered (B.length c.pending) in
    let post = T.driven k st client c n cap (min b.per_drive st.world.work_left) (N.Drive client offered cap) q in
    match law with | None -> False | Some (cursor,cuts) ->
      cursor == fst (S.key_next p.cfg raw phase ticks physical ahead) /\
      Dist.expect cuts (test cursor) == G.expect (Inter.until (Pair.pair client server) b k a remaining post.world)
        (Tail.score client server blank (test cursor))) =
  Atlas.KeySchedule.ActivePairSetupSchedule.scheduled client server blank b k a p raw
    (S.Keys phase ticks physical ahead) st u c offered cap remaining q test
