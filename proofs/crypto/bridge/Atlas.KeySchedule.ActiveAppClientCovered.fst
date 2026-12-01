module Atlas.KeySchedule.ActiveAppClientCovered

// Coverage of registered client turns. The miss turn routes an X25519
// read through Core only when the private-generate guard
// (ActivePairPrivateGenerate.matches) accepts the cursor's ServerHello
// transcript. This module shows the guard always accepts for a cursor the
// client actually holds: the transcript is the canonical ClientHello of the
// client's start followed by a parsed (non-retry) ServerHello whose suite
// the client accepted, so Core's parser yields the no-PSK SHA-256 mode and
// the client/server X25519 handle. The ServerHello itself is
// attacker-chosen.

module Carries = Atlas.KeySchedule.ActiveAppClientCarries
module Keyed = Atlas.KeySchedule.ActiveAppClientKeyed
module RT = Atlas.KeySchedule.ActiveAppClientReadTurn
module MT = Atlas.KeySchedule.ActiveAppClientMissTurn
module Primary = Atlas.KeySchedule.ActiveAppClientPrimaryDH
module Route = Atlas.KeySchedule.ActivePairPrivateGenerate
module W = Atlas.KeySchedule.ActivePairOfferWait
module P = Atlas.KeySchedule.ActivePairOfferCoupling
module Steps = Atlas.KeySchedule.ActivePairOfferSteps
module Start = Atlas.KeySchedule.ActivePairStartupGame
module HS = Atlas.KeySchedule.ActiveClientHelloStable
module Derive = Atlas.KeySchedule.ActiveClientDerivationLaw
module Hellos = Atlas.KeySchedule.ActiveClientHellos
module Hello = Atlas.KeySchedule.ClientHello
module CP = Atlas.KeySchedule.Checkpoints
module HP = Atlas.KeySchedule.ActiveHelloParse
module Tr = Atlas.KeySchedule.Transcript
module Bound = Atlas.KeySchedule.ActiveTranscriptBounds
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.Encoding
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module Cr = TLS13.Crypto.Spec
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module M = TLS13.Messages
module Wire = TLS13.Wire.Spec
module B = TLS13.Bytes
module SZ = FStar.SizeT
module SH = TLS13.Wire.Generated.ServerHello
module CH = TLS13.Wire.Generated.ClientHello
module SHB = TLS13.Wire.Generated.ServerHello_body
module G = TLS13.Wire.Generated.Handshake
module RV = TLS13.Wire.Spec.Reveal.Handshake
module LP = LowParse.Spec
module Seq = FStar.Seq
module SP = FStar.Seq.Properties

#set-options "--fuel 1 --ifuel 1 --z3rlimit 20"

// As ActiveClientHellos.retry: a HelloRetryRequest body never parses back
// as a ServerHello behind a ClientHello.
private let retry (ch:CH.clientHello) (sh:SH.serverHello{SHB.HelloRetryRequest? sh.SH.body}) (tail:B.bytes)
  : Lemma (requires CP.parseback (M.ClientHello ch))
    (ensures Tr.hellos (B.append (B.append (Wire.serialize_handshake (M.ClientHello ch))
      (Wire.serialize_handshake (M.ServerHello sh))) tail) == None) =
  let first = Wire.serialize_handshake (M.ClientHello ch) in
  let second = Wire.serialize_handshake (M.ServerHello sh) in
  let suffix = B.append second tail in let full = B.append first suffix in
  Seq.append_assoc first second tail;
  SP.append_slices first suffix;
  SP.append_slices second tail;
  Wire.lemma_parse_handshake_strong_prefix first full (M.ClientHello ch) (B.length first);
  Seq.lemma_eq_elim suffix (B.drop (B.length first) full);
  let wire = G.Body_server_hello sh in
  RV.lemma_serialize_handshake_server_hello sh;
  Seq.lemma_eq_elim second (LP.serialize G.handshake_serializer wire);
  LP.parse_serialize G.handshake_serializer wire;
  (match sh.SH.body with | SHB.HelloRetryRequest b -> Wire.lemma_synth_handshake_msg_server_hello_hrr sh b);
  RV.lemma_ptm_handshake_some second wire M.HelloRetryRequest;
  Wire.lemma_parse_handshake_validated_prefix second wire (B.length second);
  SP.append_slices second B.empty;
  Seq.lemma_eq_elim second (Seq.slice second 0 (B.length second));
  Wire.lemma_parse_handshake_strong_prefix second suffix M.HelloRetryRequest (B.length second)

// The client's ServerHello transcript parses to its canonical ClientHello
// and the received ServerHello, under the no-PSK SHA-256 mode.
let hellos (p:P.profile) (x:W.local) (ep:Ep.local) (o:CS.handshake_start) :
  Lemma (requires Keyed.anchored p x ep /\ Carries.cursor_ok o x /\ W.Received? x.W.progress /\
      TLS13.Spec.StateMachine.Reachability.connection_state_consistent ep.Ep.conn /\
      ep.Ep.conn.CS.cs_model.CS.model_config.CS.config_role == CS.ClientEndpoint)
    (ensures (let W.Received sh raw _ off = x.W.progress in
      off == o /\ raw == RT.hello_of x /\ B.length raw <= Bound.limit /\
      Tr.server_mode sh == Some (TLS.Check.WithoutPSK TLS.Types.SHA256) /\
      (exists (s:CS.handshake_start). CM.valid_start s /\ Start.erase s == o /\
        Tr.hellos raw == Some (CM.client_hello_of_start s,sh) /\
        CS.client_hello_kex (CM.client_hello_of_start s) Cr.KexX25519 == Some o.CS.start_client_key_share_public))) =
  let W.Received sh raw _ off = x.W.progress in
  eliminate exists (c0:Ep.local). P.aligned p x c0 /\ Derive.selected c0 /\ HS.fixed c0.Ep.conn.CS.cs_model ep.Ep.conn.CS.cs_model
  with (
    let h0 = c0.Ep.conn.CS.cs_model.CS.model_handshake in let h = ep.Ep.conn.CS.cs_model.CS.model_handshake in
    assert (Steps.current x.W.progress == Some off);
    assert (Steps.aligned p.P.cfg (SZ.v p.P.network) x c0);
    let Some s = h0.CS.hs_start in
    assert (Start.erase s == off /\ CM.valid_start s);
    assert (h0.CS.hs_server_hello == Some sh /\ h0.CS.hs_client_hello == Some (CM.client_hello_of_start s));
    assert (Corr.transcript_checkpoint_bytes Id.TH_SH h0 == Some raw);
    assert (h.CS.hs_server_hello == Some sh);
    HP.hello_length h0;
    let key = s.CS.start_client_key_share_public in
    Hello.actual s;
    Hello.constructed (Hello.of_start s) key;
    Hello.parseback (Hello.of_start s) key;
    let ch = CM.client_hello_of_start s in
    assert (CP.parseback (M.ClientHello ch) /\ CS.client_hello_kex ch Cr.KexX25519 == Some key);
    assert (key == off.CS.start_client_key_share_public);
    let first = Wire.serialize_handshake (M.ClientHello ch) in
    let second = Wire.serialize_handshake (M.ServerHello sh) in
    assert (raw == B.append first second)
      by (FStar.Tactics.norm [delta_only [`%Corr.transcript_checkpoint_bytes;
            `%Corr.append_handshake_bytes]; iota; zeta]; FStar.Tactics.smt ());
    CP.hello_prefix ch sh Seq.empty;
    Seq.append_empty_r (B.append first second);
    assert (Tr.hellos raw == Some (ch,sh));
    (match sh.SH.body with | SHB.HelloRetryRequest _ -> retry ch sh Seq.empty | _ -> ());
    Hellos.reachable ep.Ep.conn;
    assert (Hellos.supported sh))

// The route guard accepts the cursor's transcript.
let matched (parse:TLS.Check.transcript{Tr.agrees Bound.limit parse})
  (p:P.profile) (x:W.local) (ep:Ep.local) (o:CS.handshake_start) (own peer:Cr.x25519_public) :
  Lemma (requires Keyed.anchored p x ep /\ Carries.cursor_ok o x /\ Primary.coordinates x == Some (own,peer) /\
      TLS13.Spec.StateMachine.Reachability.connection_state_consistent ep.Ep.conn /\
      ep.Ep.conn.CS.cs_model.CS.model_config.CS.config_role == CS.ClientEndpoint)
    (ensures own == o.CS.start_client_key_share_public /\ B.length (RT.hello_of x) <= Bound.limit /\
      Route.matches parse (DH.encode peer) (DH.encode own) (MT.hello_bytes x)) =
  let W.Received sh raw _ off = x.W.progress in
  hellos p x ep o;
  X.bytes_inverse raw;
  assert (parse.TLS.Check.mode (MT.hello_bytes x) == Tr.mode raw);
  assert (parse.TLS.Check.shares (MT.hello_bytes x) == Tr.shares raw);
  TLS.Handles.dh_symmetric (DH.encode own) (DH.encode peer)

module Reg = Atlas.KeySchedule.ActiveAppClientRegistration
module Turn = Atlas.KeySchedule.ActiveAppClientOfferTurn
module KT = Atlas.KeySchedule.ActiveAppClientKeyTurn
module CD = Atlas.KeySchedule.ActiveAppClientDispatch
module PT = Atlas.KeySchedule.ActiveAppClientPrimaryTurn
module ODH = Atlas.KeySchedule.ActiveAppClientOfferDH
module Live = Atlas.KeySchedule.ActiveAppClientLive
module Ph = Atlas.KeySchedule.ActivePairClientSetup
module Cursor = Atlas.KeySchedule.ActivePairOfferCursor
module RW = Atlas.KeySchedule.ActiveAppReplayWalk
module RS = Atlas.KeySchedule.ActiveAppReadSim
module RL = Atlas.KeySchedule.ActiveAppReadLocal
module Cov = Atlas.KeySchedule.ActiveAppClientCoverage
module Total = Atlas.KeySchedule.ActiveAppReplyTotal
module SC = Atlas.KeySchedule.ActiveAppSeedCells
module ClientCP = Atlas.KeySchedule.ActiveClientOfferProjection
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module C = Atlas.KeySchedule.ActiveAppController
module F = Atlas.KeySchedule.ActiveAppFlightCache
module O = Atlas.KeySchedule.ActiveAppOriginWalk
module N = Atlas.KeySchedule.ActiveHandshake
module Lem = TLS13.ConnectionState.Lemmas

// Any client dispatcher that claims the drive makes the walk choose it.
let chosen_of (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n)
  (clock:SZ.t{SZ.v clock > 0}) (parse:TLS.Check.transcript) (d:N.directory) (j:nat) (s:F.state) (a:N.action) :
  Lemma (requires Some? (RT.select rt f clock d j s a) \/ Some? (MT.select rt f clock parse d j s a) \/
      Some? (KT.select f.End.profiles clock j s a) \/ Some? (CD.select f clock j s a))
    (ensures Some? (RW.chosen rt f clock parse d j s a)) = ()

// A P-256 ServerHello whose shared secret the controller cannot compute was
// never derived from: the client's shared secret is the one computed.
private let p256_failed (dh:Atlas.KeySchedule.X25519.functions) (p:P.profile)
  (flight:Atlas.KeySchedule.ActiveClassicalFlight.functions) (x:W.local) (ep:Ep.local) :
  Lemma (requires RT.p256_of flight x == Some None /\ Keyed.anchored p x ep /\
      Some? ep.Ep.conn.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_shared_secret /\
      TLS13.Spec.StateMachine.Reachability.connection_state_consistent ep.Ep.conn /\
      ep.Ep.conn.CS.cs_model.CS.model_config.CS.config_role == CS.ClientEndpoint)
    (ensures False) =
  let W.Received sh raw _ off = x.W.progress in
  eliminate exists (c0:Ep.local). P.aligned p x c0 /\ Derive.selected c0 /\ HS.fixed c0.Ep.conn.CS.cs_model ep.Ep.conn.CS.cs_model
  with (
    let h0 = c0.Ep.conn.CS.cs_model.CS.model_handshake in let h = ep.Ep.conn.CS.cs_model.CS.model_handshake in
    assert (Steps.current x.W.progress == Some off);
    assert (Steps.aligned p.P.cfg (SZ.v p.P.network) x c0);
    assert (Some? h0.CS.hs_start);
    assert (h0.CS.hs_server_hello == Some sh);
    assert (h.CS.hs_server_hello == Some sh /\ h.CS.hs_start == h0.CS.hs_start);
    ODH.secret p x c0 flight dh None;
    Lem.lemma_consistent_shared_secret_stable_client_x25519_projection ep.Ep.conn)

private let take_length (bs:B.bytes) (k:nat{k <= B.length bs}) : Lemma (B.length (B.take k bs) == k) = ()

// An offer-stage client: a live cursor always has a next step, and a
// received ServerHello is a P-256 derivation, an X25519 probe or a refusal.
private let offering (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n)
  (clock:SZ.t{SZ.v clock > 0}) (j:nat) (s:F.state) (id offered cap:nat) :
  Lemma (requires (match Reg.registration clock id s.F.base with | None -> False | Some (c,img) ->
      match Turn.replay (f.End.profiles c.Reg.name) id c.Reg.start (Some img) s.F.base.C.log with
      | None -> False | Some v -> Live.shaped (Keyed.Offering v)))
    (ensures Some? (CD.select f clock j s (N.Drive id offered cap))) =
  let Some (c,img) = Reg.registration clock id s.F.base in
  let p = f.End.profiles c.Reg.name in
  let Some v = Turn.replay p id c.Reg.start (Some img) s.F.base.C.log in
  match v.Turn.cursor.W.progress with
  | W.Prefix (Cursor.Live phase ticks offer) ->
    take_length v.Turn.pending (min offered (B.length v.Turn.pending));
    assert (Some? (Turn.advance p v offered cap))
  | W.Received sh _ _ _ ->
    (match CS.server_hello_kex sh with
     | Some (|Cr.KexP256,_|) -> assert (Some? (Reg.alternate f.End.profiles f.End.hello clock id s.F.base))
     | Some (|Cr.KexX25519,_|) -> assert (Some? (PT.primary f.End.profiles f.End.x clock id s.F.base))
     | None -> assert (Reg.refusal f.End.profiles clock id s.F.base))

#push-options "--z3rlimit 100"
// A registered client with a shaped stage: every drive is claimed by an
// exact client dispatcher. Reads are served from the cache or Core
// (X25519) or from the controller's own P-256 secret.
let registered (#pub:N.public_setup) (#time:SZ.t) (rt:RS.tools)
  (f:End.parameters pub time Bound.limit{RL.host_bound <= f.End.names}) (clock:SZ.t{SZ.v clock > 0})
  (e:C.setup{Atlas.KeySchedule.X25519.realizes e.C.dh /\ Tr.agrees Bound.limit e.C.parse})
  (z:O.state e{KT.tracks e f.End.profiles clock z}) (id offered cap:nat) :
  Lemma (requires (forall (name:B.bytes). Cov.premises (f.End.profiles name)) /\
      (match KT.stage f.End.profiles clock id (F.control e z).F.base with Some st -> Live.shaped st | None -> False))
    (ensures Some? (RW.chosen rt f clock e.C.parse e.C.kernel.N.credentials e.C.index (F.control e z) (N.Drive id offered cap))) =
  let s = F.control e z in let st = fst (fst z) in let w = st.Atlas.KeySchedule.ActiveChronology.world in
  let a = N.Drive id offered cap in
  let d = e.C.kernel.N.credentials in
  let Some (c,img) = Reg.registration clock id s.F.base in
  let Some o = Reg.offer_at id s.F.base.C.offers in
  let p = f.End.profiles c.Reg.name in
  assert (s.F.base == C.observed e.C.index st);
  assert (Keyed.tracks p id c.Reg.start (Some (Keyed.Offering img)) w);
  let Some stg = Keyed.replay p id c.Reg.start (Some (Keyed.Offering img)) s.F.base.C.log in
  Carries.registered p clock id c o s.F.base.C.log;
  assert (Carries.carries o (Some stg));
  let Some cell = w.N.at id in
  assert (Keyed.agrees p (Some stg) (Some cell));
  match stg with
  | Keyed.Offering v ->
    Keyed.replay_lower p id c.Reg.start (Some img) s.F.base.C.log;
    offering f clock e.C.index s id offered cap;
    chosen_of rt f clock e.C.parse d e.C.index s a
  | Keyed.Keyed _ _ _ _ ->
    assert (Some? (KT.select f.End.profiles clock e.C.index s a));
    chosen_of rt f clock e.C.parse d e.C.index s a
  | Keyed.Reading x raw rd q0 trail ->
    let ep = cell.N.local in
    assert (Keyed.anchored p x ep /\ ClientCP.domain N.Client ep /\ Keyed.simulated p stg cell);
    assert (HS.entered ep.Ep.conn.CS.cs_model);
    eliminate exists (g:Atlas.KeySchedule.ActivePairJointState.reading). g.Atlas.KeySchedule.ActivePairJointState.profile == p /\
      Keyed.schedule_of cell.N.local == Some (g.Atlas.KeySchedule.ActivePairJointState.alg,g.Atlas.KeySchedule.ActivePairJointState.ks) /\
      (match Keyed.sim rt p g.Atlas.KeySchedule.ActivePairJointState.alg g.Atlas.KeySchedule.ActivePairJointState.ks rd q0 trail with
       | None -> True | Some (r,qq) -> RS.held g r cell.N.local /\ cell.N.pending == qq) /\
      Keyed.followed g (Keyed.after rt p g.Atlas.KeySchedule.ActivePairJointState.alg g.Atlas.KeySchedule.ActivePairJointState.ks rd q0 trail) cell /\
      Keyed.whole rt p g.Atlas.KeySchedule.ActivePairJointState.alg g.Atlas.KeySchedule.ActivePairJointState.ks rd q0 trail
    with (
      assert (Some? ep.Ep.conn.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_shared_secret);
      let W.Received sh _ _ _ = x.W.progress in
      hellos p x ep o;
      match CS.server_hello_kex sh with
      | Some (|Cr.KexX25519,peer|) ->
        let Some (own,_) = Primary.coordinates x in
        matched e.C.parse p x ep o own peer;
        assert (Some? (MT.miss f clock id s));
        assert (Some? (MT.select rt f clock e.C.parse d e.C.index s a));
        chosen_of rt f clock e.C.parse d e.C.index s a
      | Some (|Cr.KexP256,_|) ->
        (match RT.p256_of f.End.hello x with
         | Some None -> p256_failed e.C.dh p f.End.hello x ep
         | Some (Some k) ->
           let ko = RT.cache_keys rt f.End.hello id s in
           let kco = RT.cache_client_keys rt f.End.hello id s in
           let Some kk = ko x in let Some kc = kco x in
           RT.committed rt e p f.End.hello z id x ep kk;
           Total.replayed rt f d c.Reg.name id offered cap x raw rd q0 trail cell (fst kk) (snd kk) kc ko kco;
           assert (Some? (RT.select rt f clock d e.C.index s a));
           chosen_of rt f clock e.C.parse d e.C.index s a))
#pop-options

module T = Atlas.KeySchedule.ActiveChronology
module Tracks = Atlas.KeySchedule.ActiveAppClientTracks
module Client = Atlas.KeySchedule.ActiveAppClientReplay

// Every live client cell is either still fresh (served by the startup
// route) or registered with a shaped stage (claimed by a client dispatcher).
let client (#pub:N.public_setup) (#time:SZ.t) (rt:RS.tools)
  (f:End.parameters pub time Bound.limit{RL.host_bound <= f.End.names}) (clock:SZ.t{SZ.v clock > 0})
  (e:C.setup{Atlas.KeySchedule.X25519.realizes e.C.dh /\ Tr.agrees Bound.limit e.C.parse})
  (z:O.state e) (id offered cap:nat) :
  Lemma (requires (forall (name:B.bytes). Cov.premises (f.End.profiles name)) /\
      Tracks.ok f.End.profiles clock (fst (fst z)) /\ Live.live f.End.profiles clock (fst (fst z)) /\
      (match (fst (fst z)).T.world.N.at id with Some c -> c.N.live /\ c.N.side == N.Client | None -> False))
    (ensures Some? (Client.fresh id (F.control e z).F.base.C.log) \/
      Some? (RW.chosen rt f clock e.C.parse e.C.kernel.N.credentials e.C.index (F.control e z) (N.Drive id offered cap))) =
  let st = fst (fst z) in
  KT.registration e f.End.profiles clock z;
  assert (Live.live_w f.End.profiles clock (Tracks.offers st) st.T.world id);
  assert (Tracks.entry f.End.profiles clock st id);
  assert ((F.control e z).F.base == C.observed e.C.index st);
  if Some? (Client.fresh id st.T.world.N.public_log) then () else (
    let Some cut = Reg.cut_at id st.T.world.N.public_log in
    let Some v = Reg.offer_at id (Tracks.offers st) in
    registered rt f clock e z id offered cap)
