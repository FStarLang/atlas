module Atlas.KeySchedule.ActivePairOfferSteps

module O = Atlas.KeySchedule.ActivePairOfferCursor
module W = Atlas.KeySchedule.ActivePairOfferWait
module V = Atlas.KeySchedule.ActivePairOfferView
module P = Atlas.KeySchedule.ActivePairReceiveState
module Read = Atlas.KeySchedule.ActivePairOfferRead
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Start = Atlas.KeySchedule.ActivePairStartupGame
module Init = Atlas.KeySchedule.ActiveClientStart
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module K = Atlas.KeySchedule.ActiveClientClock
module B = TLS13.Bytes
module SZ = FStar.SizeT
module N = Atlas.KeySchedule.ActiveHandshake
module Rec = TLS13.Record.Spec
module Reach = TLS13.Spec.StateMachine.Reachability
module X = Atlas.KeySchedule.X25519
module H = Atlas.KeySchedule.ClientHelloSampling
module RT = TLS13.Crypto.RandomTrace
module Ser = Atlas.KeySchedule.HelloSerializer
module Rd = Atlas.KeySchedule.ActiveClientRecord
module G = Atlas.KeySchedule.ActiveFragment
module In = Atlas.KeySchedule.ActiveClientIngress
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers

#set-options "--z3rlimit 10"

let current (v:W.progress) = match v with
  | W.Prefix (O.Live _ _ offer) | W.Received _ _ _ offer -> Some offer
  | W.Prefix O.Closed -> None

let aligned (cfg:CS.connection_config) (network:nat) (v:W.local) (x:E.local) =
  x.ahead == v.ahead /\ x.physical == v.physical /\
  (match current v.progress with | None -> E.Client? x.pc /\ E.status x.pc == N.Failure
   | Some offer ->
     E.synchronized x /\ Reach.connection_state_consistent x.conn /\
     x.conn.cs_model.model_handshake.hs_keys == (CS.initial cfg).cs_model.model_handshake.hs_keys /\
     x.conn.cs_model.model_config == cfg /\ x.conn.cs_model.model_record.record_read == Rec.initial_direction_state /\
     (match x.conn.cs_model.model_handshake.hs_start with | None -> False | Some s ->
       Start.erase s == offer /\ Some? s.start_client_key_share_private /\
       CS.handshake_start_key_share_consistent s /\ s.start_server_name == cfg.config_server_name /\
       s.start_cipher_suites == cfg.config_cipher_suites /\ s.start_signature_schemes == cfg.config_signature_schemes /\
       s.start_client_hybrid_private == None /\ s.start_client_hybrid_public == CS.start_hybrid_absent /\
       (match v.progress with | W.Prefix (O.Live phase ticks _) ->
         O.cursor (O.Live phase ticks offer) x /\ SZ.fits ticks /\ P.view x.conn == V.projection cfg phase /\
         x.conn.cs_model.model_handshake.hs_server_hello == None /\
         (O.ReadBeforeOffer? phase ==> network < 1766) /\
         (not (V.sent phase) /\ 1766 <= network ==> x.conn == CM.started_handshake_state (CS.initial cfg) s) /\
         (V.sent phase ==> Corr.transcript_checkpoint_bytes Id.TH_CH x.conn.cs_model.model_handshake == Some (V.transcript phase) /\
           x.conn.cs_model.model_handshake.hs_client_hello == Some (CM.client_hello_of_start s) /\ CM.valid_start s)
        | W.Received sh raw ticks _ ->
          x.pc == E.Client (K.Tick ticks) /\ SZ.fits ticks /\
          x.conn.cs_model.model_handshake.hs_server_hello == Some sh /\
          Corr.transcript_checkpoint_bytes Id.TH_SH x.conn.cs_model.model_handshake == Some raw /\
          x.conn.cs_model.model_handshake.hs_client_hello == Some (CM.client_hello_of_start s) /\ CM.valid_start s /\
          (W.prior cfg v).projection == Some (P.view x.conn)
        | _ -> False)))

let started (cfg:CS.connection_config) (ticks:pos{SZ.fits ticks})
  (ep:Start.endpoint ticks{ep.conn == CS.initial cfg}) (f:X.functions{X.realizes f})
  (p:H.p256_public_function{H.realizes_p256 p}) (random seed aux:Init.draw) (network av cap:nat) :
  Lemma (let o = Start.issued p cfg random (Atlas.KeySchedule.ActiveFocusedStartup.pk f seed) aux in
    let q = E.retain ep (Init.issue f p ep.conn ticks av cap random seed aux) in
    aligned cfg network {progress=W.Prefix (O.start o ticks);physical=ep.physical;ahead=ep.ahead} q.local') =
  O.started ticks ep f p random seed aux av cap;
  match random,seed,aux with | Some r,Some sk,Some a ->
    let s = Init.start f p cfg r sk a in V.before cfg s O.StartupDrain;
    Init.response f p ep.conn random seed aux;
    CM.lemma_started_handshake_state_evolves ep.conn s;
    let q = E.retain ep (Init.issue f p ep.conn ticks av cap random seed aux) in
    assert (q.local'.conn == CM.started_handshake_state ep.conn s);
    assert (Reach.connection_state_consistent q.local'.conn);
    let o = Start.issued p cfg random (Atlas.KeySchedule.ActiveFocusedStartup.pk f seed) aux in
    Atlas.KeySchedule.DH.roundtrip (f.public sk);
    assert (o.offer == Some (Start.erase s));
    FStar.Seq.lemma_eq_elim B.empty FStar.Seq.empty;
    FStar.Seq.append_empty_r ep.conn.cs_wire_log.raw_received;
    assert (q.local'.conn.cs_wire_log.raw_received == ep.conn.cs_wire_log.raw_received);
    assert (E.synchronized q.local')
  | _,_,_ -> ()

let live (phase:O.phase) (ticks:pos) (offer:CS.handshake_start) (x:E.local) : W.local =
  {progress=W.Prefix (O.Live phase ticks offer);physical=x.physical;ahead=x.ahead}

private let advance (cfg:CS.connection_config) (network:nat)
  (phase:Read.phase) (ticks:pos) (offer:CS.handshake_start)
  (x:E.local{aligned cfg network (live phase ticks offer x) x})
  (out:Read.result{Read.bounded ticks out}) (y:E.local) :
  Lemma (requires y.physical == out.physical /\ y.ahead == out.ahead /\ y.pc == E.Client out.pc /\
    Reach.connection_state_consistent y.conn /\ (TLS13.Impl.Client.Types.connection_control_not_failed y.conn ==> E.synchronized y) /\
    Read.matches x.conn y.conn out)
    (ensures aligned cfg network {progress=W.after_read phase offer ticks out;physical=out.physical;ahead=out.ahead} y) =
  let Some s = x.conn.cs_model.model_handshake.hs_start in
  assert (Start.erase s == offer);
  assert (O.cursor (O.Live phase ticks offer) x);
  match out.pc,out.step with
  | K.Stop why,Read.Stopped -> assert (E.status y.pc == N.Failure)
  | K.Tick n,Read.Again ->
    assert (y.conn.cs_model == x.conn.cs_model);
    assert (SZ.fits n);
    (match phase with | O.ReadBeforeOffer | O.ReadHello _ -> assert (E.synchronized y))
  | K.Tick n,Read.Peer sh raw ->
    assert (SZ.fits n);
    (match phase with | O.ReadBeforeOffer -> false_elim () | O.ReadHello _ -> assert (E.synchronized y))

let reading (cfg:CS.connection_config{cfg.config_role == CS.ClientEndpoint}) (network:nat)
  (phase:Read.phase) (ticks:pos) (offer:CS.handshake_start)
  (x:E.local{aligned cfg network (live phase ticks offer x) x})
  (p:G.parser{G.parses 16640 p}) (f:Rd.opener{Rd.opens In.capacity Rec.initial_direction_state f})
  (h:RT.trace) (input:B.bytes) (width:nat -> nat) (other:SZ.t{SZ.v other > 0}) (net app:B.bytes) (cap:nat) :
  Lemma (E.reads x /\
    (let q = E.read x h input cap width other net app in
     let used,out = Read.receive cfg phase offer ticks x.physical x.ahead input width f in
     q.milestones == [] /\ q.consumed == used /\ q.outcome == K.public_status out.pc /\
     aligned cfg network {progress=W.after_read phase offer ticks out;physical=out.physical;ahead=out.ahead} q.local')) =
  let Some s = x.conn.cs_model.model_handshake.hs_start in
  (match phase with | O.ReadBeforeOffer | O.ReadHello _ -> assert (E.reads x));
  Read.exact cfg phase s ticks x p f h input width other net app cap;
  let _,out = Read.receive cfg phase offer ticks x.physical x.ahead input width f in
  let q = E.read x h input cap width other net app in
  assert (q.local'.physical == out.physical /\ q.local'.ahead == out.ahead /\ q.local'.pc == E.Client out.pc);
  assert (Read.matches x.conn q.local'.conn out);
  advance cfg network phase ticks offer x out q.local'

private let probed (cfg:CS.connection_config) (network:nat) (ticks:pos) (offer:CS.handshake_start)
  (phase:O.phase{O.Probe? phase \/ (O.OfferWrite? phase /\ network < 1766)})
  (x:E.local{aligned cfg network (live phase ticks offer x) x})
  (y:E.local{y.pc == E.Client (K.Read ticks) /\ y.conn == x.conn /\ y.ahead == x.ahead /\ y.physical == x.physical}) :
  Lemma (aligned cfg network (live (match phase with | O.Probe raw -> O.ReadHello raw | _ -> O.ReadBeforeOffer) ticks offer y) y) =
  match phase with | O.Probe _ | O.OfferWrite -> ()

let output (cfg:CS.connection_config{cfg.config_role == CS.ClientEndpoint})
  (ser:Ser.client_serializer{Ser.client_agrees cfg ser}) (network:SZ.t)
  (phase:O.phase{not (O.ReadBeforeOffer? phase || O.ReadHello? phase)}) (ticks:pos) (offer:CS.handshake_start)
  (x:E.local{aligned cfg (SZ.v network) (live phase ticks offer x) x})
  (h:RT.trace) (av cap:nat) :
  GTot (q:N.quantum E.local N.Client av cap{q.outcome == E.status q.local'.pc /\ q.consumed == 0 /\ q.draws == [] /\ q.milestones == [] /\
    (match O.drive cfg ser (SZ.v network) cap (O.Live phase ticks offer) with | None -> False | Some d ->
      d.reply == N.Output q.emitted q.outcome /\
      aligned cfg (SZ.v network) {(live phase ticks offer x) with progress=W.Prefix d.post} q.local')}) =
  let len = SZ.v network in
  match phase with
  | O.StartupDrain | O.OfferDrain _ ->
    O.drained_exact x h ticks offer phase av cap;
    let q = E.client_drain x h av cap in
    (match Atlas.KeySchedule.ActiveClientJournal.journal x.conn with | Some (_,None) | Some (_,Some _) | None -> ());
    if ticks > 1 then assert (SZ.fits (ticks-1)); q
  | O.Probe raw ->
    O.probe_exact x h ticks offer raw len av cap;
    let q = E.client_probe x h len av cap in probed cfg len ticks offer phase x q.local'; q
  | O.OfferWrite ->
    if len < 1766 then (O.no_room cfg ser ticks offer x h len av cap;
      let q = E.client_probe x h len av cap in probed cfg len ticks offer phase x q.local'; q)
    else (
      let Some s = x.conn.cs_model.model_handshake.hs_start in
      O.written cfg ser s ticks x h network av cap;
      let q = E.client_hello x h network av cap in
      let after,wire,ok = Atlas.KeySchedule.ActiveClientHelloWrite.state_wire x.conn len in
      assert (q.local'.conn == after);
      let Some d = O.drive cfg ser len cap (O.Live phase ticks offer) in
      if q.outcome = N.Running then (
        let raw = after.cs_model.model_handshake.hs_transcript in
        assert (d.post == O.Live (O.OfferDrain raw) ticks offer);
        assert (after == CM.sent_client_hello_state x.conn (CM.client_hello_of_start s) wire);
        V.after cfg s wire (O.OfferDrain raw);
        let msg = TLS13.Wire.Spec.serialize_handshake (TLS13.Messages.ClientHello (CM.client_hello_of_start s)) in
        FStar.Seq.lemma_eq_elim B.empty FStar.Seq.empty; FStar.Seq.append_empty_l msg;
        assert (Corr.transcript_checkpoint_bytes Id.TH_CH after.cs_model.model_handshake == Some raw);
        assert (aligned cfg len (live (O.OfferDrain raw) ticks offer q.local') q.local'))
      else assert (d.post == O.Closed);
      q)

module I = Atlas.KeySchedule.ActivePairInterleaving
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Mask = Atlas.KeySchedule.ActivePairStartupCommit
module T = Atlas.KeySchedule.ActiveChronology
module Commit = Atlas.KeySchedule.ActivePairClientCommit

let native (cfg:CS.connection_config{cfg.config_role == CS.ClientEndpoint}) (ser:Ser.client_serializer{Ser.client_agrees cfg ser})
  (network:SZ.t) (phase:O.phase) (ticks:pos) (offer:CS.handshake_start)
  (x:E.local{aligned cfg (SZ.v network) (live phase ticks offer x) x})
  (parser:G.parser{G.parses 16640 parser}) (f:Rd.opener{Rd.opens In.capacity Rec.initial_direction_state f})
  (h:RT.trace) (input:B.bytes) (cap:nat) (width:nat -> nat) (other:SZ.t{SZ.v other > 0}) (net app:B.bytes) :
  GTot (q:N.quantum E.local N.Client (B.length input) cap{q.outcome == E.status q.local'.pc /\ q.draws == [] /\ q.milestones == [] /\
    (match W.turn cfg ser (SZ.v network) cap width f input (live phase ticks offer x) with | None -> False | Some (v,op) ->
      aligned cfg (SZ.v network) v q.local' /\ (match op with
        | W.Output r -> q.consumed == 0 /\ q.milestones == [] /\ r == N.Output q.emitted q.outcome
        | W.Input used status -> q.emitted == B.empty /\ q.consumed == used /\ q.outcome == status))}) =
  if O.ReadBeforeOffer? phase || O.ReadHello? phase then (
    reading cfg (SZ.v network) phase ticks offer x parser f h input width other net app cap;
    (match phase with | O.ReadBeforeOffer -> assert_norm (O.drive cfg ser (SZ.v network) cap (O.Live O.ReadBeforeOffer ticks offer) == None)
     | O.ReadHello raw -> assert_norm (O.drive cfg ser (SZ.v network) cap (O.Live (O.ReadHello raw) ticks offer) == None));
    E.read x h input cap width other net app)
  else output cfg ser network phase ticks offer x h (B.length input) cap

let committed (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (st:T.state E.local)
  (u:N.world E.local{I.agrees (Mask.mask client) (Mon.erase st.world) u})
  (c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client}) (offered:nat)
  (cap:nat{cap <= st.world.output_left}) (op:W.operation (min offered (B.length c.pending)))
  (q:N.quantum E.local N.Client (min offered (B.length c.pending)) cap) :
  Lemma (requires q.draws == [] /\ (match op with | W.Output r ->
    q.consumed == 0 /\ q.milestones == [] /\ r == N.Output q.emitted q.outcome
    | W.Input used status -> q.emitted == B.empty /\ q.consumed == used /\ q.outcome == status))
    (ensures (Some? (u.at client) /\ (Some?.v (u.at client)).pending == c.pending /\
      (let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
       let after = T.driven k st client c n cap work (N.Drive client offered cap) q in
       I.agrees (Mask.mask client) (Mon.erase after.world)
         (W.commit b client blank u (Some?.v (u.at client)) offered cap op)))) =
  assert (I.slot true (Some c) (u.at client));
  match op with
  | W.Output r -> Mask.frame b k st client u blank c offered cap q; FStar.List.Tot.Properties.append_l_nil u.rng
  | W.Input used status ->
    let mask = Atlas.KeySchedule.ActivePairFlightSuffix.pair client client in
    assert (I.agrees mask (Mon.erase st.world) u);
    Commit.frame client client b k st u blank c offered cap q
