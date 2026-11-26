module Atlas.KeySchedule.ActiveStartupOrigin

module N = Atlas.KeySchedule.ActiveHandshake
module Client = Atlas.KeySchedule.ActiveClientSession
module J = Atlas.KeySchedule.ActiveClientJournal
module Q = Atlas.KeySchedule.ActiveClientQuantum
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module H = TLS13.Impl.Client.HandshakeTrace
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module SP = TLS13.Impl.Client.StartPreservation
module HL = TLS13.Impl.Handle.Local
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module BS = Common.BufferedStream
module L = FStar.List.Tot

let stored (x:CS.connection_state) = x.cs_model.model_handshake.hs_start

let sampled (s:H.step) (v:CS.handshake_start) =
  match s.action with
  | H.Local r _ _ -> r.ready_local_processed /\ r.ready_local_action.next_local_kind == CT.LocalStartHandshake /\
    r.ready_local_resp.status == CT.StepOk /\ stored s.after == Some v /\
    HL.startup_response s.before s.after r.ready_local_resp (CLH.start_draws v) /\
    s.final_history == L.append s.history (CLH.start_draws v)
  | _ -> False

let changed (s:H.step{H.valid s}) : Lemma (requires stored s.before <> stored s.after)
  (ensures TLS13.Impl.ConnectionState.Queries.client_start_ready s.before /\
    Some? (stored s.after) /\ sampled s (Some?.v (stored s.after))) =
  match s.action with
  | H.Drained -> SP.drained s.before s.after
  | H.Network n0 n a0 a op ->
    (match op.completed_drive_outcome with
     | BS.DriveYield v _ _ _ | BS.DriveReject v _ _ ->
       let rd = v.DS.buffered_network_read in
       SP.network s.before s.after rd.network_read_buffer_resp (FStar.Ghost.reveal rd.network_read_prefix) n0 n a0 a
     | _ -> ())
  | H.Local r net app ->
    if r.ready_local_processed then
      if r.ready_local_action.next_local_kind = CT.LocalStartHandshake then
        eliminate exists ds. s.final_history == L.append s.history ds /\ HL.startup_response s.before s.after r.ready_local_resp ds
        with (match r.ready_local_resp.status with
          | CT.StepOk ->
            eliminate exists (v:CS.handshake_start). s.after == TLS13.Impl.ConnectionState.Model.started_handshake_state s.before v /\
              TLS13.Impl.ConnectionState.Model.can_start_handshake s.before v /\
              Some? v.start_client_hybrid_private == TLS13.KEX.client_offers_hybrid /\
              (not TLS13.KEX.client_offers_hybrid ==> v.start_client_hybrid_public == CS.start_hybrid_absent) /\
              ds == CLH.start_draws v /\ CLH.successful_draws ds with ()
          | _ -> ())
      else
        eliminate exists payload. CT.local_event_end_to_end_correct s.before s.after r.ready_local_resp
          r.ready_local_action.next_local_kind payload net app
        with (SP.local s.before s.after r.ready_local_resp r.ready_local_action.next_local_kind payload net app)

let receipt (x:CS.connection_state) (#n #cap:nat) (q:N.quantum CS.connection_state N.Client n cap)
  : Lemma (requires Client.action x q /\ stored x <> stored q.local')
    (ensures TLS13.Impl.ConnectionState.Queries.client_start_ready x /\ Some? (stored q.local') /\ (exists (s:H.step). H.valid s /\ s.before == x /\ s.after == q.local' /\
      sampled s (Some?.v (stored q.local')))) =
  eliminate exists (s:H.step). H.valid s /\ J.exact s.before /\ J.exact s.after /\
    s.before == x /\ s.after == q.local' /\ Q.new_milestones s == q.milestones
  with (changed s;
    introduce exists (op:H.step). H.valid op /\ op.before == x /\ op.after == q.local' /\
      sampled op (Some?.v (stored q.local')) with s and ())

module Cut = Atlas.KeySchedule.ActiveCut
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Start = Atlas.KeySchedule.ActiveSessionStart
module Proj = Atlas.KeySchedule.ActiveTraceProjection

let at (i:N.sid) (v:CS.handshake_start) (t:Cut.tick CS.connection_state) =
  match t with
  | Cut.Ran j c _ _ _ q -> j == i /\ c.side == N.Client /\ stored c.local == None /\
      (exists (s:H.step). H.valid s /\ s.before == c.local /\ s.after == q.local' /\ sampled s v)
  | _ -> False

let rec locate (k:N.kernel CS.connection_state{forall name. stored (k.init_client name) == None})
  (i:N.sid) (ts:list (Cut.tick CS.connection_state)) (v:CS.handshake_start)
  : Lemma (requires Start.firsts k ts /\ Chain.chain ts /\ Proj.steps Client.contract ts /\
    (match Chain.last i ts with | Some (N.Client,_,x,_) -> stored x == Some v | _ -> False))
    (ensures exists later t past. ts == L.append later (t::past) /\ at i v t) (decreases ts) =
  match ts with
  | [] -> false_elim ()
  | t::prior ->
    let keep (_:unit{match Chain.last i prior with | Some (N.Client,_,x,_) -> stored x == Some v | _ -> False})
      : Lemma (exists later a past. ts == L.append later (a::past) /\ at i v a) =
      locate k i prior v;
      eliminate exists later a past. prior == L.append later (a::past) /\ at i v a with (
        introduce exists l b p. ts == L.append l (b::p) /\ at i v b with (t::later) a past and ()) in
    match t with
    | Cut.Quiet _ -> keep ()
    | Cut.Ran j c _ _ _ q ->
      if i <> j then keep () else if stored c.local <> stored q.local' then (
        receipt c.local q;
        introduce exists l b p. ts == L.append l (b::p) /\ at i v b with [] t prior and ())
      else (
        (match Chain.last i prior with
         | None -> eliminate exists name. Start.from k c name with
             (match N.lookup name k.credentials with | None | Some _ -> ())
         | Some _ -> ());
        keep ())

module Replay = Atlas.KeySchedule.ActiveStartupReplay
module Prediction = Atlas.KeySchedule.ActiveClientPrediction
module HR = Atlas.KeySchedule.ActiveHelloReceipt
module SH = TLS13.Impl.Server.HandshakeTrace
module CM = TLS13.Impl.ConnectionState.Model

let flight_nonce (sid:N.sid) (s:SH.step) (t:Cut.tick CS.connection_state) (v:CS.handshake_start)
  : Lemma (requires HR.matches sid s t /\ Some? (HR.emitted t) /\
    s.after.cs_model.model_handshake.hs_client_hello == Some (CM.client_hello_of_start v))
    (ensures Prediction.candidate t == Some v.start_client_random) =
  match t with | Cut.Quiet _ -> false_elim () | Cut.Ran _ _ _ _ _ _ -> ()

// Work backwards from the client state to the matching server receipt.
// A server tick cannot update this client; any intervening installation
// of this same start would have tripped the nonce-prediction monitor.
let rec before_server (k:N.kernel CS.connection_state{forall name. stored (k.init_client name) == None})
  (i:N.sid) (later:list (Cut.tick CS.connection_state)) (server:Cut.tick CS.connection_state)
  (past:list (Cut.tick CS.connection_state)) (v:CS.handshake_start)
  : Lemma (requires Prediction.candidate server == Some v.start_client_random /\
    (let ts = L.append later (server::past) in
     not (Replay.predicted ts) /\ Start.firsts k ts /\ Chain.chain ts /\ Proj.steps Client.contract ts /\
     (match Chain.last i ts with | Some (N.Client,_,x,_) -> stored x == Some v | _ -> False)))
    (ensures exists mid t older. past == L.append mid (t::older) /\ at i v t) (decreases later) =
  match later with
  | [] ->
    (match server with
     | Cut.Quiet _ -> false_elim ()
     | Cut.Ran j c _ _ _ _ -> assert (c.side == N.Server /\ i <> j));
    locate k i past v
  | t::tail ->
    let older = L.append tail (server::past) in
    (match t with
     | Cut.Quiet _ -> ()
     | Cut.Ran j c _ _ _ q ->
       if i = j then (
         (if stored c.local <> stored q.local' then (
           receipt c.local q;
           assert (Replay.started t == Some v.start_client_random);
           Replay.reverse_order [] tail past t server v.start_client_random;
           false_elim ()));
         match Chain.last i older with
         | None -> eliminate exists name. Start.from k c name with
             (match N.lookup name k.credentials with | None | Some _ -> ())
         | Some _ -> ()));
    before_server k i tail server past v

module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module D = SSProve.Distribution
module Queries = TLS13.Impl.ConnectionState.Queries

let startup_phase (k:N.kernel E.local) = forall (x:E.local) h bytes cap work.
  Queries.client_start_ready x.conn ==> Replay.dispatch k N.Client x h bytes cap work

let dispatch (k:N.kernel E.local{Proj.implements k E.project Client.contract /\ startup_phase k})
  (role:N.role) (x:E.local) (h:N.rng_history) (bytes:B.bytes) (cap work:nat)
  : Lemma (Replay.dispatch k role x h bytes cap work) =
  let d = k.drive role x h bytes cap work in
  match role with
  | N.Server -> D.supported_all d (Replay.frame role x)
  | N.Client ->
    if Queries.client_start_ready x.conn then
      eliminate forall (ep:E.local) hist input c w. Queries.client_start_ready ep.conn ==>
        Replay.dispatch k N.Client ep hist input c w with x h bytes cap work
    else (
      Proj.implementation_at E.project Client.contract k role x h bytes cap work;
      let ok (q:N.quantum E.local role (B.length bytes) cap) =
        Client.contract role x.conn h bytes cap work (Proj.quantum E.project q) in
      let one (q:N.quantum E.local role (B.length bytes) cap) : Lemma (ok q ==> Replay.frame role x q) =
        if ok q && stored x.conn <> stored q.local'.conn then receipt x.conn (Proj.quantum E.project q) in
      FStar.Classical.forall_intro one;
      D.supported_mono d (fun q -> Client.contract role (E.project x) h bytes cap work (Proj.quantum E.project q))
        (Replay.frame role x))

open FStar.Real
module T = Atlas.KeySchedule.ActiveChronology
module G = Atlas.KeySchedule.ActiveGhostScore
module Loss = Atlas.KeySchedule.ActiveSchedulerLoss

let security (b:N.limits) (k:N.kernel E.local{Proj.implements k E.project Client.contract /\ startup_phase k})
  (a:N.strategy) : Lemma (G.probability (T.experiment b k a) Replay.alarm <=.
    of_int (Loss.pairs 0 b.actions) *. SSProve.Word.point_mass 256) =
  introduce forall (st:T.state E.local) (i:N.sid) (offered cap:nat) (c:N.cell E.local).
    T.invariant k st /\ L.length st.past < b.actions /\ st.world.at i == Some c /\ c.live /\
      cap <= st.world.output_left /\ st.world.work_left > 0 ==>
      Replay.dispatch k c.side c.local st.world.rng (B.take (min offered (B.length c.pending)) c.pending) cap (min b.per_drive st.world.work_left)
  with (dispatch k c.side c.local st.world.rng (B.take (min offered (B.length c.pending)) c.pending) cap (min b.per_drive st.world.work_left));
  Replay.security b k a
