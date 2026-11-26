module Atlas.KeySchedule.ActiveServerStartupInstance

module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveServerClock
module Start = Atlas.KeySchedule.ActiveServerStart
module CM = TLS13.Impl.ConnectionState.Model
module CS = TLS13.Spec.StateMachine
module R = TLS13.Impl.ConnectionState.Repr
module Bounds = TLS13.Impl.ConnectionState.Bounds
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module B = TLS13.Bytes
module SZ = FStar.SizeT
module D = SSProve.Distribution
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Sign = Atlas.KeySchedule.ActiveSigningSource

let select (x:E.local) =
  let cfg = x.conn.cs_model.model_config in
  match x.pc,cfg.config_server with
  | E.Server (K.Tick ticks),Some sc ->
    ticks > 0 && cfg.config_role = CS.ServerEndpoint && x.conn = CS.initial cfg &&
    B.length sc.CS.server_certificate_chain <= Bounds.max_server_certificate_chain_len &&
    B.length x.physical = 0 && B.length x.ahead = 0
  | _ -> false

let provisioned (fuel:SZ.t{SZ.v fuel > 0}) (cred:N.credential{B.length cred.identity <= Bounds.max_server_certificate_chain_len}) :
  Lemma (select (Init.server fuel cred.identity)) =
  Init.allocation fuel cred;
  let cfg = R.server_connection_config cred.identity cred.identity in
  let ep = E.initial_server cfg fuel in
  assert (ep.pc == E.Server (K.Tick (SZ.v fuel)) /\ ep.conn.cs_model.model_config == cfg)

let issue (x:E.local{select x}) (available cap:nat) :
  q:N.quantum E.local N.Server available cap{q.attempts == [] /\ q.draws == [] /\
    q.milestones == [] /\ q.consumed == 0 /\ q.emitted == B.empty /\
    q.local'.conn == CM.started_server_state x.conn /\ q.local'.physical == x.physical /\ q.local'.ahead == x.ahead} =
  let E.Server (K.Tick ticks) = x.pc in
  E.retain_server x (Start.issue x.conn ticks available cap)

let native (x:E.local{select x}) (available cap:nat) :
  Lemma (let q = issue x available cap in E.synchronized q.local' /\
    (forall (src:Auth.source). x.conn.cs_model.model_config == src.cfg ==> Sign.acts src x.conn (Proj.quantum E.project q))) =
  let cfg = x.conn.cs_model.model_config in
  let ep = E.initial_server cfg 1sz in
  FStar.Seq.lemma_eq_intro x.physical B.empty; FStar.Seq.lemma_eq_elim x.physical B.empty;
  FStar.Seq.lemma_eq_intro x.ahead B.empty; FStar.Seq.lemma_eq_elim x.ahead B.empty;
  assert (ep.conn == x.conn /\ E.synchronized x);
  let checked = E.server_start x available cap in
  let q = issue x available cap in
  assert (q.local'.conn == checked.local'.conn /\ q.local'.physical == checked.local'.physical /\
    q.local'.ahead == checked.local'.ahead);
  let E.Server (K.Tick ticks) = x.pc in
  introduce forall (src:Auth.source). x.conn.cs_model.model_config == src.cfg ==>
    Sign.acts src x.conn (Proj.quantum E.project q)
  with introduce _ ==> _ with (Start.generates src x.conn ticks available cap)

let awaits_hello (x:E.local) =
  match x.pc with | E.Server (K.Tick n) ->
    n > 0 && x.conn.cs_model.model_control = CS.ControlHandshaking CS.HsAwaitingClientHello &&
    x.conn.cs_model.model_record.record_read = TLS13.Record.Spec.initial_direction_state &&
    x.physical = B.append x.conn.cs_wire_log.raw_received x.ahead
  | _ -> false

let next_probe (x:E.local{select x}) (av cap:nat) :
  Lemma (let q = issue x av cap in match x.pc with | E.Server (K.Tick n) ->
    (n > 1 ==> awaits_hello q.local') /\ (n = 1 ==> q.outcome == N.Failure)
    | _ -> False) =
  let E.Server (K.Tick n) = x.pc in let q = issue x av cap in
  native x av cap;
  assert (q.local'.pc == E.Server (K.boundary (n-1) q.local'.conn));
  if n > 1 then assert (q.local'.pc == E.Server (K.Tick (n-1)))

let probe (x:E.local{awaits_hello x}) (av cap:nat) :
  q:N.quantum E.local N.Server av cap{q.local'.conn == x.conn /\ q.local'.ahead == x.ahead /\
    q.local'.physical == x.physical /\ q.attempts == [] /\ q.draws == [] /\ q.milestones == [] /\
    q.outcome == N.Running /\ q.emitted == B.empty /\ q.consumed == 0 /\
    (match x.pc with | E.Server (K.Tick n) -> (match q.local'.pc with | E.Server (K.Read m) -> n == m | _ -> False) | _ -> False)} =
  let E.Server (K.Tick n) = x.pc in
  let raw:N.quantum CS.connection_state N.Server av cap =
    {local'=x.conn;consumed=0;emitted=B.empty;outcome=N.Running;draws=[];attempts=[];milestones=[]} in
  E.retain_server x (K.Read n,raw)

let probe_native (x:E.local{awaits_hello x}) (av cap:nat) :
  Lemma (let q = probe x av cap in E.synchronized q.local' /\
    (forall (src:Auth.source). x.conn.cs_model.model_config == src.cfg ==> Sign.acts src x.conn (Proj.quantum E.project q))) =
  let q = probe x av cap in let checked = E.server_probe x av cap in
  assert (Proj.quantum E.project q == Proj.quantum E.project checked)
