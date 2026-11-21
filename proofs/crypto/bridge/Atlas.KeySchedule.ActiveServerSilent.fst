module Atlas.KeySchedule.ActiveServerSilent

module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveServerClock
module J = Atlas.KeySchedule.ActiveServerJournal
module Mil = Atlas.KeySchedule.ActiveServerMilestone
module S = Atlas.KeySchedule.Signing
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module H = TLS13.Impl.Server.HandshakeTrace
module Sch = TLS13.Impl.Server.Schedule
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module B = TLS13.Bytes

type phase = | Start | Probe

let enabled (before:CS.connection_state) (p:phase) : prop =
  match p with
  | Start -> CM.can_start_server before
  | Probe -> Atlas.KeySchedule.ServerClientHelloPrefix.pending before \/
      Atlas.KeySchedule.ServerAwaitFinished.waiting before

let startup (cfg:CS.connection_config{cfg.config_role == CS.ServerEndpoint /\ Some? cfg.config_server})
  : Lemma (enabled (CS.initial cfg) Start /\
      enabled (CM.started_server_state (CS.initial cfg)) Probe) =
  Atlas.KeySchedule.ServerInitialPrefix.initial cfg

let step (before:CS.connection_state) (p:phase) : H.step =
  match p with
  | Start -> {H.before=before;after=CM.started_server_state before;action=H.StartServer}
  | Probe -> {H.before=before;after=before;action=H.Local BL.LocalNotReady []}

let issue (before:CS.connection_state) (p:phase) (fuel:pos) (available cap:nat)
  : K.cursor & N.quantum CS.connection_state N.Server available cap =
  let s = step before p in
  let pc = match p with | Start -> K.boundary (fuel-1) s.after | Probe -> K.Read fuel in
  pc,{N.local'=s.after;consumed=0;emitted=B.empty;attempts=[];draws=[];milestones=[];outcome=K.public_status pc}

// Construct a native witness, without taking a native trace as an argument.
let generates (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (before:CS.connection_state) (p:phase{enabled before p}) (fuel:pos) (available cap:nat)
  : Lemma (
      let s = step before p in let pc,q = issue before p fuel available cap in
      H.valid c.identity c.scalar s /\ H.continuing s.action /\ H.write_complete s.action /\
      s.before == before /\ q.local' == s.after /\ K.advance (K.Tick fuel) s == Some pc /\
      q.outcome == K.public_status pc /\ H.step_draws s.action == [] /\ q.draws == [] /\
      q.attempts == J.signing_attempts (J.quantum c f s) /\ q.milestones == Mil.milestones c f s /\
      q.consumed == 0 /\ q.emitted == B.empty) =
  match p with | Start -> () | Probe -> assert (not (Sch.local_available before))
