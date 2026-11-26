module Atlas.KeySchedule.ActiveServerStart

module B = TLS13.Bytes
module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveServerClock
module H = TLS13.Impl.Server.HandshakeTrace
module CM = TLS13.Impl.ConnectionState.Model
module CS = TLS13.Spec.StateMachine
module Origin = Atlas.KeySchedule.ActiveSigningSource
module A = Atlas.KeySchedule.ActiveAuthBranches
module J = Atlas.KeySchedule.ActiveServerJournal
module S = Atlas.KeySchedule.ActiveServerMilestone

let step (st:CS.connection_state) : H.step =
  {before=st;after=CM.started_server_state st;action=H.StartServer}

let issue (st:CS.connection_state) (fuel:pos) (available cap:nat)
  : K.cursor & N.quantum CS.connection_state N.Server available cap =
  let after = CM.started_server_state st in
  let pc = K.boundary (fuel-1) after in
  pc,{N.local'=after;consumed=0;emitted=B.empty;outcome=K.public_status pc;draws=[];attempts=[];milestones=[]}

let generates (src:A.source) (st:CS.connection_state{CM.can_start_server st /\ st.cs_model.model_config == src.cfg})
  (fuel:pos) (available cap:nat) : Lemma
  (let pc,q = issue st fuel available cap in let s = step st in
   H.valid src.cred.identity src.cred.scalar s /\ K.advance (K.Tick fuel) s == Some pc /\
   q.local' == s.after /\ H.step_received B.empty s.action == B.empty /\ H.step_sent B.empty s.action == q.emitted /\
   H.step_draws s.action == [] /\ Origin.acts src st q) =
  let s = step st in let _,q = issue st fuel available cap in
  assert (H.valid src.cred.identity src.cred.scalar s);
  introduce exists (v:H.step). H.valid src.cred.identity src.cred.scalar v /\ v.before == st /\ v.after == q.local' /\
    J.signing_attempts (J.quantum src.cred src.signer v) == q.attempts /\ S.milestones src.cred src.signer v == q.milestones /\
    (q.outcome == N.Running ==> H.continuing v.action /\ H.write_complete v.action /\
      v.after.cs_model.model_config == src.cfg) with s and ()
