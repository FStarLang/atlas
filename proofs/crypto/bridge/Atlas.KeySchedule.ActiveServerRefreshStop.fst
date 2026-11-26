module Atlas.KeySchedule.ActiveServerRefreshStop

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module H = TLS13.Impl.Server.HandshakeTrace
module RT = TLS13.Crypto.RandomTrace
module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveServerClock
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module R = Atlas.KeySchedule.ServerHelloSampling
module A = Atlas.KeySchedule.ActiveAuthBranches
module J = Atlas.KeySchedule.ActiveServerJournal
module M = Atlas.KeySchedule.ActiveServerMilestone
module Source = Atlas.KeySchedule.ActiveSigningSource

type draw = option (B.bytes_of_len 128)
let reason (st:CS.connection_state) (sample:draw) = R.decide (SH.ready st) sample

let step (st:CS.connection_state) (sample:draw{Some? (reason st sample)}) : GTot H.step =
  {before=st;after=st;action=H.StoppedRefresh (Some?.v (reason st sample)) {RT.width=128;value=sample}}

let generates (st:CS.connection_state{st.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived})
  (sample:draw{Some? (reason st sample)}) (fuel:pos) (identity secret:B.bytes)
  : Lemma (let s = step st sample in H.valid identity secret s /\
    K.advance (K.Tick fuel) s == Some (SH.stopped (Some?.v (reason st sample))) /\
    H.step_draws s.action == [{RT.width=128;value=sample}] /\
    H.step_sent B.empty s.action == B.empty /\ H.step_received B.empty s.action == B.empty) =
  match sample with | None -> () | Some _ -> if SH.ready st then () else ()

let issue (st:CS.connection_state{st.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived})
  (sample:draw{Some? (reason st sample)}) (fuel:pos) (available cap:nat)
  : GTot (out:(K.cursor & N.quantum CS.connection_state N.Server available cap){
    SH.refresh st sample fuel available cap == Some out /\ (let pc,q = out in
      pc == SH.stopped (Some?.v (reason st sample)) /\ q.local' == st /\ q.outcome == N.Failure /\
      q.outcome == K.public_status pc /\ q.consumed == 0 /\ q.emitted == B.empty /\
      q.attempts == [] /\ q.milestones == [] /\ q.draws == [(128, Some? sample)])}) =
  match Some?.v (reason st sample) with
  | H.RefreshRandomFailed | H.RefreshSelectionNotReady | H.RefreshSentinelCollision ->
    Some?.v (SH.refresh st sample fuel available cap)

let action (src:A.source) (st:CS.connection_state{st.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived})
  (sample:draw{Some? (reason st sample)}) (fuel:pos) (available cap:nat)
  : Lemma (Source.acts src st (snd (issue st sample fuel available cap))) =
  let s = step st sample in let _,q = issue st sample fuel available cap in
  generates st sample fuel src.cred.identity src.cred.scalar;
  introduce exists (a:H.step). H.valid src.cred.identity src.cred.scalar a /\ a.before == st /\ a.after == q.local' /\
    J.signing_attempts (J.quantum src.cred src.signer a) == q.attempts /\ M.milestones src.cred src.signer a == q.milestones /\
    (q.outcome == N.Running ==> H.continuing a.action /\ H.write_complete a.action /\ a.after.cs_model.model_config == src.cfg)
    with s and ()
