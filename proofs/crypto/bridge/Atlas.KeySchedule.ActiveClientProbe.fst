module Atlas.KeySchedule.ActiveClientProbe

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module C = TLS13.Impl.Client
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module H = TLS13.Impl.Client.HandshakeTrace
module AT = TLS13.Impl.Client.ActionTrace
module W = TLS13.Impl.Client.HandshakeTrace.Workflow
module K = Atlas.KeySchedule.ActiveClientClock
module N = Atlas.KeySchedule.ActiveHandshake
module J = Atlas.KeySchedule.ActiveClientJournal
module Q = Atlas.KeySchedule.ActiveClientQuantum
module RT = TLS13.Crypto.RandomTrace

let idle (st:CS.connection_state) (capacity:nat) =
  W.entry_active st /\ (forall kind. ~(C.local_action_enabled st capacity 0 kind))

let action = {CT.next_local_ready=false;next_local_kind=CT.LocalFail;next_local_payload=CT.LocalPayloadNone}

let step (st:CS.connection_state) (h:RT.trace) (capacity:nat) : H.step =
  let resp = {CT.network_out_len=0sz;app_out_len=0sz;status=CT.StepOk} in
  let local = {DS.ready_local_action=action;ready_local_processed=false;ready_local_resp=resp;ready_local_written=0sz} in
  {H.before=st;after=st;history=h;final_history=h;action=H.Local local (B.zeros capacity) B.empty}

let issue (st:CS.connection_state) (fuel:pos) (available cap:nat)
  : K.cursor & N.quantum CS.connection_state N.Client available cap =
  let pc = if W.handshake_read_allowed st then K.Read fuel else K.Stop DS.DriverWorkflowStepFailed in
  pc,{N.local'=st;consumed=0;emitted=B.empty;draws=[];attempts=[];milestones=[];outcome=K.public_status pc}

let generates (st:CS.connection_state) (h:RT.trace) (capacity:nat{idle st capacity}) : Lemma
  (H.valid (step st h capacity)) =
  reveal_opaque (`%AT.signature_checked) AT.signature_checked;
  assert (C.next_local_action_exact st capacity 0 action)

// Native no-action responses need not be equal as records. The unprocessed
// branch does not inspect their status or expose either output buffer.
let actual (s:H.step{H.valid s /\ J.exact s.before}) (capacity:nat{idle s.before capacity})
  (fuel:pos) (available cap:nat) : Lemma
  (requires (match s.action with | H.Local _ network _ -> B.length network == capacity | _ -> False))
  (ensures (let pc,q = issue s.before fuel available cap in
    J.exact s.after /\ q.local' == s.after /\ K.advance (K.Tick fuel) s == Some pc /\
    s.final_history == s.history /\ q.milestones == Q.new_milestones s /\
    q.emitted == H.step_sent B.empty s.action /\ H.step_received B.empty s.action == B.empty /\
    q.consumed == 0 /\ q.draws == [] /\ q.attempts == [] /\ q.outcome == K.public_status pc)) =
  match s.action with
  | H.Local res _ _ ->
    eliminate forall k. ~(C.local_action_enabled s.before capacity 0 k) with res.ready_local_action.next_local_kind;
    assert (not res.ready_local_action.next_local_ready /\ not res.ready_local_processed);
    match J.journal s.before with | Some (_,None) | Some (_,Some _) -> () | None -> false_elim ()
  | _ -> false_elim ()
