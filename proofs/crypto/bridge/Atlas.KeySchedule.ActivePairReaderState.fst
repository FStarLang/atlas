module Atlas.KeySchedule.ActivePairReaderState

module State = Atlas.KeySchedule.ActivePairReceiveState
module Check = Atlas.KeySchedule.ActivePairReadCommit
module W = Atlas.KeySchedule.ActiveWaitingFinished
module Ingress = Atlas.KeySchedule.ActiveClientIngress
module Rd = Atlas.KeySchedule.ActiveClientRecord
module G = Atlas.KeySchedule.ActiveFragment
module K = Atlas.KeySchedule.ActiveClientClock
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types

#set-options "--z3rlimit 10"

type pending = b:B.bytes{B.length b <= Ingress.capacity}
module Local = Atlas.KeySchedule.ActivePairClientChecks

type operation = | NetworkRead | LocalDrain | ValidateChain | VerifyCV | ProbeRead

let passive (phase:CS.connection_control_state) =
  match phase with
  | CS.ControlHandshaking CS.HsEncryptedExtensionsReceived
  | CS.ControlHandshaking CS.HsCertificateValidated
  | CS.ControlHandshaking CS.HsCertificateVerifyVerified -> true
  | _ -> false

let select_operation (pc:K.cursor) (pre:State.projection) =
  match pc with
  | K.Drain ticks -> Some (LocalDrain,ticks)
  | K.Read ticks -> Some (NetworkRead,ticks)
  | K.Tick ticks ->
    (match pre.meta.control with
     | CS.ControlHandshaking CS.HsCertificateReceived -> Some (ValidateChain,ticks)
     | CS.ControlHandshaking CS.HsCertificateVerifyReceived -> Some (VerifyCV,ticks)
     | phase -> if passive phase ||
         (phase = CS.ControlHandshaking CS.HsServerHelloReceived && pre.meta.traffic_present)
       then Some (ProbeRead,ticks) else None)
  | K.Stop _ -> None
type reader = {
  pre:v:State.projection{v.meta.control <> CS.ControlHandshaking CS.HsClientHelloSent /\
    B.length v.transcript <= Atlas.KeySchedule.ActiveTranscriptBounds.limit};
  physical:B.bytes;
  ahead:pending;
  ticks:pos;
  operation:operation
}

let prepare (pc:K.cursor) (pre:State.projection) (physical:B.bytes) (ahead:pending) : option reader =
  if pre.meta.control = CS.ControlHandshaking CS.HsClientHelloSent ||
    B.length pre.transcript > Atlas.KeySchedule.ActiveTranscriptBounds.limit then None
  else match select_operation pc pre with
    | None -> None
    | Some (operation,ticks) -> Some {pre;physical;ahead;ticks;operation}

type result = {
  pc:K.cursor;
  projection:option State.projection;
  physical':B.bytes;
  ahead':pending
}

let local_result (r:reader) (ok:bool) (post:State.projection) : result =
  {pc=(if ok then K.Drain r.ticks else K.Stop TLS13.Impl.Client.Driver.State.DriverWorkflowStepFailed);
   projection=Some post;physical'=r.physical;ahead'=r.ahead}

let validate_chain (r:reader) (checks:Local.checks) =
  let ok = Local.check_chain checks.chain_verifier r.pre in
  local_result r ok (Local.validated_view r.pre ok)

let verify_cv (r:reader) (checks:Local.checks) =
  let ok = Local.check_cv checks.credential checks.cv_input checks.signature_verifier r.pre in
  local_result r ok (Local.verified_view r.pre ok)

let probe (r:reader) : result =
  {pc=K.Read r.ticks;projection=Some r.pre;physical'=r.physical;ahead'=r.ahead}

let probe_enabled (st:CS.connection_state) (network:nat) :
  Lemma (requires passive st.cs_model.model_control)
    (ensures Atlas.KeySchedule.ActiveClientProbe.idle st network /\
      TLS13.Impl.Client.HandshakeTrace.Workflow.handshake_read_allowed st) =
  introduce forall kind. ~(TLS13.Impl.Client.local_action_enabled st network 0 kind) with
    (match kind with
    | CT.LocalStartHandshake | CT.LocalSendClientHello | CT.LocalDeriveSharedSecret
    | CT.LocalInstallClientHandshakeTrafficKeys | CT.LocalInstallServerHandshakeTrafficKeys
    | CT.LocalValidateCertificate | CT.LocalVerifyCertificateSignature | CT.LocalVerifyFinished
    | CT.LocalInstallClientApplicationTrafficKeys | CT.LocalInstallServerApplicationTrafficKeys
    | CT.LocalSendClientFinished | CT.LocalSendKeyUpdate | _ -> ())

let early (r:reader) (p:G.parser) (physical:B.bytes) (wire:pending) (v:option (Rd.decision & (CT.client_status & nat))) : result =
  let post,left = match v with
    | None -> None,wire
    | Some (how,(status,n)) ->
      (if status = CT.StepOk then Some (State.finish p r.pre how) else None),
      B.drop (min n (B.length wire)) wire in
  {pc=State.clock (r.ticks-1) p r.pre v; projection=post; physical'=physical; ahead'=left}

let waiting (r:reader) (physical:B.bytes) (wire:pending) (v:option Check.opened_reply) : result =
  let pre = r.pre in
  let post = match v with
    | None -> None
    | Some (how,reply) -> (match Check.after pre.transcript pre.seq pre.buf how reply with
      | None -> None
      | Some (phase,t,seq,buf) ->
        Some {pre with meta=W.metadata pre.meta phase;
              transcript=t;seq=seq;buf=buf}) in
  {pc=Check.clock r.ticks v; projection=post; physical'=physical; ahead'=Check.pending wire v}

module DR = TLS13.Impl.Client.DrainReplay
module Stage = Atlas.KeySchedule.ActiveReceiveStage
module Mac = Atlas.KeySchedule.ActiveFinished
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Drive = Atlas.KeySchedule.ActiveReceiveDrive
module Ready = Atlas.KeySchedule.ActiveReceiveCheck
module Enc = Atlas.KeySchedule.Encoding
module SZ = FStar.SizeT

let successful (r:reader) (st:CS.connection_state{State.view st == r.pre /\ TLS13.Impl.Client.HandshakeSideInput.active st})
  (after:CS.connection_state) (p:G.parser{G.parses 16640 p}) (physical:B.bytes) (wire:pending)
  (f:Rd.opener{Rd.opens Ingress.capacity st.cs_model.model_record.record_read f})
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac})
  (resp:CT.client_buffer_response{resp.response.status == CT.StepOk /\ SZ.v resp.consumed_len <= B.length wire})
  (net app:B.bytes) :
  Lemma (requires DR.network st after resp wire net net app app)
    (ensures (let pre = r.pre in let m = pre.meta in let len = B.length pre.transcript in
      let gate = Atlas.KeySchedule.ClientInput.structurally_ready m pre.seq len in
      let how = Rd.choose f gate m pre.seq pre.buf (Enc.from_bytes wire) in
      let post = if m.control = W.waiting then
        let reply = Ready.eval (W.decide p m pre.seq len pre.buf how) (Drive.test hash mac st) in
        waiting r physical wire (Some (how,reply))
      else early r p physical wire (Some (how,Rd.outcome m gate State.no_hello how)) in
      post.projection == Some (State.view after) /\ post.ahead' == B.drop (SZ.v resp.consumed_len) wire /\
      post.pc == K.boundary (r.ticks-1) after)) =
  let pre = r.pre in let m = pre.meta in let len = B.length pre.transcript in
  let how = Rd.choose f (Stage.structural_gate st) m pre.seq pre.buf (Enc.from_bytes wire) in
  if m.control = W.waiting then (
    let reply = Ready.eval (W.decide p m pre.seq len pre.buf how) (Drive.test hash mac st) in
    W.network hash mac p st after Ingress.capacity f resp wire net net app app;
    Check.clock_exact r.ticks after how reply;
    let _,_,tag = reply in match tag with | None | Some _ -> ())
  else (
    Stage.network st after Ingress.capacity wire f p resp net net app app;
    State.network st after Ingress.capacity wire f p resp net net app app;
    State.post_hello st how;
    Atlas.KeySchedule.ActivePairDrainState.boundary_exact (r.ticks-1) after)

module DS = Atlas.KeySchedule.ActivePairDrainState
module M = TLS13.Messages

let drained (r:reader) (a:G.attempt) : result =
  let post = State.tail r.pre a in
  {pc=DS.boundary (r.ticks-1) post.meta.control post.buf; projection=Some post;
   physical'=r.physical; ahead'=r.ahead}

private let delivered (before after:CS.connection_state) (msg:M.handshake_msg) (n:nat) :
  Lemma (requires (M.Certificate? msg \/ M.CertificateVerify? msg \/ M.Finished? msg) /\
    Stage.structural_gate before msg n /\
    CS.step_model before.cs_model (CS.ConnProtectedHandshake (TLS13.Impl.Client.pending_step before msg n)) == Some after.cs_model)
    (ensures Atlas.KeySchedule.ClientInput.structural after == State.message (Atlas.KeySchedule.ClientInput.structural before) msg /\
      State.evidence_of after.cs_model == State.remember (State.evidence_of before.cs_model) msg) =
  match CS.step_handshake_message before.cs_model TLS13.ConnectionLog.Received msg with
  | None -> false_elim ()
  | Some plain -> (match msg with
    | M.Certificate c -> (match TLS13.Wire.Semantics.certificate_entries c with | [] -> false_elim () | _::_ -> ())
    | M.CertificateVerify _ -> ()
    | M.Finished _ -> (match before.cs_model.model_handshake.hs_keys.ks_master_secret with | Some _ | None -> ())
    | _ -> false_elim ())

let drain_exact (r:reader) (before:CS.connection_state{State.view before == r.pre}) (after:CS.connection_state)
  (p:G.parser{G.parses 16640 p}) (test:Mac.word -> bool) :
  Lemma (requires DR.completed before after /\ G.agrees before (Ready.state_gate before test))
    (ensures (let a = Ready.eval (Ready.pending p before) test in let post = drained r a in
      post.projection == Some (State.view after) /\ post.pc == K.boundary (r.ticks-1) after)) =
  let st = before.cs_model in let a = Ready.eval (Ready.pending p before) test in
  DS.exact p before after test (r.ticks-1);
  Ready.drain_exact p r.pre.meta r.pre.seq (B.length r.pre.transcript) r.pre.buf test;
  G.completed p before after (Ready.state_gate before test);
  match a with
  | G.Deliver msg n ->
    assert (Ready.state_gate before test msg n);
    assert (CS.step_model st (CS.ConnProtectedHandshake (TLS13.Impl.Client.pending_step before msg n)) == Some after.cs_model);
    delivered before after msg n;
    (match msg with | M.Certificate _ | M.CertificateVerify _ | M.Finished _ -> () | _ -> false_elim ())
  | _ -> ()

let sequence_bound (n:nat) (post:result) : prop =
  match post.projection with | Some x -> x.seq <= n | None -> True

private let tail_bound (pre:State.projection) (a:G.attempt) : Lemma ((State.tail pre a).seq <= pre.seq) =
  match a with | G.Deliver m _ -> (match m with | M.Finished _ | _ -> ()) | _ -> ()

let early_bound (r:reader) (p:G.parser) (physical:B.bytes) (wire:pending) (v:option (Rd.decision & (CT.client_status & nat))) :
  Lemma (sequence_bound (r.pre.seq+1) (early r p physical wire v)) =
  match v with | None -> () | Some (how,(status,n)) ->
    if status = CT.StepOk then (
      let mid = State.middle r.pre how in
      (match how with | Rd.Direct _ _ (Some (M.TlsHandshake _)) | Rd.Handled _ _ _ | _ -> ());
      tail_bound mid (G.drain p (Atlas.KeySchedule.ClientInput.structurally_ready mid.meta mid.seq (B.length mid.transcript)) mid.buf))

let waiting_bound (r:reader) (physical:B.bytes) (wire:pending) (v:option Check.opened_reply) :
  Lemma (sequence_bound (r.pre.seq+1) (waiting r physical wire v)) =
  match v with | None -> () | Some (how,(_,_,tag)) ->
    (match how with | Rd.Handled _ _ _ | _ -> ()); (match tag with | None | Some _ -> ())

let drain_bound (r:reader) (a:G.attempt) : Lemma (sequence_bound r.pre.seq (drained r a)) =
  tail_bound r.pre a

module F = Atlas.KeySchedule.ActiveReadSchedule
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.Encoding
module CI = Atlas.KeySchedule.ClientInput
module H = Atlas.KeySchedule.ActiveCollisionReport
module A = Atlas.KeySchedule.ActiveReceiveCheck

noeq type cursor (s:Type0) =
  | Open : cursor s
  | CheckTag : Rd.decision -> cursor s
  | CommitRead : result -> cursor s
  | Resume : s -> cursor s

let rank (#s:Type0) (pc:cursor s) : nat = match pc with
  | Open -> 3 | CheckTag _ -> 2 | CommitRead _ -> 1 | Resume _ -> 0

type successor (#s:Type0) (pc:cursor s) = next:cursor s{Resume? pc \/ rank next < rank pc}

let opened (#s:Type0) (how:Rd.decision) : successor (Open #s) = CheckTag how
let completed (#s:Type0) (post:result) : successor (Open #s) = CommitRead post
let checked (#s:Type0) (how:Rd.decision) (post:result) : successor (CheckTag #s how) = CommitRead post
let resumed (#s:Type0) (post:result) (st:s) : successor (CommitRead #s post) = Resume st
let external_step (#s:Type0) (st:s) (next:cursor s) : successor (Resume st) = next
let forget (#s:Type0) (pc:cursor s) (next:successor pc) : cursor s = next

let local_post (r:reader) (checks:Local.checks) =
  match r.operation with
  | ProbeRead -> Some (probe r) | ValidateChain -> Some (validate_chain r checks)
  | VerifyCV -> Some (verify_cv r checks) | LocalDrain | NetworkRead -> None

let local_bound (r:reader) (checks:Local.checks) :
  Lemma (match local_post r checks with | None -> True | Some post -> sequence_bound r.pre.seq post) =
  match r.operation with
  | ValidateChain -> (match Local.check_chain checks.chain_verifier r.pre with | true | false -> ())
  | VerifyCV -> (match Local.check_cv checks.credential checks.cv_input checks.signature_verifier r.pre with | true | false -> ())
  | _ -> ()

type bounded_result (r:reader) = post:result{sequence_bound (r.pre.seq+1) post}

let transcript (r:reader) : t:H.input{t == r.pre.transcript} = r.pre.transcript

let drain_result (r:reader) (a:G.attempt) : bounded_result r =
  drain_bound r a; drained r a

type bounded_successor (#s:Type0) (r:reader) (pc:cursor s) =
  next:successor pc{match pc,next with | Resume _,_ -> True
    | _,CommitRead post -> sequence_bound (r.pre.seq+1) post | _,_ -> True}

let completed_at (#s:Type0) (r:reader) (post:bounded_result r) : bounded_successor r (Open #s) = completed post
let checked_at (#s:Type0) (r:reader) (how:Rd.decision) (post:bounded_result r) :
  bounded_successor r (CheckTag #s how) = checked how post
let opened_at (#s:Type0) (r:reader) (how:Rd.decision) : bounded_successor r (Open #s) = opened how
let resumed_at (#s:Type0) (r:reader) (post:result) (st:s) :
  bounded_successor r (CommitRead post) = resumed post st
let external_at (#s:Type0) (r:reader) (st:s) (next:cursor s) :
  bounded_successor r (Resume st) = external_step st next

let fifo (#l:Type0) (cell:N.cell l) (offered:nat) (r:reader) (width:nat -> nat) =
  F.receive (B.take (min offered (B.length cell.pending)) cell.pending) r.physical r.ahead Ingress.capacity r.ticks width

let used (#l:Type0) (cell:N.cell l) (offered:nat) (r:reader) (width:nat -> nat) :
  n:nat{n <= min offered (B.length cell.pending) /\ (r.operation <> NetworkRead ==> n == 0)} =
  if r.operation = NetworkRead then (fifo cell offered r width).used else 0

let read_result (#l:Type0) (cell:N.cell l) (offered:nat) (r:reader) (width:nat -> nat)
  (v:option Check.opened_reply) : bounded_result r =
  let f = fifo cell offered r width in
  waiting_bound r f.physical f.buffered v; waiting r f.physical f.buffered v

let early_result (#l:Type0) (cell:N.cell l) (offered:nat) (r:reader) (width:nat -> nat) (p:G.parser)
  (v:option (Rd.decision & (CT.client_status & nat))) : bounded_result r =
  let f = fifo cell offered r width in
  early_bound r p f.physical f.buffered v; early r p f.physical f.buffered v

let early_input (#l:Type0) (cell:N.cell l) (offered:nat) (r:reader) (width:nat -> nat) : nat & TLS.Types.bytes =
  let f = fifo cell offered r width in f.left,E.from_bytes f.buffered

let tag_decision (r:reader) (p:G.parser) (how:Rd.decision) =
  if r.pre.meta.control = W.waiting then
    Some (W.decide p r.pre.meta r.pre.seq (B.length r.pre.transcript) r.pre.buf how)
  else None

let local_choice (#s #l:Type0) (#v:cursor s -> Type0) (b:N.limits) (client:N.sid) (blank:l)
  (u:N.world l) (cell:N.cell l) (offered:nat) (cap:nat{cap <= u.output_left}) (r:reader) (checks:Local.checks)
  (width:nat -> nat) (move:bounded_result r -> v Open) (drain:unit -> v Open)
  (open_:TLS.Types.bytes -> v Open) (record:unit -> v Open) (check:(how:Rd.decision -> unit -> v (CheckTag how)))
  (schedule:(post:result -> N.world l -> v (CommitRead post)))
  (pc:cursor s) : v pc -> prop =
  match pc as pc' returns (v pc' -> prop) with
  | Open -> fun op -> local_bound r checks; (match local_post r checks with
    | None -> if r.operation = LocalDrain then op == drain () else if r.pre.meta.control = W.waiting then
      (let f = fifo cell offered r width in op == (if f.left = 0 then move (read_result cell offered r width None)
        else open_ (E.from_bytes f.buffered))) else op == record () | Some post -> op == move post)
  | CheckTag how -> fun op -> r.pre.meta.control == W.waiting ==> op == check how ()
  | CommitRead post -> fun op ->
    op == schedule post (Atlas.KeySchedule.ActivePairClientCommit.commit b client blank u cell offered cap (used cell offered r width) (K.public_status post.pc))
  | _ -> fun _ -> True

let dispatch (#s #l:Type0) (#v:cursor s -> Type0) (b:N.limits) (client:N.sid) (blank:l)
  (u:N.world l) (cell:N.cell l) (offered:nat) (cap:nat{cap <= u.output_left})
  (r:reader) (width:nat -> nat) (checks:Local.checks)
  (move:bounded_result r -> v Open)
  (drain:unit -> v Open)
  (open_:TLS.Types.bytes -> v Open)
  (record:unit -> v Open)
  (check:(how:Rd.decision -> unit -> v (CheckTag how)))
  (schedule:(post:result -> N.world l -> v (CommitRead post))) (outside:(st:s -> v (Resume st)))
  (stop:(how:Rd.decision -> v (CheckTag how))) (pc:cursor s) :
  op:v pc{local_choice #s #l #v b client blank u cell offered cap r checks width move drain open_ record check schedule pc op} =
    let m = r.pre.meta in
    match pc with
    | Open ->
      (local_bound r checks;
       match local_post r checks with | Some post -> move post | None ->
      if r.operation = LocalDrain then drain ()
      else if m.control = W.waiting then
        let f = fifo cell offered r width in let wire = E.from_bytes f.buffered in
        if f.left = 0 then move (read_result cell offered r width None)
        else open_ wire
      else record ())
    | CheckTag how ->
      if m.control = W.waiting then check how ()
      else stop how
    | CommitRead post ->
      let shadow = Atlas.KeySchedule.ActivePairClientCommit.commit b client blank u cell offered cap (used cell offered r width) (K.public_status post.pc) in
      schedule post shadow
    | Resume st -> outside st
