module Atlas.KeySchedule.ActiveClientReadQuantum

module A = Atlas.KeySchedule.ActiveClientRecord
module G = Atlas.KeySchedule.ActiveFragment
module F = Atlas.KeySchedule.ActiveIngress
module I = Atlas.KeySchedule.ActiveClientIngress
module K = Atlas.KeySchedule.ActiveClientClock
module Q = Atlas.KeySchedule.ActiveClientQuantum
module J = Atlas.KeySchedule.ActiveClientJournal
module M = Atlas.KeySchedule.ActiveClientMilestone
module N = Atlas.KeySchedule.ActiveHandshake
module R = Atlas.KeySchedule.ReadReplay
module E = Atlas.KeySchedule.Encoding
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module H = TLS13.Impl.Client.HandshakeTrace
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module DS = TLS13.Impl.Client.Driver.State
module CT = TLS13.Impl.Client.Types
module BS = Common.BufferedStream
module SZ = FStar.SizeT
module L = FStar.List.Tot

let cursor (fuel:pos) (status:option (CT.client_status & nat)) (after:CS.connection_state) : K.cursor =
  match status with
  | None -> K.Stop DS.DriverWorkflowExhausted
  | Some (CT.StepOk,_) -> K.boundary (fuel-1) after
  | Some _ -> K.Stop DS.DriverWorkflowStepFailed

let events (before after:CS.connection_state) : GTot (option (list (N.milestone N.Client))) =
  match J.journal before,J.journal after with
  | None,_ | _,None -> None
  | Some (_,None),Some (_,Some (_,m)) ->
    let h = m.CS.model_handshake in
    if Some? h.hs_keys.ks_master_secret then Some [M.milestone h] else None
  | _ -> Some []

private let event_law (s:H.step{J.exact s.before /\ J.exact s.after})
  : Lemma (events s.before s.after == Some (Q.new_milestones s)) =
  match J.journal s.before,J.journal s.after with
  | Some (_,None),Some (_,Some (i,m)) -> let _ = M.first s.after i m in ()
  | _,_ -> ()

private let length_law (history:B.bytes) (chunks:list B.bytes) : Lemma
  (L.length (E.from_bytes (BS.received_after history chunks)) ==
    B.length history + B.length (BS.received_after B.empty chunks)) =
  FStar.Seq.lemma_eq_elim (B.append history B.empty) history;
  R.received_append history B.empty chunks

let run (before:CS.connection_state) (history offered:B.bytes) (pending:B.bytes{B.length pending <= I.capacity})
  (width:nat -> nat) (fuel:pos) (cap:nat) (f:A.opener)
  : GTot (option (K.cursor & N.quantum CS.connection_state N.Client (B.length offered) cap)) =
  let bytes,status,state = A.run offered history pending I.capacity width fuel f (G.concrete 16640) G.native_gate before in
  let received = L.length bytes.received in
  if received < B.length history || received > B.length history + B.length offered then None else
  match state with
  | None -> None
  | Some after ->
    (match events before after with
     | None -> None
     | Some milestones ->
       let pc = cursor fuel status after in
       Some (pc,{N.local'=after; consumed=received-B.length history; emitted=B.empty;
         attempts=[]; draws=[]; outcome=K.public_status pc; milestones=milestones}))

let native (s:H.step{H.valid s /\ J.exact s.before /\ J.exact s.after})
  (offered:B.bytes) (pending:B.bytes{B.length pending <= I.capacity}) (fuel:pos) (cap:nat)
  (f:A.opener{A.opens I.capacity s.before.cs_model.model_record.record_read f})
  : Lemma (requires TLS13.Impl.Client.HandshakeSideInput.active s.before /\
      (match s.action with
       | H.Network _ _ _ _ op -> let chunks = Ghost.reveal op.completed_drive_read_chunks in
         SZ.v (Ghost.reveal op.completed_drive_read_fuel) == fuel /\ BN.completed_drive_input pending op /\
         B.length (BS.received_after pending chunks) <= I.capacity /\
         (exists tail. offered == B.append (BS.received_after B.empty chunks) tail)
       | _ -> False))
    (ensures (match s.action with
      | H.Network _ _ _ _ op -> let chunks = Ghost.reveal op.completed_drive_read_chunks in
        (match run s.before (Ghost.reveal op.completed_drive_read_start) offered pending (F.widths chunks) fuel cap f with
         | None -> False
         | Some (pc,q) -> K.advance (K.Read fuel) s == Some pc /\ q.local' == s.after /\
           q.consumed == B.length (BS.received_after B.empty chunks) /\ q.emitted == B.empty /\
           q.draws == [] /\ q.attempts == [] /\ q.outcome == K.public_status pc /\ q.milestones == Q.new_milestones s)
      | _ -> False)) =
  match s.action with
  | H.Network oldnet net oldapp app op ->
    let chunks = Ghost.reveal op.completed_drive_read_chunks in
    let history = Ghost.reveal op.completed_drive_read_start in
    let p = G.concrete 16640 in
    A.run_native s.before s.after p G.native_gate f offered pending oldnet net oldapp app op;
    I.exact s.before s.after offered pending oldnet net oldapp app op;
    let bytes,status,state = A.run offered history pending I.capacity (F.widths chunks) fuel f p G.native_gate s.before in
    assert (bytes == F.receive offered history pending I.capacity (F.widths chunks) fuel);
    assert (bytes.received == E.from_bytes (BS.received_after history chunks));
    length_law history chunks;
    assert (L.length bytes.received == B.length history + B.length (BS.received_after B.empty chunks));
    assert (B.length (BS.received_after B.empty chunks) <= B.length offered);
    assert (state == Some s.after);
    event_law s;
    (match op.completed_drive_outcome with | BS.DriveYield _ _ _ _ | BS.DriveReject _ _ _ | BS.DriveExhausted -> ()
     | _ -> false_elim ())
  | _ -> false_elim ()
