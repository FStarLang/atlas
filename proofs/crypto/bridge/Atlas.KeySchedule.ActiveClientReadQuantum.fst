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

let event_law (s:H.step{J.exact s.before /\ J.exact s.after})
  : Lemma (events s.before s.after == Some (Q.new_milestones s)) =
  match J.journal s.before,J.journal s.after with
  | Some (_,None),Some (_,Some (i,m)) -> let _ = M.first s.after i m in ()
  | _,_ -> ()

private let length_law (history:B.bytes) (chunks:list B.bytes) : Lemma
  (L.length (E.from_bytes (BS.received_after history chunks)) ==
    B.length history + B.length (BS.received_after B.empty chunks)) =
  FStar.Seq.lemma_eq_elim (B.append history B.empty) history;
  R.received_append history B.empty chunks

private let assemble (before:CS.connection_state) (history offered:B.bytes) (fuel:pos) (cap:nat)
  (bytes:R.result) (status:option (CT.client_status & nat)) (state:option CS.connection_state)
  : GTot (option (K.cursor & N.quantum CS.connection_state N.Client (B.length offered) cap)) =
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

let run (before:CS.connection_state) (history offered:B.bytes) (pending:B.bytes{B.length pending <= I.capacity})
  (width:nat -> nat) (fuel:pos) (cap:nat) (f:A.opener) =
  let bytes,status,state = A.run offered history pending I.capacity width fuel f (G.concrete 16640) G.native_gate before in
  assemble before history offered fuel cap bytes status state

let buffered (before:CS.connection_state) (history offered:B.bytes) (pending:B.bytes{B.length pending <= I.capacity})
  (width:nat -> nat) (fuel:pos) (cap:nat) (f:A.opener)
  : GTot (option (K.cursor & B.bytes & N.quantum CS.connection_state N.Client (B.length offered) cap)) =
  let bytes,status,state = A.run offered history pending I.capacity width fuel f (G.concrete 16640) G.native_gate before in
  let wire = E.to_bytes bytes.pending in
  let n = match status with | None -> 0 | Some (_,count) -> count in
  if n > B.length wire then None else
  match assemble before history offered fuel cap bytes status state with
  | None -> None
  | Some (pc,q) -> Some (pc,B.drop n wire,q)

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

module Drain = TLS13.Impl.Client.Drain
module Seq = FStar.Seq
module LP = FStar.Seq.Properties

let consumed_log (st after:CS.connection_state) (r:CT.client_buffer_response)
  (wire:B.bytes{B.length wire <= I.capacity}) (oldnet net oldapp app:B.bytes)
  : Lemma (requires Drain.drained_network_bytes_end_to_end_correct st after r wire oldnet net oldapp app)
    (ensures SZ.v r.consumed_len <= B.length wire /\
      (CT.connection_control_not_failed after ==> after.cs_wire_log.raw_received ==
        B.append st.cs_wire_log.raw_received (CT.network_consumed_prefix wire r.consumed_len))) =
  let raw = st.cs_wire_log.raw_received in
  let mid = Drain.drained_network_middle st after r wire oldnet net oldapp app in
  if CT.network_bytes_end_to_end_correct st mid r wire oldnet net oldapp app then
    (match r.response.status with
     | CT.StepOk | CT.ConnectionFailed | CT.DecodeError | CT.NeedMoreInput | CT.OutputBufferTooSmall | CT.IllegalTransition -> ());
  DS.lemma_coalesced_logged_received_exact_when_nonfailed st after r wire oldnet net oldapp app
    (B.append raw wire) st.cs_wire_log.raw_sent raw wire (SZ.uint_to_t (B.length wire));
  if CT.connection_control_not_failed after then
    Seq.lemma_eq_elim after.cs_wire_log.raw_received (B.append raw (CT.network_consumed_prefix wire r.consumed_len))

let residual (s:H.step{H.valid s /\ J.exact s.before /\ J.exact s.after})
  (offered:B.bytes) (pending:B.bytes{B.length pending <= I.capacity}) (fuel:pos) (cap:nat)
  (f:A.opener{A.opens I.capacity s.before.cs_model.model_record.record_read f})
  : Lemma (requires TLS13.Impl.Client.HandshakeSideInput.active s.before /\
    (match s.action with
     | H.Network _ _ _ _ op -> let chunks = Ghost.reveal op.completed_drive_read_chunks in
       Ghost.reveal op.completed_drive_read_start == B.append s.before.cs_wire_log.raw_received pending /\
       SZ.v (Ghost.reveal op.completed_drive_read_fuel) == fuel /\
       B.length (BS.received_after pending chunks) <= I.capacity /\
       (exists tail. offered == B.append (BS.received_after B.empty chunks) tail)
     | _ -> False))
    (ensures (match s.action with
     | H.Network _ _ _ _ op -> let chunks = Ghost.reveal op.completed_drive_read_chunks in
       let history = Ghost.reveal op.completed_drive_read_start in
       (match buffered s.before history offered pending (F.widths chunks) fuel cap f with
        | Some (pc,left,q) -> run s.before history offered pending (F.widths chunks) fuel cap f == Some (pc,q) /\
          K.advance (K.Read fuel) s == Some pc /\ q.local' == s.after /\ q.milestones == Q.new_milestones s /\
          q.consumed == B.length (BS.received_after B.empty chunks) /\ B.length left <= I.capacity /\
          (CT.connection_control_not_failed s.after ==>
            BS.received_after history chunks == B.append s.after.cs_wire_log.raw_received left)
        | None -> False)
     | _ -> False)) =
  match s.action with
  | H.Network oldnet net oldapp app op ->
    let raw = s.before.cs_wire_log.raw_received in
    let history = Ghost.reveal op.completed_drive_read_start in let chunks = Ghost.reveal op.completed_drive_read_chunks in
    let wire = BS.received_after pending chunks in
    eliminate exists saved. Seq.equal history (B.append raw saved) /\ BN.completed_drive_input saved op with
      (Seq.lemma_eq_elim history (B.append raw saved); LP.lemma_append_inj raw pending raw saved;
       assert (BN.completed_drive_input pending op));
    native s offered pending fuel cap f;
    A.run_native s.before s.after (G.concrete 16640) G.native_gate f offered pending oldnet net oldapp app op;
    I.exact s.before s.after offered pending oldnet net oldapp app op;
    E.bytes_inverse wire; R.received_append raw pending chunks;
    (match op.completed_drive_outcome with
     | BS.DriveExhausted -> Seq.lemma_eq_elim (B.drop 0 wire) wire
     | BS.DriveYield x _ _ _ | BS.DriveReject x _ _ ->
       Seq.lemma_eq_elim (BN.result_input x) wire;
       let resp = x.DS.buffered_network_read.network_read_buffer_resp in
       consumed_log s.before s.after resp wire oldnet net oldapp app;
       let n = SZ.v resp.consumed_len in
       LP.lemma_split wire n; Seq.lemma_eq_elim wire (B.append (B.take n wire) (B.drop n wire));
       Seq.append_assoc raw (B.take n wire) (B.drop n wire)
     | _ -> false_elim ())
  | _ -> false_elim ()
