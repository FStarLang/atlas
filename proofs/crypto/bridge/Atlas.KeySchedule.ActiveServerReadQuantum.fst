module Atlas.KeySchedule.ActiveServerReadQuantum

module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveServerClock
module J = Atlas.KeySchedule.ActiveServerJournal
module Mil = Atlas.KeySchedule.ActiveServerMilestone
module Sig = Atlas.KeySchedule.Signing
module H = TLS13.Impl.Server.HandshakeTrace
module F = Atlas.KeySchedule.ActiveIngress
module Hello = Atlas.KeySchedule.ActiveServerHelloRead
module Fin = Atlas.KeySchedule.ActiveServerInput
module I = Atlas.KeySchedule.ServerInput
module MAC = Atlas.KeySchedule.Finished
module Decode = Atlas.KeySchedule.RecordRead
module Read = Atlas.KeySchedule.ReadReplay
module E = Atlas.KeySchedule.Encoding
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module R = TLS13.Record.Spec
module M = TLS13.Messages
module ST = TLS13.Impl.Server.Types
module SN = TLS13.Impl.Server.Network
module CM = TLS13.Impl.ConnectionState.Model
module DW = TLS13.Impl.Parser.DecoderWF
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module W = TLS13.Impl.Server.Driver.BufferedWorkflow
module BS = Common.BufferedStream
module SZ = FStar.SizeT
module Seq = FStar.Seq
module L = FStar.List.Tot

let apply_delta (st:CS.connection_state) (d:CS.connection_delta) : GTot (option CS.connection_state) =
  match CS.step_model st.cs_model d.delta_event with
  | None -> None
  | Some m -> Some {CS.cs_model=m; cs_event_log=st.cs_event_log @ [d.delta_event];
    cs_wire_log={TLS13.ConnectionLog.raw_sent=B.append st.cs_wire_log.raw_sent d.delta_raw_sent;
                 raw_received=B.append st.cs_wire_log.raw_received d.delta_raw_received}}

let applied (st after:CS.connection_state) (d:CS.connection_delta) : Lemma
  (requires CS.legal_connection_delta st d after) (ensures apply_delta st d == Some after) = ()

let finished_state (st:CS.connection_state) (wire:B.bytes) (status:ST.server_status)
  (msg:option (nat & M.tls_message)) : GTot (option CS.connection_state) =
  match status,msg with
  | ST.DecodeError,_ -> apply_delta st {CS.delta_event=CS.ConnLocalEvent (CS.LocalFail CM.tls_decode_error);
      delta_raw_sent=B.empty;delta_raw_received=B.empty}
  | ST.IllegalTransition,_ | ST.NeedMoreInput,_ -> Some st
  | ST.StepOk,Some (n,m) | ST.ConnectionFailed,Some (n,m) ->
    if n <= B.length wire then apply_delta st (ST.received_message_delta m (Seq.slice wire 0 n)) else None
  | _ -> None

private let finish_exact (st after:CS.connection_state) (resp:ST.server_buffer_response) (wire net app:B.bytes)
  : Lemma (requires st.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent /\
    SN.decoded_input_result st after resp wire /\ ST.server_network_consumed_input_projection st after resp wire net app)
    (ensures finished_state st wire resp.response.status
      (DW.buffered_message st.cs_model.model_record.record_read wire) == Some after) =
  reveal_opaque (`%SN.decoded_input_result) SN.decoded_input_result;
  match resp.response.status with
  | ST.StepOk | ST.ConnectionFailed ->
    (match DW.buffered_message st.cs_model.model_record.record_read wire with
     | Some (n,m) -> applied st after (ST.received_message_delta m (Seq.slice wire 0 n))
     | None -> false_elim ())
  | ST.DecodeError -> applied st after {CS.delta_event=CS.ConnLocalEvent (CS.LocalFail CM.tls_decode_error);
      delta_raw_sent=B.empty;delta_raw_received=B.empty}
  | ST.NeedMoreInput | ST.IllegalTransition -> ()
  | _ -> (match DW.buffered_message st.cs_model.model_record.record_read wire with
    | Some (_,M.TlsHandshake h) -> (match h with | M.Finished _ -> () | _ -> ())
    | Some (_,M.TlsAlert _) | Some (_,M.TlsChangeCipherSpec) | Some _ | None -> ())

noeq type phase =
  | WaitingHello : Hello.decoder -> phase
  | WaitingFinished : Decode.message_decoder -> MAC.builder -> nat -> C.secret -> phase

let dispatch (st:CS.connection_state) (p:phase) (wire:TLS.Types.bytes)
  : GTot (ST.server_status & nat & option CS.connection_state) =
  match p with
  | WaitingHello d ->
    let res = Hello.dispatch d (Hello.ready st) wire in
    let status,count,_ = res in status,count,Some (Hello.advance st (E.to_bytes wire) res)
  | WaitingFinished d mac seq traffic ->
    let t = E.encode traffic in
    let status,count = I.dispatch Read.record_more d mac (I.structural st) seq
      (E.from_bytes st.cs_model.model_handshake.hs_transcript) t wire in
    status,count,finished_state st (E.to_bytes wire) status (d wire t)

let valid (before:CS.connection_state) (p:phase) : prop =
  match p with
  | WaitingHello d -> Hello.realizes d /\
    before.cs_model.model_control == CS.ControlHandshaking CS.HsAwaitingClientHello /\
    before.cs_model.model_record.record_read == R.initial_direction_state
  | WaitingFinished d mac seq traffic ->
    let alg = before.cs_model.model_record.record_read.alg in
    Decode.message_realizes Fin.capacity alg seq d /\
    MAC.realizes (B.length before.cs_model.model_handshake.hs_transcript) mac /\ I.reading before alg seq traffic

let run (before:CS.connection_state) (p:phase) (history offered:B.bytes)
  (pending:B.bytes{B.length pending <= Fin.capacity}) (width:nat -> nat) (read_fuel:nat) (fuel:pos)
  : GTot (Read.result & option (ST.server_status & nat) & option CS.connection_state & K.cursor) =
  let bytes = F.receive offered history pending Fin.capacity width read_fuel in
  if bytes.status = Read.ReadExhausted then bytes,None,Some before,K.Stop W.HandshakeExhausted else
  let status,count,state = dispatch before p bytes.pending in
  let pc = match status,state with
    | ST.StepOk,Some after -> K.boundary (fuel-1) after
    | _,_ -> K.Stop W.HandshakeStepFailed in
  bytes,Some (status,count),state,pc

let native (before after:CS.connection_state) (p:phase{valid before p}) (offered:B.bytes)
  (pending:B.bytes{B.length pending <= Fin.capacity}) (oldnet net oldapp app:B.bytes)
  (op:BN.completed_drive) (fuel:pos)
  : Lemma (requires (let chunks = Ghost.reveal op.completed_drive_read_chunks in
    BN.completed_drive_correct before after oldnet net oldapp app op /\ BN.completed_drive_input pending op /\
    B.length (BS.received_after pending chunks) <= Fin.capacity /\ (exists tail. offered == B.append (BS.received_after B.empty chunks) tail)))
    (ensures (let chunks = Ghost.reveal op.completed_drive_read_chunks in
      let bytes,response,state,pc = run before p (Ghost.reveal op.completed_drive_read_start) offered pending
        (F.widths chunks) (SZ.v (Ghost.reveal op.completed_drive_read_fuel)) fuel in
      bytes.chunks == L.map E.from_bytes chunks /\ state == Some after /\
      bytes.received == E.from_bytes (BS.received_after (Ghost.reveal op.completed_drive_read_start) chunks) /\
      bytes.pending == E.from_bytes (BS.received_after pending chunks) /\
      (match op.completed_drive_outcome with
       | BS.DriveExhausted -> response == None /\ pc == K.Stop W.HandshakeExhausted
       | BS.DriveYield r n _ _ -> response == Some (ST.StepOk,SZ.v n) /\ pc == K.boundary (fuel-1) after
       | BS.DriveReject r err _ -> response == Some (err,SZ.v r.BN.buffered_network_read.network_read_buffer_resp.consumed_len) /\
         pc == K.Stop W.HandshakeStepFailed
       | _ -> False))) =
  match p with
  | WaitingHello d ->
    Hello.native before after d offered pending oldnet net oldapp app op;
    F.native offered (Ghost.reveal op.completed_drive_read_start) pending Fin.capacity
      (Ghost.reveal op.completed_drive_read_chunks) (SZ.v (Ghost.reveal op.completed_drive_read_fuel))
      (SZ.v (BS.drive_fuel_left op.completed_drive_outcome));
    (match op.completed_drive_outcome with | BS.DriveExhausted | BS.DriveYield _ _ _ _ | BS.DriveReject _ _ _ -> () | _ -> false_elim ())
  | WaitingFinished d mac seq traffic ->
    let alg = before.cs_model.model_record.record_read.alg in
    Fin.exact Fin.capacity (B.length before.cs_model.model_handshake.hs_transcript) alg seq d mac traffic
      before after offered pending oldnet net oldapp app op;
    match op.completed_drive_outcome with
    | BS.DriveExhausted -> ()
    | BS.DriveYield r _ _ _ | BS.DriveReject r _ _ ->
      let wire = BN.result_input r in
      Seq.lemma_eq_elim wire (BS.received_after pending (Ghost.reveal op.completed_drive_read_chunks));
      E.bytes_inverse wire;
      Decode.message_correspondence Fin.capacity alg seq d wire traffic;
      finish_exact before after r.BN.buffered_network_read.network_read_buffer_resp wire net app
    | _ -> false_elim ()

let events (before after:CS.connection_state) (response:option (ST.server_status & nat))
  : list (N.milestone N.Server) =
  match response with
  | Some (ST.StepOk,_) ->
    if before.cs_model.model_control = CS.ControlHandshaking CS.HsServerFinishedSent &&
       after.cs_model.model_control = CS.ControlApplicationData then [N.VerifiedClientFinished] else []
  | _ -> []

let quantum (before:CS.connection_state) (p:phase) (history offered:B.bytes)
  (pending:B.bytes{B.length pending <= Fin.capacity}) (width:nat -> nat) (read_fuel:nat) (fuel:pos) (cap:nat)
  : GTot (option (K.cursor & B.bytes & N.quantum CS.connection_state N.Server (B.length offered) cap)) =
  let bytes,response,state,pc = run before p history offered pending width read_fuel fuel in
  let received = L.length bytes.received in
  let used = match response with | Some (_,n) -> n | None -> 0 in
  let wire = E.to_bytes bytes.pending in
  if received < B.length history || received > B.length history + B.length offered || used > B.length wire then None
  else match state with
  | None -> None
  | Some after -> Some (pc,Seq.slice wire used (B.length wire),
    {N.local'=after; consumed=received-B.length history; emitted=B.empty; attempts=[]; draws=[];
     outcome=K.public_status pc; milestones=events before after response})

private let pending_input (before after:CS.connection_state) (pending oldnet net oldapp app:B.bytes)
  (op:BN.completed_drive)
  : Lemma (requires ST.server_connection_control_not_failed before /\
      BN.completed_drive_correct before after oldnet net oldapp app op /\
      Ghost.reveal op.completed_drive_read_start == B.append before.cs_wire_log.raw_received pending)
    (ensures BN.completed_drive_input pending op) =
  let raw = before.cs_wire_log.raw_received in
  eliminate exists saved.
    Seq.equal (Ghost.reveal op.completed_drive_read_start) (B.append raw saved) /\ BN.completed_drive_input saved op
  with (Seq.lemma_eq_elim (Ghost.reveal op.completed_drive_read_start) (B.append raw saved);
        FStar.Seq.Properties.lemma_append_inj raw pending raw saved)

private let consumed_log (before after:CS.connection_state) (r:ST.server_buffer_response) (wire net app:B.bytes)
  : Lemma (requires
      (before.cs_model.model_control == CS.ControlHandshaking CS.HsAwaitingClientHello \/
       before.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent) /\
      SN.decoded_input_result before after r wire /\ ST.server_network_consumed_input_projection before after r wire net app)
    (ensures (let n = SZ.v r.consumed_len in n <= B.length wire /\
      after.cs_wire_log.raw_received == B.append before.cs_wire_log.raw_received (Seq.slice wire 0 n))) =
  reveal_opaque (`%SN.decoded_input_result) SN.decoded_input_result;
  Seq.lemma_eq_elim (Seq.slice wire 0 0) B.empty;
  Seq.lemma_eq_elim (B.append before.cs_wire_log.raw_received B.empty) before.cs_wire_log.raw_received;
  match DW.buffered_message before.cs_model.model_record.record_read wire with
  | Some (_,M.TlsHandshake h) -> (match h with | M.ClientHello _ | M.Finished _ | _ -> ())
  | Some (_,M.TlsChangeCipherSpec) | Some (_,M.TlsAlert _) | Some _ | None -> ()

let quantum_native (c:N.credential{J.profile c}) (f:Sig.functions{Sig.realizes c.identity c.scalar f})
  (s:H.step{H.valid c.identity c.scalar s}) (p:phase{valid s.before p}) (offered:B.bytes)
  (pending:B.bytes{B.length pending <= Fin.capacity}) (fuel:pos) (cap:nat)
  : Lemma (requires (match s.action with
    | H.Network _ _ _ _ op -> let chunks = Ghost.reveal op.completed_drive_read_chunks in
      Ghost.reveal op.completed_drive_read_start == B.append s.before.cs_wire_log.raw_received pending /\
      B.length (BS.received_after pending chunks) <= Fin.capacity /\
      (exists tail. offered == B.append (BS.received_after B.empty chunks) tail)
    | _ -> False))
    (ensures (match s.action with
    | H.Network _ _ _ _ op ->
      let chunks = Ghost.reveal op.completed_drive_read_chunks in
      let wire = BS.received_after pending chunks in
      (match quantum s.before p (Ghost.reveal op.completed_drive_read_start) offered pending (F.widths chunks)
        (SZ.v (Ghost.reveal op.completed_drive_read_fuel)) fuel cap with
       | None -> False
       | Some (pc,rest,q) -> K.advance (K.Read fuel) s == Some pc /\ q.local' == s.after /\
         q.consumed == B.length (BS.received_after B.empty chunks) /\ q.emitted == B.empty /\
         q.draws == [] /\ q.attempts == [] /\ q.outcome == K.public_status pc /\ q.milestones == Mil.milestones c f s /\
         H.step_received (Ghost.reveal op.completed_drive_read_start) s.action == B.append s.after.cs_wire_log.raw_received rest /\
         (match op.completed_drive_outcome with
          | BS.DriveExhausted -> rest == wire
          | BS.DriveYield r _ _ _ | BS.DriveReject r _ _ -> let n = SZ.v r.BN.buffered_network_read.network_read_buffer_resp.consumed_len in
            n <= B.length wire /\ rest == Seq.slice wire n (B.length wire)
          | _ -> False))
    | _ -> False)) =
  match s.action with
  | H.Network oldnet net oldapp app op ->
    let history = Ghost.reveal op.completed_drive_read_start in
    let chunks = Ghost.reveal op.completed_drive_read_chunks in
    let wire = BS.received_after pending chunks in
    (match p with | WaitingHello _ | WaitingFinished _ _ _ _ -> ());
    pending_input s.before s.after pending oldnet net oldapp app op;
    native s.before s.after p offered pending oldnet net oldapp app op fuel;
    Seq.lemma_eq_elim (B.append history B.empty) history;
    Read.received_append history B.empty chunks;
    E.bytes_inverse wire;
    Read.received_append s.before.cs_wire_log.raw_received pending chunks;
    (match op.completed_drive_outcome with
     | BS.DriveYield r _ _ _ | BS.DriveReject r _ _ ->
       Seq.lemma_eq_elim (BN.result_input r) wire;
       let resp = r.BN.buffered_network_read.network_read_buffer_resp in
       consumed_log s.before s.after resp wire net app;
       let n = SZ.v resp.consumed_len in
       FStar.Seq.Properties.lemma_split wire n;
       Seq.lemma_eq_elim wire (B.append (Seq.slice wire 0 n) (Seq.slice wire n (B.length wire)));
       Seq.append_assoc s.before.cs_wire_log.raw_received (Seq.slice wire 0 n) (Seq.slice wire n (B.length wire))
     | _ -> ());
    (match op.completed_drive_outcome with
     | BS.DriveExhausted -> Seq.lemma_eq_elim (Seq.slice wire 0 (B.length wire)) wire
     | BS.DriveYield r _ _ _ ->
       Seq.lemma_eq_elim (BN.result_input r) wire;
       if s.before.cs_model.model_control = CS.ControlHandshaking CS.HsServerFinishedSent then
         let nr = r.BN.buffered_network_read in
         let m = Atlas.KeySchedule.ServerAwaitFinished.accepted s.before s.after nr.network_read_buffer_resp
           (BN.result_input r) net app in
         (match m with | M.TlsHandshake h -> (match h with | M.Finished _ -> () | _ -> ())
          | M.TlsChangeCipherSpec | M.TlsAlert _ | _ -> ())
     | BS.DriveReject r _ _ -> Seq.lemma_eq_elim (BN.result_input r) wire
     | _ -> false_elim ())
  | _ -> false_elim ()
