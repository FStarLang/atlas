module Atlas.KeySchedule.ActiveReadSchedule

module F = Atlas.KeySchedule.ActiveIngress
module R = Atlas.KeySchedule.ReadReplay
module E = Atlas.KeySchedule.Encoding
module B = TLS13.Bytes
module BS = Common.BufferedStream
module W = TLS13.Wire.Spec
module CS = TLS13.Spec.StateMachine
module CB = TLS13.Impl.Client.Driver.BufferedNetwork
module SB = TLS13.Impl.Server.Driver.BufferedNetwork
module CH = TLS13.Impl.Client.HandshakeTrace
module SH = TLS13.Impl.Server.HandshakeTrace
module Sch = TLS13.Impl.Server.Schedule
module CK = Atlas.KeySchedule.ActiveClientClock
module SK = Atlas.KeySchedule.ActiveServerClock
module N = Atlas.KeySchedule.ActiveHandshake
module L = FStar.List.Tot
module SZ = FStar.SizeT

type reception (offered history pending:B.bytes) (capacity fuel:nat) = {
  physical:B.bytes;
  buffered:b:B.bytes{B.length b <= capacity};
  used:n:nat{n <= B.length offered};
  chunks:list B.bytes;
  left:n:nat{n <= fuel}
}

let consistent (#o #h #b:B.bytes) (#c #f:nat) (r:reception o h b c f) =
  BS.reads_authorized W.record_prefix_incomplete b r.chunks /\
  L.length r.chunks + r.left == f /\
  r.physical == BS.received_after h r.chunks /\ r.buffered == BS.received_after b r.chunks /\
  r.physical == B.append h (B.take r.used o) /\ r.buffered == B.append b (B.take r.used o) /\
  (r.left > 0 ==> not (W.record_prefix_incomplete r.buffered))

let receive (o h b:B.bytes) (capacity:nat{B.length b <= capacity}) (fuel:nat) (width:nat -> nat)
  : Tot (r:reception o h b capacity fuel{consistent r}) =
  let r = F.receive o h b capacity width fuel in
  let rd = F.reader o (B.length h) capacity width in
  R.record_more_realizes ();
  E.bytes_inverse h; E.bytes_inverse b;
  R.generate fuel R.record_more rd 0 (E.from_bytes h) (E.from_bytes b);
  R.bounded fuel R.record_more rd 0 (E.from_bytes h) (E.from_bytes b);
  let used = if L.length r.received < B.length h then 0 else L.length r.received - B.length h in
  {physical=E.to_bytes r.received;buffered=E.to_bytes r.pending;used=used;chunks=L.map E.to_bytes r.chunks;left=r.fuel_left}

let client_exhausted (#o #h #b:B.bytes) (#c:nat{SZ.fits c}) (fuel:SZ.t)
  (r:reception o h b c (SZ.v fuel){consistent r /\ r.left == 0}) : CB.completed_drive =
  {completed_drive_outcome=BS.DriveExhausted;completed_drive_pending_len=SZ.uint_to_t (B.length r.buffered);
   completed_drive_read_start=h;completed_drive_read_chunks=r.chunks;completed_drive_read_fuel=fuel}

let server_exhausted (#o #h #b:B.bytes) (#c:nat{SZ.fits c}) (fuel:SZ.t)
  (r:reception o h b c (SZ.v fuel){consistent r /\ r.left == 0}) : SB.completed_drive =
  {completed_drive_outcome=BS.DriveExhausted;completed_drive_pending_len=SZ.uint_to_t (B.length r.buffered);
   completed_drive_read_start=h;completed_drive_read_chunks=r.chunks;completed_drive_read_fuel=fuel}

let client (st:CS.connection_state) (draws:TLS13.Crypto.RandomTrace.trace) (o b:B.bytes)
  (c:nat{SZ.fits c /\ B.length b <= c}) (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes)
  (r:reception o (B.append st.cs_wire_log.raw_received b) b c (SZ.v fuel){consistent r /\ r.left == 0})
  : Tot (s:CH.step{CH.valid s /\ s.before == st /\ s.after == st /\ s.final_history == draws /\
      CH.step_received (B.append st.cs_wire_log.raw_received b) s.action == r.physical /\
      CH.step_sent B.empty s.action == B.empty /\
      CK.advance (CK.Read (SZ.v fuel)) s == Some (CK.Stop TLS13.Impl.Client.Driver.State.DriverWorkflowExhausted)}) =
  let op = client_exhausted fuel r in
  introduce exists pending. FStar.Seq.equal (FStar.Ghost.reveal op.completed_drive_read_start)
    (B.append st.cs_wire_log.raw_received pending) /\ CB.completed_drive_input pending op with b and ();
  {before=st;after=st;history=draws;final_history=draws;action=CH.Network net net app app op}

let server (st:CS.connection_state{not (Sch.local_available st)}) (o b:B.bytes)
  (c:nat{SZ.fits c /\ B.length b <= c}) (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes)
  (r:reception o (B.append st.cs_wire_log.raw_received b) b c (SZ.v fuel){consistent r /\ r.left == 0})
  : Tot (s:SH.step{(forall id sk. SH.valid id sk s) /\ s.before == st /\ s.after == st /\
      SH.step_received (B.append st.cs_wire_log.raw_received b) s.action == r.physical /\
      SH.step_sent B.empty s.action == B.empty /\ SH.step_draws s.action == [] /\
      SK.advance (SK.Read (SZ.v fuel)) s == Some (SK.Stop TLS13.Impl.Server.Driver.BufferedWorkflow.HandshakeExhausted)}) =
  let op = server_exhausted fuel r in
  introduce exists pending. FStar.Seq.equal (FStar.Ghost.reveal op.completed_drive_read_start)
    (B.append st.cs_wire_log.raw_received pending) /\ SB.completed_drive_input pending op with b and ();
  {before=st;after=st;action=SH.Network net net app app op}

module ST = TLS13.Impl.Server.Types
module SN = TLS13.Impl.Server.Network
module CM = TLS13.Impl.ConnectionState.Model
module CSL = TLS13.ConnectionState.Lemmas
module DW = TLS13.Impl.Parser.DecoderWF
module DS = TLS13.Impl.Server.Driver.State
module Seq = FStar.Seq

private let malformed_response : ST.server_buffer_response =
  {response={status=ST.DecodeError;network_out_len=0sz;app_out_len=0sz};consumed_len=0sz}

private let malformed_result (st:CS.connection_state) (wire net app:B.bytes)
  : Lemma (requires ST.server_end_to_end_invariant st /\
    not (W.record_prefix_incomplete wire) /\ DW.buffered_message st.cs_model.model_record.record_read wire == None)
    (ensures (let after = CM.local_fail_state st CM.tls_decode_error in
      SN.decoded_input_result st after malformed_response wire /\
      ST.server_network_bytes_end_to_end_correct st after malformed_response wire net app /\
      ST.server_network_consumed_input_projection st after malformed_response wire net app)) =
  let after = CM.local_fail_state st CM.tls_decode_error in
  let delta = {CS.delta_event=CS.ConnLocalEvent (CS.LocalFail CM.tls_decode_error);
    delta_raw_received=B.empty;delta_raw_sent=B.empty} in
  CM.lemma_local_fail_state_evolves st CM.tls_decode_error;
  assert (CS.legal_connection_delta st delta after);
  CSL.lemma_legal_connection_delta_full_log_consistent_for_role CS.ServerEndpoint st delta after;
  CSL.lemma_legal_connection_delta_raw_event_replay_consistent st delta after;
  CSL.lemma_connection_state_protected_raw_segmented_replay after;
  CSL.lemma_legal_connection_delta_sent_seal_replay_consistent st delta after;
  CSL.lemma_legal_connection_delta_received_decode_replay_consistent st delta after;
  Seq.lemma_eq_intro B.empty (Seq.slice net 0 0); Seq.lemma_eq_intro B.empty (Seq.slice app 0 0);
  assert (ST.decode_error_response st after malformed_response.response net app);
  reveal_opaque (`%SN.decoded_input_result) SN.decoded_input_result

module M = TLS13.Messages
module T = TLS13.Types
module GCH = TLS13.Wire.Generated.ClientHello
module RV = TLS13.Wire.Spec.RevealDecode

private let hello_prefix (st:CS.connection_state) (wire:B.bytes) (n:nat) (ch:GCH.clientHello)
  : Lemma (requires DW.buffered_message st.cs_model.model_record.record_read wire ==
      Some (n,M.TlsHandshake (M.ClientHello ch)))
    (ensures (n <= B.length wire /\ (let msg = M.TlsHandshake (M.ClientHello ch) in
      CS.event_raw_delta_legal st.cs_model (ST.received_message_event msg) B.empty (Seq.slice wire 0 n)))) =
  match W.parse_record_wire wire with
  | None -> ()
  | Some (outer,fragment,count) ->
    if count <= B.length wire && B.length wire >= 5 then (
      let raw = Seq.slice wire 0 count in
      if outer = T.Application_data then (
        match DW.protected_plaintext st.cs_model.model_record.record_read raw with
        | Some pt -> (match W.parse_tls_message pt.content_type pt.fragment with | Some _ | None -> ())
        | None -> ())
      else (
        match W.parse_tls_message outer fragment with
        | Some _ ->
          RV.lemma_parse_record_wire_prefix wire outer fragment count;
          introduce exists frag. W.parse_record_wire raw == Some (T.Handshake,frag,B.length raw) /\
            W.parse_tls_message T.Handshake frag == Some (M.TlsHandshake (M.ClientHello ch))
          with fragment and ()
        | None -> ()))

private let hello_result (st:CS.connection_state) (wire net app:B.bytes)
  (ch:GCH.clientHello) (n:SZ.t{SZ.v n <= B.length wire})
  : Lemma (requires ST.server_end_to_end_invariant st /\
    st.cs_model.model_control == CS.ControlHandshaking CS.HsAwaitingClientHello /\
    not (W.record_prefix_incomplete wire) /\ DW.buffered_message st.cs_model.model_record.record_read wire ==
      Some (SZ.v n,M.TlsHandshake (M.ClientHello ch)) /\
    SN.hello_ready st (B.length (W.serialize_handshake (M.ClientHello ch))))
    (ensures (let raw = Seq.slice wire 0 (SZ.v n) in let after = CM.received_client_hello_state st ch raw in
      let r = {ST.consumed_len=n;response={status=ST.StepOk;network_out_len=0sz;app_out_len=0sz}} in
      SN.decoded_input_result st after r wire /\ ST.server_network_bytes_end_to_end_correct st after r wire net app /\
      ST.server_network_consumed_input_projection st after r wire net app)) =
  let msg = M.TlsHandshake (M.ClientHello ch) in
  let raw = Seq.slice wire 0 (SZ.v n) in let after = CM.received_client_hello_state st ch raw in
  let delta = ST.received_message_delta msg raw in
  hello_prefix st wire (SZ.v n) ch;
  CM.lemma_received_client_hello_state_evolves st ch raw;
  assert (CS.legal_connection_delta st delta after);
  CSL.lemma_legal_connection_delta_full_log_consistent_for_role CS.ServerEndpoint st delta after;
  CSL.lemma_legal_connection_delta_raw_event_replay_consistent st delta after;
  CSL.lemma_connection_state_protected_raw_segmented_replay after;
  CSL.lemma_legal_connection_delta_sent_seal_replay_consistent st delta after;
  CSL.lemma_legal_connection_delta_received_decode_replay_consistent st delta after;
  Seq.lemma_eq_intro B.empty (Seq.slice net 0 0); Seq.lemma_eq_intro B.empty (Seq.slice app 0 0);
  let resp = {ST.status=ST.StepOk;network_out_len=0sz;app_out_len=0sz} in
  let r = {ST.consumed_len=n;response=resp} in
  assert (ST.legal_network_response st after resp msg raw net app);
  assert (ST.server_end_to_end_invariant after);
  assert (ST.server_network_bytes_end_to_end_correct st after r wire net app);
  assert (ST.server_network_step_ok_consumed_prefix st after r wire);
  assert (TLS13.Impl.Client.Types.received_tls_raw_delta_legal st msg raw);
  assert (ST.server_decoded_message_event_projection st after resp msg raw net app);
  assert (ST.server_network_step_ok_received_decode_projection st after r wire net app);
  assert (ST.server_network_consumed_input_projection st after r wire net app);
  assert (SN.client_hello_result st after r wire);
  assert (SN.awaiting_hello_result st wire == (ST.StepOk,SZ.v n,after));
  reveal_opaque (`%SN.decoded_input_result) SN.decoded_input_result;
  assert (SN.decoded_input_result st after r wire)

private let canonical_prefix (wire:B.bytes) (n:nat{n <= B.length wire}) (outer:T.content_type) (frag:B.bytes)
  : Lemma (requires DW.supported_header wire /\ Seq.index wire 2 == 0x03uy /\
      W.parse_record_wire wire == Some (outer,frag,n))
    (ensures W.parse_record (Seq.slice wire 0 n) == Some (outer,frag,n)) =
  let flen = 256 * FStar.UInt8.v (Seq.index wire 3) + FStar.UInt8.v (Seq.index wire 4) in
  if B.length wire < 5 + flen then RV.lemma_parse_record_wire_none_incomplete wire else (
    RV.lemma_parse_record_wire_from_header wire;
    let raw = Seq.slice wire 0 n in
    RV.lemma_parse_record_wire_prefix wire outer frag n;
    RV.lemma_parse_record_from_header raw;
    W.lemma_parse_record_implies_parse_record_wire raw)

module Rec = TLS13.Record.Spec

private let initial_shape (msg:M.tls_message) = match msg with
  | M.TlsHandshake (M.ClientHello _) | M.TlsHandshake (M.ServerHello _) | M.TlsHandshake M.HelloRetryRequest
  | M.TlsChangeCipherSpec -> True | _ -> False

module CT = TLS13.Impl.Client.Types
module CL = TLS13.ConnectionLog

let decoded_prefix (st:CS.connection_state) (wire:B.bytes) (n:nat) (msg:M.tls_message)
  : Lemma (requires DW.buffered_message st.cs_model.model_record.record_read wire == Some (n,msg))
    (ensures ((st.cs_model.model_record.record_read == Rec.initial_direction_state ==> initial_shape msg) /\ n <= B.length wire /\
      (ST.server_state_correct st /\ not (CS.network_message_is_cleartext CL.Received msg) ==>
        ST.server_protected_record_decode_correct st (Seq.slice wire 0 n) msg) /\
      CS.event_raw_delta_legal st.cs_model (ST.received_message_event msg) B.empty (Seq.slice wire 0 n))) =
  let read = st.cs_model.model_record.record_read in
  match W.parse_record_wire wire with
  | None -> ()
  | Some (outer,frag,count) ->
    if count <= B.length wire && B.length wire >= 5 then (
      let raw = Seq.slice wire 0 count in
      if outer = T.Application_data then (
        match W.parse_record raw with
        | Some (T.Application_data,cipher,k) ->
          if k = B.length raw then (
            W.lemma_parse_record_implies_parse_record_wire raw;
            CSL.lemma_parse_record_full_raw_records_exactly raw T.Application_data cipher;
            (if ST.server_state_correct st then ST.lemma_server_state_correct_record_read_key_schedule_projection st);
            match Rec.open_record read (CT.record_header_aad raw) cipher with
            | Some (opened,_) -> (match W.parse_plaintext opened with
              | Some pt -> (match W.parse_tls_message pt.content_type pt.fragment with
                | Some m ->
                  if DW.message_allowed true (Seq.index wire 2 = 0x03uy) outer m && pt.content_type <> T.Invalid then (
                    assert (n == count /\ msg == m);
                    assert (CT.protected_record_opened st raw cipher opened);
                    assert (CT.protected_record_decodes_to_message st raw msg);
                    (if ST.server_state_correct st then assert (ST.server_protected_record_decode_uses_scheduled_read_key st raw));
                    assert (CS.protected_record_count CL.Received msg == 1))
                | None -> ())
              | None -> ())
            | None -> ())
        | _ -> ())
      else match W.parse_tls_message outer frag with
      | None -> ()
      | Some m ->
        (match m with
         | M.TlsHandshake (M.ClientHello ch) -> hello_prefix st wire n ch
         | M.TlsHandshake (M.ServerHello sh) ->
           canonical_prefix wire count outer frag;
           DW.lemma_parse_record_full_eq_serialize raw outer frag;
           W.lemma_parse_tls_message_round_trip outer frag;
           Seq.lemma_eq_elim frag (W.serialize_handshake (M.ServerHello sh));
           RV.lemma_serialize_tls_message_handshake (M.ServerHello sh)
         | M.TlsHandshake M.HelloRetryRequest ->
           canonical_prefix wire count outer frag; CSL.lemma_parse_record_full_raw_records_exactly raw outer frag
         | M.TlsChangeCipherSpec ->
           canonical_prefix wire count outer frag; DW.lemma_parse_record_full_eq_serialize raw outer frag;
           RV.lemma_parse_tls_message_change_cipher_spec frag;
           Seq.lemma_eq_elim frag (snd (W.serialize_tls_message m)); RV.lemma_serialize_tls_message_change_cipher_spec ()
         | M.TlsHandshake _ | _ -> ()))

private let clear_result (st:CS.connection_state) (wire net app:B.bytes)
  (msg:M.tls_message) (count:nat)
  : Lemma (requires ST.server_end_to_end_invariant st /\ not (W.record_prefix_incomplete wire) /\
    st.cs_model.model_record.record_read == Rec.initial_direction_state /\
    st.cs_model.model_control == CS.ControlHandshaking CS.HsAwaitingClientHello /\
    DW.buffered_message Rec.initial_direction_state wire == Some (count,msg) /\ SZ.fits (B.length wire))
    (ensures (let status,n,after = SN.awaiting_hello_result st wire in
      n <= B.length wire /\ (status == ST.StepOk \/ status == ST.IllegalTransition) /\
      (if SZ.fits n then
       let resp = {ST.consumed_len=SZ.uint_to_t n;response={status=status;network_out_len=0sz;app_out_len=0sz}} in
       SN.decoded_input_result st after resp wire /\ ST.server_network_bytes_end_to_end_correct st after resp wire net app /\
       ST.server_network_consumed_input_projection st after resp wire net app /\
       SH.selection_same st after /\ after.cs_wire_log.raw_received == B.append st.cs_wire_log.raw_received (B.take n wire)
       else False))) =
  decoded_prefix st wire count msg;
  let raw = B.take count wire in
  let status,n,after = SN.awaiting_hello_result st wire in
  assert (n <= B.length wire);
  let response = {ST.status=status;network_out_len=0sz;app_out_len=0sz} in
  let r = {ST.consumed_len=SZ.uint_to_t n;response=response} in
  Seq.lemma_eq_elim (B.take 0 wire) B.empty;
  Seq.lemma_eq_elim (B.append st.cs_wire_log.raw_received B.empty) st.cs_wire_log.raw_received;
  if status = ST.IllegalTransition then (
    assert (n == 0 /\ after == st);
    (match msg with | M.TlsHandshake h -> (match h with | M.ClientHello _ | _ -> ()) | _ -> ());
    assert (SN.client_hello_result st st r wire);
    reveal_opaque (`%SN.decoded_input_result) SN.decoded_input_result)
  else match msg with
  | M.TlsHandshake (M.ClientHello ch) -> hello_result st wire net app ch (SZ.uint_to_t count)
  | M.TlsChangeCipherSpec ->
    let delta = ST.received_message_delta msg raw in
    CM.lemma_received_change_cipher_spec_state_evolves st raw;
    assert (CS.legal_connection_delta st delta after);
    CSL.lemma_legal_connection_delta_full_log_consistent_for_role CS.ServerEndpoint st delta after;
    CSL.lemma_legal_connection_delta_raw_event_replay_consistent st delta after;
    CSL.lemma_connection_state_protected_raw_segmented_replay after;
    CSL.lemma_legal_connection_delta_sent_seal_replay_consistent st delta after;
    CSL.lemma_legal_connection_delta_received_decode_replay_consistent st delta after;
    Seq.lemma_eq_intro B.empty (Seq.slice net 0 0); Seq.lemma_eq_intro B.empty (Seq.slice app 0 0);
    assert (ST.legal_network_response st after response msg raw net app);
    assert (ST.server_end_to_end_invariant after);
    assert (ST.server_network_step_ok_consumed_prefix st after r wire);
    assert (TLS13.Impl.Client.Types.received_tls_raw_delta_legal st msg raw);
    assert (ST.server_decoded_message_event_projection st after response msg raw net app);
    assert (ST.server_network_step_ok_received_decode_projection st after r wire net app);
    reveal_opaque (`%SN.decoded_input_result) SN.decoded_input_result
  | M.TlsHandshake _ | _ -> ()

private let dispatch_result (st:CS.connection_state) (wire net app:B.bytes)
  : Lemma (requires ST.server_end_to_end_invariant st /\ not (W.record_prefix_incomplete wire) /\
    st.cs_model.model_record.record_read == Rec.initial_direction_state /\
    st.cs_model.model_control == CS.ControlHandshaking CS.HsAwaitingClientHello /\ SZ.fits (B.length wire))
    (ensures (let status,n,after = SN.awaiting_hello_result st wire in
      n <= B.length wire /\ (status == ST.StepOk \/ status == ST.DecodeError \/ status == ST.IllegalTransition) /\
      after.cs_model.model_config == st.cs_model.model_config /\
      (DW.protected_input_rejected Rec.initial_direction_state wire ==> status == ST.DecodeError) /\
      (if SZ.fits n then
       let resp = {ST.consumed_len=SZ.uint_to_t n;response={status=status;network_out_len=0sz;app_out_len=0sz}} in
       SN.decoded_input_result st after resp wire /\ ST.server_network_bytes_end_to_end_correct st after resp wire net app /\
       ST.server_network_consumed_input_projection st after resp wire net app /\
       SH.selection_same st after /\ after.cs_wire_log.raw_received == B.append st.cs_wire_log.raw_received (B.take n wire)
       else False))) =
  if DW.protected_input_rejected Rec.initial_direction_state wire then DW.buffered_message_rejected Rec.initial_direction_state wire;
  match DW.buffered_message Rec.initial_direction_state wire with
  | Some (count,msg) -> clear_result st wire net app msg count;
    (match msg with | M.TlsHandshake h -> (match h with | M.ClientHello _ | _ -> ()) | _ -> ())
  | None ->
    malformed_result st wire net app;
    Seq.lemma_eq_elim (B.take 0 wire) B.empty;
    Seq.append_empty_r st.cs_wire_log.raw_received;
    Seq.lemma_eq_elim (B.append st.cs_wire_log.raw_received B.empty) st.cs_wire_log.raw_received

private let finish_result (st:CS.connection_state) (wire:B.bytes) : GTot (ST.server_status & nat & CS.connection_state) =
  let status,n = SN.awaiting_finished_result st wire in
  let after = if status = ST.DecodeError then CM.local_fail_state st CM.tls_decode_error
    else if n > B.length wire then st else let raw = B.take n wire in
    match status,DW.buffered_message st.cs_model.model_record.record_read wire with
    | ST.StepOk,Some (_,M.TlsHandshake (M.Finished fin)) -> CM.received_client_finished_state st fin raw
    | ST.StepOk,Some (_,M.TlsChangeCipherSpec) -> CM.received_change_cipher_spec_state st raw
    | ST.ConnectionFailed,Some (_,M.TlsAlert a) -> CM.received_alert_failure_state st a raw
    | _ -> st in
  status,n,after

private let delivered (st after:CS.connection_state) (raw net app:B.bytes) (msg:M.tls_message) (response:ST.server_response)
  : Lemma (requires ST.server_end_to_end_invariant st /\ CS.legal_connection_delta st (ST.received_message_delta msg raw) after /\
    TLS13.Spec.StateMachine.Reachability.connection_state_consistent after /\
    after.cs_model.model_config == st.cs_model.model_config /\
    response.app_out_len == 0sz /\ response.network_out_len == 0sz /\
    (match msg with | M.TlsAlert a -> a <> T.Close_notify /\ response.status == ST.ConnectionFailed
     | M.TlsHandshake (M.Finished _) | M.TlsChangeCipherSpec -> response.status == ST.StepOk | _ -> False) /\
    (not (CS.network_message_is_cleartext CL.Received msg) ==> ST.server_protected_record_decode_correct st raw msg))
    (ensures ST.server_end_to_end_invariant after /\ ST.legal_network_response st after response msg raw net app /\
      TLS13.Spec.StateMachine.Canonical.received_event_nonempty_decode_projection st.cs_model (ST.received_message_event msg) raw) =
  let delta = ST.received_message_delta msg raw in
  ST.lemma_server_received_message_event_decode_projection st msg raw;
  CSL.lemma_legal_connection_delta_full_log_consistent_for_role CS.ServerEndpoint st delta after;
  CSL.lemma_legal_connection_delta_raw_event_replay_consistent st delta after;
  CSL.lemma_connection_state_protected_raw_segmented_replay after;
  CSL.lemma_legal_connection_delta_sent_seal_replay_consistent st delta after;
  CSL.lemma_legal_connection_delta_received_decode_replay_consistent st delta after;
  Seq.lemma_eq_intro B.empty (Seq.slice net 0 0); Seq.lemma_eq_intro B.empty (Seq.slice app 0 0);
  match msg with | M.TlsAlert _ | M.TlsChangeCipherSpec | M.TlsHandshake (M.Finished _) -> () | _ -> false_elim ()

private let finish_decoded (st:CS.connection_state) (wire net app:B.bytes) (count:nat) (msg:M.tls_message)
  : Lemma (requires ST.server_end_to_end_invariant st /\ not (W.record_prefix_incomplete wire) /\
    st.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent /\
    DW.buffered_message st.cs_model.model_record.record_read wire == Some (count,msg) /\ SZ.fits (B.length wire))
    (ensures (let status,n,after = finish_result st wire in
      n <= B.length wire /\ (status == ST.StepOk \/ status == ST.ConnectionFailed \/ status == ST.IllegalTransition) /\
      after.cs_model.model_config == st.cs_model.model_config /\
      (if SZ.fits n then
       let resp = {ST.consumed_len=SZ.uint_to_t n;response={status=status;network_out_len=0sz;app_out_len=0sz}} in
       SN.decoded_input_result st after resp wire /\ ST.server_network_bytes_end_to_end_correct st after resp wire net app /\
       ST.server_network_consumed_input_projection st after resp wire net app /\
       SH.selection_same st after /\ after.cs_wire_log.raw_received == B.append st.cs_wire_log.raw_received (B.take n wire)
       else False))) =
  decoded_prefix st wire count msg;
  let status,n,after = finish_result st wire in
  let raw = B.take count wire in
  (match msg with | M.TlsHandshake h -> (match h with | M.Finished _ | _ -> ()) | M.TlsAlert _ | _ -> ());
  assert (n <= B.length wire);
  let response = {ST.status=status;network_out_len=0sz;app_out_len=0sz} in
  let r = {ST.consumed_len=SZ.uint_to_t n;response=response} in
  if status = ST.IllegalTransition then (
    Seq.lemma_eq_elim (B.take 0 wire) B.empty; Seq.append_empty_r st.cs_wire_log.raw_received;
    assert (n == 0 /\ after == st);
    (match msg with | M.TlsHandshake (M.ClientHello _) | _ -> ());
    assert (SN.client_hello_result st after r wire);
    reveal_opaque (`%SN.decoded_input_result) SN.decoded_input_result)
  else (
    (match msg with
     | M.TlsHandshake (M.Finished fin) -> CM.lemma_received_client_finished_state_evolves st fin raw
     | M.TlsChangeCipherSpec -> CM.lemma_received_change_cipher_spec_state_evolves st raw
     | M.TlsAlert a -> CM.lemma_received_alert_failure_state_evolves st a raw
     | _ -> false_elim ());
    assert (CS.legal_connection_delta st (ST.received_message_delta msg raw) after);
    delivered st after raw net app msg response;
    assert (ST.server_network_bytes_end_to_end_correct st after r wire net app);
    assert (ST.server_decoded_message_event_projection st after response msg raw net app);
    assert (CT.received_tls_raw_delta_legal st msg raw);
    (match msg with | M.TlsHandshake (M.Finished _) | M.TlsChangeCipherSpec ->
       assert (ST.server_network_step_ok_consumed_prefix st after r wire);
       assert (ST.server_network_step_ok_received_decode_projection st after r wire net app)
     | M.TlsAlert _ -> assert (ST.server_network_connection_failed_consumed_prefix st after r wire net app)
     | _ -> false_elim ());
    assert (ST.server_network_consumed_input_projection st after r wire net app);
    reveal_opaque (`%SN.decoded_input_result) SN.decoded_input_result)

let read_phase (st:CS.connection_state) =
  (st.cs_model.model_control == CS.ControlHandshaking CS.HsAwaitingClientHello /\
    st.cs_model.model_record.record_read == Rec.initial_direction_state) \/
  st.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent

let dispatch (st:CS.connection_state{read_phase st}) (wire:B.bytes) =
  if st.cs_model.model_control = CS.ControlHandshaking CS.HsAwaitingClientHello
  then SN.awaiting_hello_result st wire else finish_result st wire

let finished_success (st:CS.connection_state{st.cs_model.model_control ==
    CS.ControlHandshaking CS.HsServerFinishedSent}) (wire:B.bytes) :
  Lemma (let status,n,after = dispatch st wire in status == ST.StepOk /\ n <= B.length wire ==>
    (match DW.buffered_message st.cs_model.model_record.record_read wire with
     | Some (_,M.TlsChangeCipherSpec) -> after.cs_model == st.cs_model
     | Some (_,M.TlsHandshake (M.Finished _)) -> after.cs_model.model_control == CS.ControlApplicationData
     | _ -> False)) =
  match DW.buffered_message st.cs_model.model_record.record_read wire with
  | Some (_,M.TlsHandshake h) -> (match h with | M.Finished _ -> () | _ -> ())
  | Some (_,M.TlsChangeCipherSpec) | _ -> ()

let ready_result (st:CS.connection_state{read_phase st}) (wire net app:B.bytes)
  : Lemma (requires ST.server_end_to_end_invariant st /\ not (W.record_prefix_incomplete wire) /\ SZ.fits (B.length wire))
    (ensures (let status,n,after = dispatch st wire in
      n <= B.length wire /\ status <> ST.NeedMoreInput /\ after.cs_model.model_config == st.cs_model.model_config /\
      (DW.protected_input_rejected st.cs_model.model_record.record_read wire ==> status == ST.DecodeError) /\
      (if SZ.fits n then
       let resp = {ST.consumed_len=SZ.uint_to_t n;response={status=status;network_out_len=0sz;app_out_len=0sz}} in
       SN.decoded_input_result st after resp wire /\ ST.server_network_bytes_end_to_end_correct st after resp wire net app /\
       ST.server_network_consumed_input_projection st after resp wire net app /\
       SH.selection_same st after /\ after.cs_wire_log.raw_received == B.append st.cs_wire_log.raw_received (B.take n wire)
       else False))) =
  if st.cs_model.model_control = CS.ControlHandshaking CS.HsAwaitingClientHello then dispatch_result st wire net app
  else (
    let read = st.cs_model.model_record.record_read in
    if DW.protected_input_rejected read wire then DW.buffered_message_rejected read wire;
    match DW.buffered_message read wire with
    | Some (n,msg) -> finish_decoded st wire net app n msg
    | None -> malformed_result st wire net app; Seq.lemma_eq_elim (B.take 0 wire) B.empty;
      Seq.append_empty_r st.cs_wire_log.raw_received)

private let completed (st after:CS.connection_state) (net app:B.bytes) (op:SB.completed_drive)
  (result:SB.buffered_network_result) (left:SZ.t{SZ.v left > 0})
  : Lemma (requires (let wire = SB.result_input result in
      let resp = result.buffered_network_read.network_read_buffer_resp in
      let status = resp.response.status in
      SB.completed_drive_received_input st op /\ L.length (FStar.Ghost.reveal op.completed_drive_read_chunks) + SZ.v left ==
        SZ.v (FStar.Ghost.reveal op.completed_drive_read_fuel) /\
      op.completed_drive_outcome == (if status = ST.StepOk then BS.DriveYield result resp.consumed_len () left
        else BS.DriveReject result status left) /\
      status <> ST.NeedMoreInput /\ not (W.record_prefix_incomplete wire) /\
      (DW.protected_input_rejected st.cs_model.model_record.record_read wire ==> status == ST.DecodeError) /\
      SN.decoded_input_result st after resp wire /\ ST.server_network_bytes_end_to_end_correct st after resp wire net app /\
      ST.server_network_consumed_input_projection st after resp wire net app))
    (ensures SB.completed_drive_correct st after net net app app op) =
  if result.buffered_network_read.network_read_buffer_resp.response.status = ST.StepOk then () else ()

let server_step (st:CS.connection_state{ST.server_end_to_end_invariant st /\ read_phase st /\ not (Sch.local_available st)})
  (o:B.bytes) (b:B.bytes{B.length b <= SZ.v DS.driver_rx_capacity})
  (fuel:SZ.t{SZ.v fuel > 0}) (outer:pos) (net app:B.bytes)
  (r:reception o (B.append st.cs_wire_log.raw_received b) b (SZ.v DS.driver_rx_capacity) (SZ.v fuel){consistent r})
  : GTot (result:(SH.step & SK.cursor & B.bytes & nat){
    let s,pc,pending,used = result in
    let history = B.append st.cs_wire_log.raw_received b in
    (forall id sk. SH.valid id sk s) /\ s.before == st /\ SK.advance (SK.Read outer) s == Some pc /\
    used <= B.length o /\ B.length pending <= SZ.v DS.driver_rx_capacity /\
    used == r.used /\
    (if r.left = 0 then pc == SK.Stop TLS13.Impl.Server.Driver.BufferedWorkflow.HandshakeExhausted
     else let status,count,after = dispatch st r.buffered in
       count <= B.length r.buffered /\ s.after == after /\ pending == B.drop count r.buffered /\
       pc == (if status = ST.StepOk then SK.boundary (outer-1) after
         else SK.Stop TLS13.Impl.Server.Driver.BufferedWorkflow.HandshakeStepFailed)) /\
    SH.step_received history s.action == B.append history (B.take used o) /\
    SH.step_received history s.action == B.append s.after.cs_wire_log.raw_received pending /\
    SH.step_sent B.empty s.action == B.empty /\ SH.step_draws s.action == [] /\
    ST.server_end_to_end_invariant s.after /\ s.after.cs_model.model_config == st.cs_model.model_config /\
    (match s.action with
     | SH.Network _ _ _ _ op -> FStar.Ghost.reveal op.completed_drive_read_start == history /\
       FStar.Ghost.reveal op.completed_drive_read_fuel == fuel /\
       SZ.v op.completed_drive_pending_len == B.length pending
     | _ -> False)}) =
  let h = B.append st.cs_wire_log.raw_received b in
  R.received_append st.cs_wire_log.raw_received b r.chunks;
  if r.left = 0 then (
    let op = server_exhausted fuel r in
    introduce exists saved. Seq.equal (FStar.Ghost.reveal op.completed_drive_read_start)
      (B.append st.cs_wire_log.raw_received saved) /\ SB.completed_drive_input saved op with b and ();
    {SH.before=st;after=st;action=SH.Network net net app app op},
    SK.Stop TLS13.Impl.Server.Driver.BufferedWorkflow.HandshakeExhausted,r.buffered,r.used)
  else (
    assert (r.left > 0);
    let wire = r.buffered in
    let status,n,after = dispatch st wire in
    ready_result st wire net app;
    assert (n <= B.length wire);
    let count = SZ.uint_to_t n in let len = SZ.uint_to_t (B.length wire) in
    let pending = B.drop n wire in let remaining = SZ.uint_to_t (B.length pending) in
    let resp = {ST.consumed_len=count;response={status=status;network_out_len=0sz;app_out_len=0sz}} in
    let result = {SB.buffered_network_read={network_read_prefix=wire;network_read_len=len;
        network_read_buffer_resp=resp;network_read_written=0sz};buffered_network_new_len=remaining} in
    let left : l:SZ.t{SZ.v l == r.left /\ SZ.v l > 0} = SZ.uint_to_t r.left in
    let outcome = if status = ST.StepOk then BS.DriveYield result count () left else BS.DriveReject result status left in
    let op = {SB.completed_drive_outcome=outcome;completed_drive_pending_len=remaining;
      completed_drive_read_start=h;completed_drive_read_chunks=r.chunks;completed_drive_read_fuel=fuel} in
    introduce exists saved. Seq.equal (FStar.Ghost.reveal op.completed_drive_read_start)
      (B.append st.cs_wire_log.raw_received saved) /\ SB.completed_drive_input saved op with b and ();
    TLS13.Impl.Server.SignaturePreservation.network st after resp wire net app;
    assert (SB.completed_drive_received_input st op);
    assert (SN.decoded_input_result st after resp wire);
    completed st after net app op result left;
    FStar.Seq.Properties.lemma_split wire n;
    Seq.lemma_eq_elim wire (B.append (B.take n wire) pending);
    Seq.append_assoc st.cs_wire_log.raw_received (B.take n wire) pending;
    let pc = if status = ST.StepOk then SK.boundary (outer-1) after
      else SK.Stop TLS13.Impl.Server.Driver.BufferedWorkflow.HandshakeStepFailed in
    {SH.before=st;after=after;action=SH.Network net net app app op},pc,pending,r.used)

let server_read (st:CS.connection_state{ST.server_end_to_end_invariant st /\ read_phase st /\ not (Sch.local_available st)})
  (offered:B.bytes) (pending:B.bytes{B.length pending <= SZ.v DS.driver_rx_capacity}) (width:nat -> nat)
  (fuel:SZ.t{SZ.v fuel > 0}) (outer:pos) (net app:B.bytes) =
  let r = receive offered (B.append st.cs_wire_log.raw_received pending) pending (SZ.v DS.driver_rx_capacity)
    (SZ.v fuel) width in
  server_step st offered pending fuel outer net app r

module Source = Atlas.KeySchedule.ActiveSigningSource
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Journal = Atlas.KeySchedule.ActiveServerJournal
module Mil = Atlas.KeySchedule.ActiveServerMilestone

let server_quantum (st:CS.connection_state{ST.server_end_to_end_invariant st /\
    read_phase st /\ not (Sch.local_available st)})
  (offered:B.bytes) (pending:B.bytes{B.length pending <= SZ.v DS.driver_rx_capacity}) (width:nat -> nat)
  (fuel:SZ.t{SZ.v fuel > 0}) (outer:pos) (net app:B.bytes) (cap:nat)
  : GTot (v:(SK.cursor & B.bytes & N.quantum CS.connection_state N.Server (B.length offered) cap){
      let pc,left,q = v in (forall (src:Auth.source). st.cs_model.model_config == src.cfg ==> Source.acts src st q) /\
      ST.server_end_to_end_invariant q.local' /\ q.outcome == SK.public_status pc /\
      B.length left <= SZ.v DS.driver_rx_capacity /\ q.emitted == B.empty /\
      q.draws == [] /\ q.attempts == [] /\ q.milestones == (if
        st.cs_model.model_control = CS.ControlHandshaking CS.HsServerFinishedSent &&
        q.local'.cs_model.model_control = CS.ControlApplicationData then [N.VerifiedClientFinished] else []) /\
      B.append (B.append st.cs_wire_log.raw_received pending) (B.take q.consumed offered) ==
        B.append q.local'.cs_wire_log.raw_received left}) =
  let s,pc,left,used = server_read st offered pending width fuel outer net app in
  let ms:list (N.milestone N.Server) = if st.cs_model.model_control = CS.ControlHandshaking CS.HsServerFinishedSent &&
    s.after.cs_model.model_control = CS.ControlApplicationData then [N.VerifiedClientFinished] else [] in
  let q:N.quantum CS.connection_state N.Server (B.length offered) cap =
    {local'=s.after;consumed=used;emitted=B.empty;draws=[];attempts=[];milestones=ms;outcome=SK.public_status pc} in
  (match s.action with
   | SH.Network _ _ _ _ op -> (match op.completed_drive_outcome with | BS.DriveYield _ _ _ _ | _ -> ())
   | _ -> false_elim ());
  introduce forall (src:Auth.source). st.cs_model.model_config == src.cfg ==> Source.acts src st q
  with introduce _ ==> _ with (
   introduce exists (v:SH.step). SH.valid src.cred.identity src.cred.scalar v /\ v.before == st /\ v.after == q.local' /\
    Journal.signing_attempts (Journal.quantum src.cred src.signer v) == q.attempts /\
    Mil.milestones src.cred src.signer v == q.milestones /\
    (q.outcome == N.Running ==> SH.continuing v.action /\ SH.write_complete v.action /\
      v.after.cs_model.model_config == src.cfg) with s and ());
  pc,left,q
