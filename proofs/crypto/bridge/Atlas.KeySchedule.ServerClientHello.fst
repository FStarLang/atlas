module Atlas.KeySchedule.ServerClientHello

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module Q = TLS13.Impl.ConnectionState.Queries
module Bounds = TLS13.Impl.ConnectionState.Bounds
module ST = TLS13.Impl.Server.Types
module SN = TLS13.Impl.Server.Network
module HT = TLS13.Impl.Server.HandshakeTrace
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BS = Common.BufferedStream
module Clear = Atlas.KeySchedule.CleartextWire
module Transport = Atlas.KeySchedule.ClientFlightTransport
module Read = Atlas.KeySchedule.ReadReplay
module History = Common.TCP.History
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module CH = TLS13.Wire.Generated.ClientHello
module Seq = FStar.Seq
module SZ = FStar.SizeT
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let ready (hello:CH.clientHello) (st:CS.connection_state) : GTot prop =
  B.length (W.serialize_handshake (M.ClientHello hello)) <= Bounds.max_client_hello_len /\
  Q.client_hello_receive_ready st (B.length (W.serialize_handshake (M.ClientHello hello)))

let received (step:HT.step) : GTot B.bytes =
  match step.action with
  | HT.Network _ _ _ _ result ->
    BS.received_after (Ghost.reveal result.completed_drive_read_start)
      (Ghost.reveal result.completed_drive_read_chunks)
  | _ -> step.before.cs_wire_log.raw_received

let input_history (identity secret:B.bytes) (step:HT.step)
  : Lemma
      (requires HT.valid identity secret step /\ HT.Network? step.action /\
        ST.server_connection_control_not_failed step.before)
      (ensures (match step.action with
        | HT.Network _ _ _ _ result ->
          (match result.completed_drive_outcome with
           | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
             received step == B.append step.before.cs_wire_log.raw_received (BN.result_input input)
           | _ -> True)
        | _ -> False))
  =
  match step.action with
  | HT.Network _ _ _ _ result ->
    let pending = ID.indefinite_description_ghost B.bytes (fun pending ->
      Seq.equal (Ghost.reveal result.completed_drive_read_start)
        (B.append step.before.cs_wire_log.raw_received pending) /\
      BN.completed_drive_input pending result) in
    Seq.lemma_eq_elim (Ghost.reveal result.completed_drive_read_start)
      (B.append step.before.cs_wire_log.raw_received pending);
    let chunks = Ghost.reveal result.completed_drive_read_chunks in
    Read.received_append step.before.cs_wire_log.raw_received pending chunks;
    (match result.completed_drive_outcome with
     | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
       Seq.lemma_eq_elim (BN.result_input input) (BS.received_after pending chunks)
     | BS.DriveExhausted -> ()
     | _ -> false_elim ())
  | _ -> false_elim ()

let actual (hello:CH.clientHello{Clear.profile (M.ClientHello hello)})
  (identity secret:B.bytes) (step:HT.step) (tail:B.bytes)
  : Lemma
      (requires HT.valid identity secret step /\ HT.Network? step.action /\
        ST.server_connection_control_not_failed step.before /\
        History.bytes_exact_prefix (received step)
          (B.append step.before.cs_wire_log.raw_received (B.append (Clear.packet (M.ClientHello hello)) tail)))
      (ensures HT.step_draws step.action == [] /\
        HT.step_sent step.before.cs_wire_log.raw_sent step.action == step.before.cs_wire_log.raw_sent /\
        (match step.action with
         | HT.Network _ _ _ _ result ->
           (match result.completed_drive_outcome with
            | BS.DriveYield _ consumed _ _ ->
              ready hello step.before /\ SZ.v consumed == B.length (Clear.packet (M.ClientHello hello)) /\
              step.after == CM.received_client_hello_state step.before hello (Clear.packet (M.ClientHello hello))
            | BS.DriveReject _ error _ ->
              not (ready hello step.before) /\ error == ST.IllegalTransition /\ step.after == step.before
            | BS.DriveExhausted -> step.after == step.before
            | _ -> False)
         | _ -> False))
  =
  input_history identity secret step;
  match step.action with
  | HT.Network _ _ _ _ result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
       let bytes = BN.result_input input in
       Transport.prefix_cancel step.before.cs_wire_log.raw_received bytes
         (B.append (Clear.packet (M.ClientHello hello)) tail);
       Clear.complete_message_prefix (M.ClientHello hello) step.before.cs_model.model_record.record_read bytes tail;
       reveal_opaque (`%SN.decoded_input_result) SN.decoded_input_result
     | BS.DriveExhausted -> ()
     | _ -> false_elim ())
  | _ -> false_elim ()

let state (hello:CH.clientHello) (before after:CS.connection_state) (raw:B.bytes)
  : Lemma
      (requires after == CM.received_client_hello_state before hello raw)
      (ensures
        after.cs_model.model_config == before.cs_model.model_config /\
        after.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\
        after.cs_model.model_handshake.hs_client_hello == Some hello /\
        after.cs_model.model_handshake.hs_keys == before.cs_model.model_handshake.hs_keys /\
        after.cs_model.model_record == before.cs_model.model_record /\
        after.cs_model.model_handshake.hs_transcript ==
          B.append before.cs_model.model_handshake.hs_transcript (W.serialize_handshake (M.ClientHello hello)) /\
        after.cs_wire_log.raw_sent == before.cs_wire_log.raw_sent /\
        after.cs_wire_log.raw_received == B.append before.cs_wire_log.raw_received raw)
  =
  Seq.lemma_eq_intro (B.append before.cs_wire_log.raw_sent B.empty) before.cs_wire_log.raw_sent;
  Seq.lemma_eq_elim (B.append before.cs_wire_log.raw_sent B.empty) before.cs_wire_log.raw_sent
