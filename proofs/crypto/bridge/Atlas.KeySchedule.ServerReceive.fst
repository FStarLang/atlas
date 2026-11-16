module Atlas.KeySchedule.ServerReceive

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module ST = TLS13.Impl.Server.Types
module SN = TLS13.Impl.Server.Network
module DW = TLS13.Impl.Parser.DecoderWF
module HT = TLS13.Impl.Server.HandshakeTrace
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module BS = Common.BufferedStream
module M = TLS13.Messages
module CL = TLS13.ConnectionLog
module Input = Atlas.KeySchedule.ServerInput
module Await = Atlas.KeySchedule.ServerAwaitFinished
module Read = Atlas.KeySchedule.ReadReplay
module Decode = Atlas.KeySchedule.RecordRead
module Fin = Atlas.KeySchedule.FinishedTransition
module E = Atlas.KeySchedule.Encoding
module Seq = FStar.Seq
module SP = FStar.Seq.Properties
module L = FStar.List.Tot
module SZ = FStar.SizeT
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let pending_input (before after:CS.connection_state) (received pending:B.bytes)
  (old_network network old_app app:B.bytes) (result:BN.completed_drive)
  : Lemma
      (requires Await.waiting before /\
        BN.completed_drive_correct before after old_network network old_app app result /\
        Ghost.reveal result.completed_drive_read_start == received /\
        received == B.append before.cs_wire_log.raw_received pending)
      (ensures BN.completed_drive_input pending result)
  =
  let saved = ID.indefinite_description_ghost B.bytes (fun suffix ->
    Seq.equal (Ghost.reveal result.completed_drive_read_start)
      (B.append before.cs_wire_log.raw_received suffix) /\
    BN.completed_drive_input suffix result) in
  Seq.lemma_eq_elim received (B.append before.cs_wire_log.raw_received saved);
  SP.lemma_append_inj before.cs_wire_log.raw_received pending before.cs_wire_log.raw_received saved

let rec received_append (prefix pending:B.bytes) (chunks:list B.bytes)
  : Lemma (BS.received_after (B.append prefix pending) chunks ==
      B.append prefix (BS.received_after pending chunks))
      (decreases chunks)
  =
  match chunks with
  | [] -> ()
  | chunk::rest ->
    Seq.append_assoc prefix pending chunk;
    received_append prefix (B.append pending chunk) rest

let advance (committed pending received:B.bytes) (chunks:list B.bytes)
  (consumed:nat{consumed <= B.length (BS.received_after pending chunks)})
  : Lemma
      (requires received == B.append committed pending)
      (ensures
        BS.received_after received chunks ==
          B.append
            (B.append committed (Seq.slice (BS.received_after pending chunks) 0 consumed))
            (E.to_bytes (tail (E.from_bytes (BS.received_after pending chunks)) consumed)))
  =
  let accumulated = BS.received_after pending chunks in
  received_append committed pending chunks;
  E.bytes_inverse accumulated;
  E.bytes_inverse (Seq.slice accumulated consumed (B.length accumulated));
  SP.lemma_split accumulated consumed;
  Seq.lemma_eq_elim accumulated
    (B.append (Seq.slice accumulated 0 consumed) (Seq.slice accumulated consumed (B.length accumulated)));
  Seq.append_assoc committed (Seq.slice accumulated 0 consumed)
    (Seq.slice accumulated consumed (B.length accumulated))

let accepted (limit:nat) (alg:C.aead_alg) (sequence:nat)
  (decode:Decode.message_decoder{Decode.message_realizes limit alg sequence decode})
  (traffic:C.secret) (before after:CS.connection_state) (response:ST.server_buffer_response)
  (input:B.bytes{B.length input <= limit})
  : Lemma
      (requires Input.reading before alg sequence traffic /\
        SN.decoded_input_result before after response input /\ response.response.status == ST.StepOk)
      (ensures
        (match decode (E.from_bytes input) (E.encode traffic) with
         | Some (consumed, message) ->
           consumed <= B.length input /\ SZ.v response.consumed_len == consumed /\
           (if consumed <= B.length input then
              after.cs_wire_log.raw_received ==
                B.append before.cs_wire_log.raw_received (Seq.slice input 0 consumed)
            else False) /\
           (match message with
            | M.TlsChangeCipherSpec -> after.cs_model == before.cs_model
            | M.TlsHandshake (M.Finished _) -> after.cs_model.model_control == CS.ControlApplicationData
            | _ -> False)
         | _ -> False))
  =
  reveal_opaque (`%SN.decoded_input_result) SN.decoded_input_result;
  E.bytes_inverse input;
  Decode.message_correspondence limit alg sequence decode input traffic;
  match DW.buffered_message before.cs_model.model_record.record_read input with
  | None -> false_elim ()
  | Some (consumed, message) ->
    match message with
    | M.TlsChangeCipherSpec ->
      assert (CS.step_tls_message before.cs_model CL.Received message == Some after.cs_model)
    | M.TlsHandshake (M.Finished fin) ->
      Fin.received_client before after
        (ST.received_message_delta message (Seq.slice input 0 consumed)) fin
    | _ -> false_elim ()

let read_count_step (steps outer inner:nat)
  : Lemma
      (requires steps == 2 * inner /\ outer == 1 + inner)
      (ensures 2 * outer == 2 + steps)
  = ()

let receive_sent (before:CS.connection_state) (network:HT.step) (rest:list HT.step)
  : Lemma
      (requires HT.Network? network.action)
      (ensures forall sent. HT.sent sent (Await.probe before :: network :: rest) == HT.sent sent rest)
  =
  let law (sent:B.bytes)
    : Lemma (HT.sent sent (Await.probe before :: network :: rest) == HT.sent sent rest) =
    assert (HT.step_sent sent (Await.probe before).action == sent);
    assert (HT.sent sent (Await.probe before :: network :: rest) == HT.sent sent (network :: rest)) in
  FStar.Classical.forall_intro law

let rec actual input_limit transcript_limit alg sequence more read index decode finished traffic
  identity secret fuel read_fuel last before after steps received pending =
  E.bytes_roundtrip received;
  E.bytes_roundtrip pending;
  let part = Await.extract identity secret fuel last before after steps (E.to_bytes received) in
  match part with
  | None -> ()
  | Some part ->
    match part.network.action with
    | HT.Network old_network network old_app app execution ->
      receive_sent before part.network part.remaining;
      let chunks = Ghost.reveal execution.BN.completed_drive_read_chunks in
      let incoming = BS.received_after (E.to_bytes pending) chunks in
      let physical = BS.received_after (E.to_bytes received) chunks in
      pending_input before part.network.after (E.to_bytes received) (E.to_bytes pending)
        old_network network old_app app execution;
      SP.append_slices before.cs_wire_log.raw_received (E.to_bytes pending);
      Seq.lemma_eq_elim (E.to_bytes pending)
        (Seq.slice (E.to_bytes received) (B.length before.cs_wire_log.raw_received) (L.length received));
      E.bytes_inverse physical;
      let first = Input.run read_fuel more read index decode finished (Input.structural before)
        sequence (E.from_bytes before.cs_model.model_handshake.hs_transcript) (E.encode traffic) received pending in
      let output = run fuel read_fuel more read index decode finished (Input.structural before)
        sequence (E.from_bytes before.cs_model.model_handshake.hs_transcript) (E.encode traffic) received pending in
      Input.actual input_limit transcript_limit alg sequence more read index decode finished traffic
        before part.network.after received pending old_network network old_app app execution;
      assert (observations steps == observe first :: observations part.remaining);
      assert (HT.received (E.to_bytes received) steps == HT.received physical part.remaining);
      assert (L.length steps == 2 + L.length part.remaining);
      assert (HT.draws steps == HT.draws part.remaining);
      (match execution.completed_drive_outcome with
       | BS.DriveExhausted ->
         assert (output == {status=Workflow.HandshakeExhausted;
           received=E.from_bytes physical; pending=E.from_bytes incoming; reads=[observe first]});
         assert (L.length output.reads == 1)
       | BS.DriveReject input _ _ ->
         Seq.lemma_eq_elim (BN.result_input input) incoming;
         let consumed = SZ.v input.BN.buffered_network_read.BN.network_read_buffer_resp.ST.consumed_len in
         assert (output == {status=Workflow.HandshakeStepFailed;
           received=E.from_bytes physical; pending=tail (E.from_bytes incoming) consumed; reads=[observe first]});
         assert (L.length output.reads == 1)
       | BS.DriveYield input _ _ _ ->
         Await.conclusive before part.network.after (E.to_bytes pending)
           old_network network old_app app execution;
         Seq.lemma_eq_elim (BN.result_input input) incoming;
         accepted input_limit alg sequence decode traffic before part.network.after
           input.BN.buffered_network_read.BN.network_read_buffer_resp incoming;
         match decode (E.from_bytes incoming) (E.encode traffic) with
         | Some (consumed, M.TlsChangeCipherSpec) ->
           advance before.cs_wire_log.raw_received (E.to_bytes pending) (E.to_bytes received) chunks consumed;
           actual input_limit transcript_limit alg sequence more read (index + L.length chunks) decode finished traffic
             identity secret (fuel-1) read_fuel last part.network.after after part.remaining
             (E.from_bytes physical) (tail (E.from_bytes incoming) consumed);
           let rest = run (fuel-1) read_fuel more read (index + L.length chunks) decode finished (Input.structural before)
             sequence (E.from_bytes before.cs_model.model_handshake.hs_transcript) (E.encode traffic)
             (E.from_bytes physical) (tail (E.from_bytes incoming) consumed) in
           assert (output == {rest with reads=observe first::rest.reads});
           assert (L.length output.reads == 1 + L.length rest.reads);
           read_count_step (L.length part.remaining) (L.length output.reads) (L.length rest.reads)
         | Some (consumed, M.TlsHandshake (M.Finished _)) ->
           Await.terminal identity secret (fuel-1) last part.network.after after part.remaining;
           assert (output == {status=(if fuel = 1 then Workflow.HandshakeExhausted else Workflow.HandshakeOk);
             received=E.from_bytes physical; pending=tail (E.from_bytes incoming) consumed; reads=[observe first]});
           assert (L.length output.reads == 1)
         | _ -> false_elim ()
       | _ -> false_elim ())
    | _ -> false_elim ()
