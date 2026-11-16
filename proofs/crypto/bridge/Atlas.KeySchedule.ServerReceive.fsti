module Atlas.KeySchedule.ServerReceive

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module ST = TLS13.Impl.Server.Types
module HT = TLS13.Impl.Server.HandshakeTrace
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module DS = TLS13.Impl.Server.Driver.State
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module BS = Common.BufferedStream
module M = TLS13.Messages
module Input = Atlas.KeySchedule.ServerInput
module Await = Atlas.KeySchedule.ServerAwaitFinished
module Read = Atlas.KeySchedule.ReadReplay
module Decode = Atlas.KeySchedule.RecordRead
module Finished = Atlas.KeySchedule.Finished
module E = Atlas.KeySchedule.Encoding
module L = FStar.List.Tot
module Seq = FStar.Seq
module SZ = FStar.SizeT

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type observation = {
  chunks: list TLS.Types.bytes;
  response: option (ST.server_status & nat);
  fuel_left: nat
}

let observe (input:Input.result) : observation =
  {chunks=input.input.chunks; response=input.response; fuel_left=input.input.fuel_left}

type result = {
  status: Workflow.handshake_status;
  received: TLS.Types.bytes;
  pending: TLS.Types.bytes;
  reads: list observation
}

let tail (input:TLS.Types.bytes) (consumed:nat{consumed <= L.length input}) : TLS.Types.bytes =
  E.from_bytes (Seq.slice (E.to_bytes input) consumed (L.length input))

let rec run (fuel read_fuel:nat) (more:Read.classifier) (read:Read.reader) (index:nat)
  (decode:Decode.message_decoder) (finished:Finished.builder)
  (state:Input.metadata) (sequence:nat) (transcript:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
  (received pending:TLS.Types.bytes) : Tot result (decreases fuel) =
  if fuel = 0 then {status=Workflow.HandshakeExhausted; received; pending; reads=[]}
  else
    let input = Input.run read_fuel more read index decode finished state sequence transcript traffic received pending in
    let stop status pending =
      {status; received=input.input.received; pending; reads=[observe input]} in
    match input.response with
    | None -> stop Workflow.HandshakeExhausted input.input.pending
    | Some (status, consumed) ->
      if consumed > L.length input.input.pending then stop Workflow.HandshakeStepFailed input.input.pending
      else
        let pending = tail input.input.pending consumed in
        if status <> ST.StepOk then stop Workflow.HandshakeStepFailed pending
        else
          match decode input.input.pending traffic with
          | Some (_, M.TlsChangeCipherSpec) ->
            let rest = run (fuel-1) read_fuel more read (index + L.length input.input.chunks)
              decode finished state sequence transcript traffic input.input.received pending in
            {rest with reads=observe input::rest.reads}
          | Some (_, M.TlsHandshake (M.Finished _)) ->
            stop (if fuel = 1 then Workflow.HandshakeExhausted else Workflow.HandshakeOk) pending
          | _ -> stop Workflow.HandshakeStepFailed pending

let rec observations (steps:list HT.step) : GTot (list observation) (decreases steps) =
  match steps with
  | [] -> []
  | step::rest ->
    match step.action with
    | HT.Network _ _ _ _ result ->
      {chunks=L.map E.from_bytes (Ghost.reveal result.BN.completed_drive_read_chunks);
       response=(match result.completed_drive_outcome with
         | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
           let response = input.BN.buffered_network_read.BN.network_read_buffer_resp in
           Some (response.response.status, SZ.v response.consumed_len)
         | _ -> None);
       fuel_left=SZ.v (BS.drive_fuel_left result.completed_drive_outcome)} :: observations rest
    | _ -> observations rest

let rec policy (read:Read.reader) (index:nat) (steps:list HT.step) : GTot prop (decreases steps) =
  match steps with
  | [] -> True
  | step::rest ->
    match step.action with
    | HT.Network _ _ _ _ result ->
      let received = Ghost.reveal result.BN.completed_drive_read_start in
      let committed = B.length step.before.cs_wire_log.raw_received in
      let chunks = Ghost.reveal result.completed_drive_read_chunks in
      (if committed <= B.length received then
         Read.policy read index (E.from_bytes received)
           (E.from_bytes (Seq.slice received committed (B.length received))) chunks
       else False) /\
      policy read (index + L.length chunks) rest
    | _ -> policy read index rest

val actual (input_limit transcript_limit:nat) (alg:C.aead_alg) (sequence:nat)
  (more:Read.classifier{Read.realizes more}) (read:Read.reader) (index:nat)
  (decode:Decode.message_decoder{Decode.message_realizes input_limit alg sequence decode})
  (finished:Finished.builder{Finished.realizes transcript_limit finished})
  (traffic:C.secret) (identity secret:B.bytes) (fuel read_fuel:nat) (last:Workflow.handshake_status)
  (before after:CS.connection_state) (steps:list HT.step) (received pending:TLS.Types.bytes)
  : Lemma
      (requires Await.waiting before /\ Input.reading before alg sequence traffic /\
        SZ.v DS.driver_rx_capacity <= input_limit /\
        B.length before.cs_model.model_handshake.hs_transcript <= transcript_limit /\
        HT.follows identity secret before after steps /\ HT.ordered steps /\
        HT.reads_from (E.to_bytes received) steps /\
        Workflow.replay_status fuel after steps == Some last /\ Workflow.read_budget read_fuel steps /\
        policy read index steps /\
        E.to_bytes received == B.append before.cs_wire_log.raw_received (E.to_bytes pending))
      (ensures
        (let result = run fuel read_fuel more read index decode finished (Input.structural before)
           sequence (E.from_bytes before.cs_model.model_handshake.hs_transcript) (E.encode traffic) received pending in
         result.status == last /\
         E.to_bytes result.received == HT.received (E.to_bytes received) steps /\
         result.reads == observations steps /\
         2 * L.length result.reads == L.length steps /\
         HT.draws steps == [] /\
         (forall sent. HT.sent sent steps == sent)))
      (decreases fuel)
