module Atlas.KeySchedule.ClientFinishedOutput

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module K = TLS13.Keys
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module R = TLS13.Record.Spec
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Client.HandshakeTrace
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module AT = TLS13.Impl.Client.ActionTrace
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module RT = TLS13.Crypto.RandomTrace
module Finished = Atlas.KeySchedule.ClientFinished
module Records = Atlas.KeySchedule.Records
module Write = Atlas.KeySchedule.WriteReplay
module E = Atlas.KeySchedule.Encoding
module Prefix = Atlas.KeySchedule.ClientInstallationPrefix
module L = FStar.List.Tot

type builder = TLS.Types.bytes -> TLS.Secrets.secret -> Tot TLS.Types.bytes

let packet (alg:C.aead_alg) (sequence:nat) (before:B.bytes) (traffic:C.secret) : GTot B.bytes =
  Records.packet alg sequence traffic
    (W.serialize_handshake (M.Finished (K.finished_verify_data traffic (C.sha256 before))))

let realizes (limit:nat) (alg:C.aead_alg) (sequence:nat) (build:builder) : prop =
  forall (before:TLS.Types.bytes) (traffic:SSProve.Word.word 256).
    L.length before <= limit ==>
      build before traffic == E.from_bytes (packet alg sequence (E.to_bytes before) (E.decode traffic))

val concrete (limit:nat) (alg:C.aead_alg) (sequence:nat)
  : GTot (build:builder{realizes limit alg sequence build})

let writing (before:CS.connection_state) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) : prop =
  before.cs_model.model_record.record_write == Records.traffic_state R.Handshake alg sequence traffic /\
  (match before.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic with
   | None -> False
   | Some material -> material.traffic_secret == traffic)

val correspondence (limit:nat) (alg:C.aead_alg) (sequence:nat)
  (build:builder{realizes limit alg sequence build}) (traffic:C.secret)
  (step:HT.step)
  : Lemma
      (requires HT.valid step /\ Finished.selected step /\ writing step.before alg sequence traffic /\
        B.length step.before.cs_model.model_handshake.hs_transcript <= limit)
      (ensures
        (match step.action with
         | HT.Local result network _ ->
           CT.response_network_out result.ready_local_resp network ==
             E.to_bytes (build (E.from_bytes step.before.cs_model.model_handshake.hs_transcript) (E.encode traffic)) /\
           L.length (build (E.from_bytes step.before.cs_model.model_handshake.hs_transcript) (E.encode traffic)) == 58
         | _ -> False))

type result = {
  sent: TLS.Types.bytes;
  attempted: nat;
  status: DS.driver_workflow_status
}

let run (fuel:nat) (build:builder) (write:Write.writer) (index:nat)
  (initial transcript:TLS.Types.bytes) (traffic:TLS.Secrets.secret) : result =
  if fuel = 0 then {sent=initial; attempted=0; status=DS.DriverWorkflowExhausted}
  else
    let wire = build transcript traffic in
    let observed = Records.observe_write wire (write index initial wire) in
    {sent=Write.extend initial observed.Records.sent; attempted=1;
     status=(if not observed.Records.complete then DS.DriverWorkflowStepFailed
       else if fuel = 1 then DS.DriverWorkflowExhausted else DS.DriverWorkflowOk)}

let policy (write:Write.writer) (index:nat) (step:HT.step) : prop =
  match step.action with
  | HT.Local result network _ ->
    write index (E.from_bytes step.before.cs_wire_log.raw_sent)
      (E.from_bytes (CT.response_network_out result.ready_local_resp network)) ==
        FStar.SizeT.v result.ready_local_written
  | _ -> False

let rec read_free (steps:list HT.step) : prop =
  match steps with
  | [] -> True
  | first::rest -> not (HT.Network? first.action) /\ read_free rest

val read_free_history (initial:B.bytes) (steps:list HT.step)
  : Lemma
      (requires read_free steps)
      (ensures HT.received initial steps == initial /\ HT.reads_from initial steps)
      (decreases steps)

val actual (limit:nat) (alg:C.aead_alg) (sequence:nat)
  (build:builder{realizes limit alg sequence build}) (traffic:C.secret)
  (write:Write.writer) (index:nat) (fuel:pos)
  (first:HT.step) (after:CS.connection_state) (final_history:RT.trace)
  (tail:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires Finished.selected first /\ writing first.before alg sequence traffic /\
        B.length first.before.cs_model.model_handshake.hs_transcript <= limit /\
        policy write index first /\
        HT.follows first.before after first.history final_history (first::tail) /\
        Workflow.replay_status fuel after (first::tail) == Some last)
      (ensures
        (let result = run fuel build write index (E.from_bytes first.before.cs_wire_log.raw_sent)
          (E.from_bytes first.before.cs_model.model_handshake.hs_transcript) (E.encode traffic) in
         result.status == last /\ result.attempted == 1 /\
         final_history == first.history /\
         E.to_bytes result.sent == HT.sent first.before.cs_wire_log.raw_sent (first::tail) /\
         read_free (first::tail)))

let completion (fuel:nat) (build:builder) (write:Write.writer) (index:nat)
  (initial transcript:TLS.Types.bytes) (traffic:TLS.Secrets.secret) : result =
  run (if fuel = 0 then 0 else fuel-1) build write index initial transcript traffic

let completion_policy (write:Write.writer) (index:nat) (steps:list HT.step) : prop =
  match snd (L.splitAt 2 steps) with
  | [] -> True
  | first::_ -> policy write index first

val completed (limit:nat) (alg:C.aead_alg) (sequence:nat)
  (build:builder{realizes limit alg sequence build}) (traffic:C.secret)
  (write:Write.writer) (index:nat) (fuel:nat)
  (origin:CS.connection_state{Finished.completion_entry origin})
  (after:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires writing origin alg sequence traffic /\
        B.length origin.cs_model.model_handshake.hs_transcript <= limit /\
        Finished.network_room steps /\ completion_policy write index steps /\
        HT.follows origin after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures
        (let result = completion fuel build write index (E.from_bytes origin.cs_wire_log.raw_sent)
          (E.from_bytes origin.cs_model.model_handshake.hs_transcript) (E.encode traffic) in
         result.status == last /\ result.attempted == (if fuel <= 1 then 0 else 1) /\
         final_history == history /\
         E.to_bytes result.sent == HT.sent origin.cs_wire_log.raw_sent steps /\ read_free steps))
