module Atlas.KeySchedule.ClientHelloSendReplay

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module HT = TLS13.Impl.Client.HandshakeTrace
module DS = TLS13.Impl.Client.Driver.State
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module RT = TLS13.Crypto.RandomTrace
module Startup = Atlas.KeySchedule.ClientStartup
module Sampling = Atlas.KeySchedule.ClientStartupSampling
module Metadata = Atlas.KeySchedule.ClientHelloSampling
module Production = Atlas.KeySchedule.ClientHelloProduction
module Replay = Atlas.KeySchedule.ClientHandshakeReplay
module Transcript = Atlas.KeySchedule.ClientHelloTranscript
module Round = Atlas.KeySchedule.ClientReceiveRound
module Write = Atlas.KeySchedule.WriteReplay
module Records = Atlas.KeySchedule.Records
module E = Atlas.KeySchedule.Encoding
module L = FStar.List.Tot

type result =
  | Stopped: sent:TLS.Types.bytes -> status:DS.driver_workflow_status -> result
  | Sent: sent:TLS.Types.bytes -> remaining:nat -> result

let run (fuel:nat) (ready:bool) (wire:TLS.Types.bytes) (write:Write.writer) (index:nat) : result =
  if fuel = 0 then Stopped [] DS.DriverWorkflowExhausted
  else if not ready then Stopped [] DS.DriverWorkflowStepFailed
  else
    let output = Records.observe_write wire (write index [] wire) in
    if output.complete then Sent output.sent (fuel-1)
    else Stopped output.sent DS.DriverWorkflowStepFailed

let policy (write:Write.writer) (index:nat) (steps:list HT.step) : prop =
  match steps with
  | first::_ ->
    (match first.action with
     | HT.Local action network _ ->
       write index [] (E.from_bytes (TLS13.Impl.Client.Types.response_network_out action.ready_local_resp network)) ==
         FStar.SizeT.v action.ready_local_written
     | _ -> False)
  | [] -> True

let packet_matches (wire:TLS.Types.bytes) (before:CS.connection_state) : GTot prop =
  match before.cs_model.model_handshake.hs_start with
  | None -> False
  | Some start -> CM.valid_start start ==> wire == E.from_bytes (Production.packet start)

let receipt (outcome:result) (after:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (last:DS.driver_workflow_status) : GTot prop =
  match outcome with
  | Stopped sent status ->
    status == last /\ E.to_bytes sent == HT.sent B.empty steps /\
    HT.received B.empty steps == B.empty /\ final_history == history
  | Sent sent remaining ->
    (match steps with
     | send::drained::tail ->
       HT.valid send /\ HT.Local? send.action /\ HT.write_complete send.action /\ HT.Drained? drained.action /\
       send.final_history == history /\ drained.final_history == history /\
       E.to_bytes sent == send.after.cs_wire_log.raw_sent /\
       Transcript.payload sent == E.from_bytes send.after.cs_model.model_handshake.hs_transcript /\
       Round.matches (Replay.initial (Transcript.payload sent)) send.after /\
       Atlas.KeySchedule.ClientServerHelloPrefix.pending send.after /\
       HT.follows send.after after history final_history tail /\
       Workflow.replay_status remaining after tail == Some last /\
       HT.sent B.empty steps == HT.sent (E.to_bytes sent) tail /\
       HT.received B.empty steps == HT.received B.empty tail
     | _ -> False)

let configuration (config:CS.connection_config) (outcome:result) (steps:list HT.step) : prop =
  match outcome with
  | Stopped _ _ -> True
  | Sent _ _ ->
    (match steps with
     | send::_ ->
       send.after.cs_model.model_config == config /\
       send.after.cs_model.model_handshake.hs_server_hello == None /\
       send.after.cs_model.model_handshake.hs_client_finished == None /\
       send.after.cs_model.model_handshake.hs_keys.ks_shared_secret == None /\
       send.after.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
       (match send.after.cs_model.model_handshake.hs_start with
        | Some start -> start.start_cipher_suites == config.config_cipher_suites
        | None -> False)
     | _ -> False)

let source (config:CS.connection_config) (draws:RT.trace) (outcome:result) (steps:list HT.step) : prop =
  match outcome with
  | Stopped _ _ -> True
  | Sent _ _ ->
    (match steps with
     | send::_ ->
       Startup.selected (CS.initial config) send.before draws /\
       send.after.cs_model.model_handshake.hs_start == send.before.cs_model.model_handshake.hs_start
     | _ -> False)

val ready (config:CS.connection_config{config.config_role == CS.ClientEndpoint})
  (before:CS.connection_state) (draws:RT.trace) (capacity:nat{1766 <= capacity})
  : Lemma
      (requires Startup.selected (CS.initial config) before draws)
      (ensures TLS13.Impl.ConnectionState.LocalHandshake.client_hello_ready before capacity <==>
        Metadata.metadata_ready config)

val actual (config:CS.connection_config{config.config_role == CS.ClientEndpoint})
  (before after:CS.connection_state) (draws history final_history:RT.trace)
  (capacity:nat{1766 <= capacity}) (fuel:nat) (steps:list HT.step) (last:DS.driver_workflow_status)
  (wire:TLS.Types.bytes) (write:Write.writer) (index:nat)
  : Lemma
      (requires Startup.selected (CS.initial config) before draws /\ packet_matches wire before /\
        HT.follows before after history final_history steps /\ HT.output_capacity capacity steps /\
        Workflow.replay_status fuel after steps == Some last /\ policy write index steps)
      (ensures receipt (run fuel (Metadata.metadata_ready config) wire write index)
        after history final_history steps last /\
        configuration config (run fuel (Metadata.metadata_ready config) wire write index) steps /\
        source config draws (run fuel (Metadata.metadata_ready config) wire write index) steps)

let from_initial (fuel:nat) (sample:option Sampling.outcome) (ready:bool)
  (wire:TLS.Types.bytes) (write:Write.writer) (index:nat) : result =
  if fuel = 0 then Stopped [] DS.DriverWorkflowExhausted
  else match sample with
  | Some startup ->
    if startup.successful then run (fuel-1) ready wire write index
    else Stopped [] DS.DriverWorkflowStepFailed
  | None -> Stopped [] DS.DriverWorkflowStepFailed

let startup_packet_matches (wire:TLS.Types.bytes) (steps:list HT.step) : GTot prop =
  match steps with
  | first::_ ->
    (match first.action with
     | HT.Local action _ _ ->
       action.ready_local_resp.status == TLS13.Impl.Client.Types.StepOk ==> packet_matches wire first.after
     | _ -> False)
  | [] -> True

let startup_tail (sample:option Sampling.outcome) (steps:list HT.step) : list HT.step =
  match sample with
  | Some startup -> if startup.successful then snd (L.splitAt 2 steps) else steps
  | None -> steps

let startup_history (history:RT.trace) (sample:option Sampling.outcome) : RT.trace =
  match sample with
  | Some startup -> L.append history startup.draws
  | None -> history

val initial_actual (config:CS.connection_config{config.config_role == CS.ClientEndpoint})
  (after:CS.connection_state) (history final_history:RT.trace)
  (capacity:nat{1766 <= capacity}) (fuel:nat) (steps:list HT.step) (last:DS.driver_workflow_status)
  (wire:TLS.Types.bytes) (write:Write.writer) (index:nat)
  : Ghost (option Sampling.outcome)
      (requires HT.follows (CS.initial config) after history final_history steps /\
        HT.output_capacity capacity steps /\ Workflow.replay_status fuel after steps == Some last /\
        startup_packet_matches wire steps /\ policy write index (snd (L.splitAt 2 steps)))
      (ensures (fun sample ->
        (None? sample <==> fuel == 0) /\
        receipt (from_initial fuel sample (Metadata.metadata_ready config) wire write index)
          after (startup_history history sample) final_history (startup_tail sample steps) last /\
        configuration config (from_initial fuel sample (Metadata.metadata_ready config) wire write index)
          (startup_tail sample steps) /\
        source config (match sample with | None -> [] | Some startup -> startup.draws)
          (from_initial fuel sample (Metadata.metadata_ready config) wire write index) (startup_tail sample steps) /\
        (HT.reads_from B.empty steps ==> HT.reads_from B.empty (startup_tail sample steps)) /\
        HT.sent B.empty steps == HT.sent B.empty (startup_tail sample steps) /\
        HT.received B.empty steps == HT.received B.empty (startup_tail sample steps) /\
        (match sample, steps with
         | Some startup, first::_ -> first.HT.final_history == startup_history history sample
         | None, [] -> True
         | _ -> False)))
