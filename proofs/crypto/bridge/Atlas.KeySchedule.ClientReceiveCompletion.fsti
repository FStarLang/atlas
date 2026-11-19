module Atlas.KeySchedule.ClientReceiveCompletion

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Client.HandshakeTrace
module DS = TLS13.Impl.Client.Driver.State
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module RT = TLS13.Crypto.RandomTrace
module Bounds = TLS13.Impl.ConnectionState.Bounds
module E = Atlas.KeySchedule.Encoding
module Run = Atlas.KeySchedule.ClientReceiveController
module Round = Atlas.KeySchedule.ClientReceiveRound
module Frame = Atlas.KeySchedule.ClientReceiveFrame
module Journal = Atlas.KeySchedule.ClientReceiveJournal
module Flight = Atlas.KeySchedule.ClientFinished
module BufferedFlight = Atlas.KeySchedule.ClientFlight
module Output = Atlas.KeySchedule.ClientFinishedOutput
module Write = Atlas.KeySchedule.WriteReplay

let run (receiving:Run.result) (build:Output.builder) (write:Write.writer) (index:nat)
  (initial:TLS.Types.bytes) (traffic:TLS.Secrets.secret) : Output.result =
  match receiving.stopped with
  | Run.FlightReceived ->
    Output.completion receiving.remaining build write index initial
      receiving.final_state.public.transcript traffic
  | Run.Exhausted -> {Output.sent=initial; Output.attempted=0; Output.status=DS.DriverWorkflowExhausted}
  | Run.AuthenticationOrInputRejected | Run.UnsupportedControl ->
    {Output.sent=initial; Output.attempted=0; Output.status=DS.DriverWorkflowStepFailed}

val actual (limit:nat) (alg:C.aead_alg) (sequence:nat)
  (build:Output.builder{Output.realizes limit alg sequence build})
  (client_traffic server_traffic:C.secret) (write:Write.writer) (index fuel:nat)
  (receiving:Run.result) (before after middle:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (last:DS.driver_workflow_status)
  : Lemma
      (requires Frame.frame alg server_traffic before /\ Flight.receiving_control before /\
        before.cs_model.model_config.config_role == CS.ClientEndpoint /\
        before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        Output.writing before alg sequence client_traffic /\
        BufferedFlight.whole_networks (fst (Flight.receiving_split steps)) /\ Flight.network_room steps /\
        HT.follows before after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last /\
        Flight.receiving_prefix_receipt before after history final_history steps middle /\
        Round.matches receiving.final_state middle /\
        receiving.stopped == Journal.stopped middle last /\
        receiving.remaining == fuel - Journal.rounds (fst (Flight.receiving_split steps)) /\
        (receiving.stopped <> Run.FlightReceived ==>
          snd (Flight.receiving_split steps) == [] /\ last <> DS.DriverWorkflowOk) /\
        (receiving.stopped == Run.FlightReceived ==>
          B.length middle.cs_model.model_handshake.hs_transcript <= limit /\
          B.length middle.cs_model.model_handshake.hs_transcript + 36 <= Bounds.max_transcript_len) /\
        Output.completion_policy write index (snd (Flight.receiving_split steps)))
      (ensures (
        let result = run receiving build write index (E.from_bytes before.cs_wire_log.raw_sent) (E.encode client_traffic) in
        result.status == last /\
        result.attempted == (if receiving.stopped = Run.FlightReceived && receiving.remaining > 1 then 1 else 0) /\
        E.to_bytes result.sent == HT.sent before.cs_wire_log.raw_sent steps /\
        final_history == history /\
        (forall (initial:B.bytes). HT.received initial steps ==
          HT.received initial (fst (Flight.receiving_split steps)))))
