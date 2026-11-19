module Atlas.KeySchedule.ClientReceiveCompletion

module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Client.HandshakeTrace
module E = Atlas.KeySchedule.Encoding
module Run = Atlas.KeySchedule.ClientReceiveController
module Frame = Atlas.KeySchedule.ClientReceiveFrame
module Journal = Atlas.KeySchedule.ClientReceiveJournal
module Flight = Atlas.KeySchedule.ClientFinished
module Output = Atlas.KeySchedule.ClientFinishedOutput
module Head = Atlas.KeySchedule.ClientReceiveWorkflow
module DS = TLS13.Impl.Client.Driver.State
module B = TLS13.Bytes

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let actual limit alg sequence build client_traffic server_traffic write index fuel
  receiving before after middle history final_history steps last =
  let front, remaining = Flight.receiving_split steps in
  Frame.prefix alg server_traffic before after middle history final_history steps;
  HT.sent_append before.CS.cs_wire_log.raw_sent front remaining;
  E.bytes_inverse before.cs_wire_log.raw_sent;
  Head.status fuel after steps last;
  (if receiving.Run.stopped = Run.FlightReceived then (
    Flight.prefix_completion_entry before after middle history final_history steps;
    Journal.finished_tail fuel alg server_traffic before after middle history final_history steps last;
    Flight.receiving_split_room steps;
    Output.completed limit alg sequence build client_traffic write index receiving.remaining
      middle after history final_history remaining last
  ) else (
    assert (remaining == []);
    match last with
    | DS.DriverWorkflowExhausted | DS.DriverWorkflowStepFailed -> ()
    | _ -> false_elim ()
  ));
  let no_more_reads (initial:B.bytes)
    : Lemma (HT.received initial steps == HT.received initial front) =
    Output.read_free_history (HT.received initial front) remaining;
    HT.reads_append initial front remaining in
  FStar.Classical.forall_intro no_more_reads
