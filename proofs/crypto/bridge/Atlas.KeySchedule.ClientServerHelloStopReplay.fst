module Atlas.KeySchedule.ClientServerHelloStopReplay

open FStar.Real

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Client.HandshakeTrace
module DS = TLS13.Impl.Client.Driver.State
module RT = TLS13.Crypto.RandomTrace
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module Hello = Atlas.KeySchedule.ClientServerHelloReplay
module Wire = Atlas.KeySchedule.ClientServerHelloWire
module Prefix = Atlas.KeySchedule.ClientServerHelloPrefix
module Round = Atlas.KeySchedule.ClientReceiveRound
module Run = Atlas.KeySchedule.ClientReceiveController
module Pair = Atlas.KeySchedule.PairedHandshakeFrontend
module Read = Atlas.KeySchedule.ReadReplay
module E = Atlas.KeySchedule.Encoding
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module History = Common.TCP.History
module Transport = Atlas.KeySchedule.ClientFlightTransport
module Write = Atlas.KeySchedule.WriteReplay
module Seq = FStar.Seq
module R = TLS13.Record.Spec
module Connect = TLS13.Impl.Client.Driver.Connect
module Entry = Atlas.KeySchedule.ClientConnectReplay
module Initial = Atlas.KeySchedule.ClientInitialReplay
module Sampling = Atlas.KeySchedule.ClientStartupSampling
module Metadata = Atlas.KeySchedule.ClientHelloSampling
module Serialize = Atlas.KeySchedule.HelloSerializer
module X = Atlas.KeySchedule.X25519
module Send = Atlas.KeySchedule.ClientHelloSendReplay
module Transcript = Atlas.KeySchedule.ClientHelloTranscript
module Client = Atlas.KeySchedule.ClientHandshakeReplay
module Output = Atlas.KeySchedule.ClientFinishedOutput
module Split = Atlas.KeySchedule.ClientInstallationPrefix
module L = FStar.List.Tot
module Program = Atlas.KeySchedule.EntropyProgram
module Random = Atlas.KeySchedule.RandomTrace
module D = SSProve.Distribution
module O = SSProve.Oracle

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let reception (plan:Pair.client_plan) (sent:TLS.Types.bytes) : Run.round_result =
  Hello.run plan.fuel plan.more (plan.reader sent) plan.packet plan.fragment plan.seen plan.suites plan.before

let stopped (plan:Pair.client_plan) (sent:TLS.Types.bytes) : bool =
  plan.fuel = 0 || (reception plan sent).outcome <> Run.Proceed

let policy (plan:Pair.client_plan) (sent:TLS.Types.bytes) (steps:list HT.step) : prop =
  match steps with
  | _::network::_ ->
    (match network.action with
     | HT.Network _ _ _ _ execution ->
       Read.policy (plan.reader sent) plan.before.read_index plan.before.received plan.before.pending
         (FStar.Ghost.reveal execution.completed_drive_read_chunks)
     | _ -> True)
  | _ -> True

let key_independent (plan:Pair.client_plan) (sent:TLS.Types.bytes)
  (client server other_client other_server:TLS.Secrets.secret)
  : Lemma
      (requires stopped plan sent)
      (ensures Pair.observe plan sent client server == Pair.observe plan sent other_client other_server)
  = ()

let causal (sent:TLS.Types.bytes) (read:Read.reader) : prop =
  forall index received pending.
    History.bytes_exact_prefix (E.to_bytes received) (E.to_bytes sent) ==>
    History.bytes_exact_prefix (E.to_bytes (Write.extend received (read index received pending))) (E.to_bytes sent)

let rec input_prefix (fuel:nat) (more:Read.classifier) (read:Read.reader) (index:nat)
  (sent received pending:TLS.Types.bytes)
  : Lemma
      (requires causal sent read /\ received == pending /\
        History.bytes_exact_prefix (E.to_bytes received) (E.to_bytes sent))
      (ensures (
        let result = Read.run fuel more read index received pending in
        result.received == result.pending /\
        History.bytes_exact_prefix (E.to_bytes result.received) (E.to_bytes sent)))
      (decreases fuel)
  =
  if fuel = 0 || not (more pending) then ()
  else (
    let chunk = read index received pending in
    assert (History.bytes_exact_prefix (E.to_bytes (Write.extend received chunk)) (E.to_bytes sent));
    input_prefix (fuel-1) more read (index+1) sent
      (Write.extend received chunk) (Write.extend pending chunk)
  )

let partial (plan:Pair.client_plan) (sent:TLS.Types.bytes)
  (hello:TLS13.Wire.Generated.ServerHello.serverHello{Wire.profile hello}) (state:R.direction_state)
  (client server:TLS.Secrets.secret)
  : Lemma
      (requires Read.realizes plan.more /\ causal sent (plan.reader sent) /\
        plan.before.received == plan.before.pending /\
        History.bytes_exact_prefix (E.to_bytes plan.before.received) (E.to_bytes sent) /\
        History.bytes_exact_prefix (E.to_bytes sent) (Wire.packet hello) /\
        B.length (E.to_bytes sent) < B.length (Wire.packet hello))
      (ensures stopped plan sent /\
        (Pair.observe plan sent client server).client_status == DS.DriverWorkflowExhausted /\
        (Pair.observe plan sent client server).client_sent == plan.initial)
  =
  input_prefix plan.fuel plan.more (plan.reader sent) plan.before.read_index
    sent plan.before.received plan.before.pending;
  let input = Read.run plan.fuel plan.more (plan.reader sent) plan.before.read_index
    plan.before.received plan.before.pending in
  let bytes = E.to_bytes input.pending in
  Transport.prefix_transitive bytes (E.to_bytes sent) (Wire.packet hello);
  Seq.lemma_eq_intro (B.append (Wire.packet hello) B.empty) (Wire.packet hello);
  Seq.lemma_eq_elim (B.append (Wire.packet hello) B.empty) (Wire.packet hello);
  Seq.lemma_eq_elim bytes (Seq.slice (Wire.packet hello) 0 (B.length bytes));
  Wire.decoded_prefix hello state B.empty (B.length bytes);
  assert (plan.more input.pending);
  Read.bounded plan.fuel plan.more (plan.reader sent) plan.before.read_index
    plan.before.received plan.before.pending;
  assert (input.status == Read.ReadExhausted)

let actual (plan:Pair.client_plan) (sent:TLS.Types.bytes)
  (client server:TLS.Secrets.secret)
  (hello:TLS13.Wire.Generated.ServerHello.serverHello{Wire.profile hello})
  (origin:CS.connection_state{Prefix.pending origin}) (after:CS.connection_state)
  (history final_history:RT.trace) (steps:list HT.step) (last:DS.driver_workflow_status)
  (tail:B.bytes)
  : Lemma
      (requires Read.realizes plan.more /\ stopped plan sent /\
        Round.matches plan.before origin /\ plan.initial == E.from_bytes origin.cs_wire_log.raw_sent /\
        plan.packet == E.from_bytes (Wire.packet hello) /\
        plan.fragment == E.from_bytes (W.serialize_handshake (M.ServerHello hello)) /\
        plan.seen == Some? origin.cs_model.model_handshake.hs_server_hello /\
        plan.suites == (match origin.cs_model.model_handshake.hs_start with
          | None -> None | Some start -> Some start.start_cipher_suites) /\
        HT.follows origin after history final_history steps /\
        Workflow.replay_status plan.fuel after steps == Some last /\
        HT.reads_from (E.to_bytes plan.before.received) steps /\
        History.bytes_exact_prefix (HT.received (E.to_bytes plan.before.received) steps)
          (B.append origin.cs_wire_log.raw_received (B.append (Wire.packet hello) tail)) /\
        policy plan sent steps)
      (ensures (
        let result = Pair.observe plan sent client server in
        result.client_status == last /\
        E.to_bytes result.client_sent == HT.sent origin.cs_wire_log.raw_sent steps /\
        E.to_bytes result.client_received == HT.received (E.to_bytes plan.before.received) steps /\
        final_history == history))
  =
  Prefix.extract hello origin after history final_history (E.to_bytes plan.before.received)
    steps plan.fuel last tail;
  E.bytes_inverse origin.cs_wire_log.raw_sent;
  if plan.fuel = 0 then ()
  else match steps with
  | first::network::rest ->
    Hello.head plan.fuel plan.more (plan.reader sent) plan.packet plan.fragment hello
      plan.seen plan.suites plan.before origin after history final_history first network rest last tail;
    assert (rest == []);
    assert (HT.sent origin.cs_wire_log.raw_sent [first;network] == origin.cs_wire_log.raw_sent)
      by (FStar.Tactics.norm [delta_only [`%HT.sent]; iota; zeta]; FStar.Tactics.smt ());
    assert (HT.received (E.to_bytes plan.before.received) [first;network] ==
      Atlas.KeySchedule.ClientFlightTransport.received network)
      by (FStar.Tactics.norm [delta_only [`%HT.received]; iota; zeta]; FStar.Tactics.smt ());
    assert ((Pair.observe plan sent client server).client_received == (reception plan sent).next.received)
  | _ -> false_elim ()

let initial_policy (plan:Pair.client_plan) (sent:TLS.Types.bytes) (steps:list HT.step) : prop =
  policy (Pair.after_client_hello plan [] 0) sent (snd (L.splitAt 4 steps))

let observe (x:X.functions) (p256:Metadata.p256_public_function) (config:Initial.config)
  (serialize:Serialize.client_serializer) (fuel:nat) (connected:bool)
  (plan:Pair.client_plan) (sent:TLS.Types.bytes) (client server:TLS.Secrets.secret)
  (sample:option Sampling.outcome) : Pair.observation =
  Pair.observe_prefix plan sent
    (Entry.observe x p256 config serialize fuel plan.write plan.write_index connected sample) client server

let sampled (x:X.functions) (p256:Metadata.p256_public_function) (config:Initial.config)
  (serialize:Serialize.client_serializer) (fuel:nat) (connected:bool)
  (plan:Pair.client_plan) (sent:TLS.Types.bytes) (client server:TLS.Secrets.secret)
  (startup:Sampling.outcome) : Pair.observation =
  observe x p256 config serialize fuel connected plan sent client server (Some startup)

let program (x:X.functions) (p256:Metadata.p256_public_function) (config:Initial.config)
  (serialize:Serialize.client_serializer) (fuel:nat) (connected:bool)
  (plan:Pair.client_plan) (sent:TLS.Types.bytes) (client server:TLS.Secrets.secret)
  : Program.code Pair.observation =
  if connected && fuel > 0 then
    Sampling.with_samples #Pair.observation (sampled x p256 config serialize fuel connected plan sent client server)
  else O.Ret (observe x p256 config serialize fuel connected plan sent client server None)

let run (x:X.functions) (p256:Metadata.p256_public_function) (config:Initial.config)
  (serialize:Serialize.client_serializer) (fuel:nat) (connected:bool)
  (plan:Pair.client_plan) (sent:TLS.Types.bytes) (client server:TLS.Secrets.secret)
  (rng:Random.source) (history:RT.trace) : D.dist Pair.observation =
  if connected && fuel > 0 then
    D.map #Sampling.outcome #Pair.observation
      (sampled x p256 config serialize fuel connected plan sent client server) (Sampling.run rng history)
  else D.Return (observe x p256 config serialize fuel connected plan sent client server None)

let program_trace (x:X.functions) (p256:Metadata.p256_public_function) (config:Initial.config)
  (serialize:Serialize.client_serializer) (fuel:nat) (connected:bool)
  (plan:Pair.client_plan) (sent:TLS.Types.bytes) (client server:TLS.Secrets.secret)
  (sample:option Sampling.outcome{None? sample <==> not connected \/ fuel == 0})
  : Lemma (Program.executes (program x p256 config serialize fuel connected plan sent client server)
      (Initial.entropy sample) (observe x p256 config serialize fuel connected plan sent client server sample))
  =
  match sample with
  | None -> ()
  | Some startup ->
    Sampling.with_samples_trace (sampled x p256 config serialize fuel connected plan sent client server) startup

private let positive_run (x:X.functions) (p256:Metadata.p256_public_function) (config:Initial.config)
  (serialize:Serialize.client_serializer) (fuel:pos) (connected:bool{connected})
  (plan:Pair.client_plan) (sent:TLS.Types.bytes) (client server:TLS.Secrets.secret)
  (rng:Random.source) (history:RT.trace)
  : Lemma (run x p256 config serialize fuel connected plan sent client server rng history ==
      D.map (sampled x p256 config serialize fuel connected plan sent client server) (Sampling.run rng history))
  =
  assert (run x p256 config serialize fuel connected plan sent client server rng history ==
    (if connected && fuel > 0 then
      D.map (sampled x p256 config serialize fuel connected plan sent client server) (Sampling.run rng history)
     else D.Return (observe x p256 config serialize fuel connected plan sent client server None)))
    by (FStar.Tactics.trefl ())

let distribution (x:X.functions) (p256:Metadata.p256_public_function) (config:Initial.config)
  (serialize:Serialize.client_serializer) (fuel:nat) (connected:bool)
  (plan:Pair.client_plan) (sent:TLS.Types.bytes) (client server:TLS.Secrets.secret)
  (rng:Random.source) (failure:Random.failure_policy) (history:RT.trace)
  : Lemma
      (requires Random.per_call rng failure)
      (ensures (
        let code = program x p256 config serialize fuel connected plan sent client server in
        let result = run x p256 config serialize fuel connected plan sent client server rng history in
        Program.sequential code /\ D.equivalent (Program.run code rng history) result /\
        D.mass result == 1.0R /\
        D.equivalent result
          (run x p256 config serialize fuel connected plan sent client server (Random.ideal_source failure) history)))
  =
  if connected && fuel > 0 then (
    let project = sampled x p256 config serialize fuel connected plan sent client server in
    positive_run x p256 config serialize fuel connected plan sent client server rng history;
    positive_run x p256 config serialize fuel connected plan sent client server (Random.ideal_source failure) history;
    Sampling.with_samples_sequential project;
    Sampling.run_normalized rng failure history;
    Sampling.run_refines rng failure history;
    D.expect_map #Sampling.outcome #Pair.observation (Sampling.run rng history)
      (sampled x p256 config serialize fuel connected plan sent client server) (fun _ -> 1.0R);
    let law (test:Pair.observation -> Tot real)
      : Lemma (
          D.expect (Program.run (program x p256 config serialize fuel connected plan sent client server)
            rng history) test ==
          D.expect (run x p256 config serialize fuel connected plan sent client server rng history) test /\
          D.expect (run x p256 config serialize fuel connected plan sent client server rng history) test ==
          D.expect (run x p256 config serialize fuel connected plan sent client server
            (Random.ideal_source failure) history) test) =
      Sampling.with_samples_expectation #Pair.observation
        (sampled x p256 config serialize fuel connected plan sent client server) rng history test;
      D.expect_map #Sampling.outcome #Pair.observation (Sampling.run rng history)
        (sampled x p256 config serialize fuel connected plan sent client server) test;
      D.expect_map #Sampling.outcome #Pair.observation (Sampling.run (Random.ideal_source failure) history)
        (sampled x p256 config serialize fuel connected plan sent client server) test;
      assert (D.expect (Sampling.run rng history) (fun startup -> test (project startup)) ==
        D.expect (Sampling.run (Random.ideal_source failure) history) (fun startup -> test (project startup))) in
    FStar.Classical.forall_intro law
  )

private let entry_empty (transcript:TLS.Types.bytes) (st:CS.connection_state)
  : Lemma
      (requires Round.matches (Client.initial transcript) st)
      (ensures st.cs_wire_log.raw_received == B.empty)
  =
  Seq.lemma_eq_intro st.cs_wire_log.raw_received B.empty;
  Seq.lemma_eq_elim st.cs_wire_log.raw_received B.empty

private let drop_four (steps:list HT.step)
  : Lemma (snd (L.splitAt 2 (snd (L.splitAt 2 steps))) == snd (L.splitAt 4 steps))
  =
  match steps with
  | first::second::rest ->
    Split.split_pair 0 first second rest;
    assert (L.splitAt 0 rest == ([],rest)) by (FStar.Tactics.trefl ());
    Split.split_pair 1 first second rest
  | [] | [_] -> ()

private let empty_around (bytes:B.bytes)
  : Lemma (B.append B.empty (B.append bytes B.empty) == bytes)
  =
  Seq.lemma_eq_intro (B.append B.empty (B.append bytes B.empty)) bytes;
  Seq.lemma_eq_elim (B.append B.empty (B.append bytes B.empty)) bytes

private let encoded_empty ()
  : Lemma (E.to_bytes [] == B.empty)
  =
  Seq.lemma_eq_intro (E.to_bytes []) B.empty;
  Seq.lemma_eq_elim (E.to_bytes []) B.empty

let initial_actual (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function{Metadata.realizes_p256 p256}) (config:Initial.config)
  (serialize:Serialize.client_serializer{Serialize.client_agrees config serialize})
  (plan:Pair.client_plan) (sent:TLS.Types.bytes)
  (hello:TLS13.Wire.Generated.ServerHello.serverHello{Wire.profile hello})
  (client server:TLS.Secrets.secret)
  (after:CS.connection_state) (history final_history:RT.trace) (fuel:nat)
  (steps:list HT.step) (status:DS.driver_workflow_status) (last:option DS.driver_workflow_status)
  : Ghost (option Sampling.outcome)
      (requires Read.realizes plan.more /\ causal sent (plan.reader sent) /\
        History.bytes_exact_prefix (E.to_bytes sent) (Wire.packet hello) /\
        B.length (E.to_bytes sent) < B.length (Wire.packet hello) /\
        plan.packet == E.from_bytes (Wire.packet hello) /\
        plan.fragment == E.from_bytes (W.serialize_handshake (M.ServerHello hello)) /\
        plan.suites == Some config.config_cipher_suites /\
        HT.follows (CS.initial config) after history final_history steps /\
        Connect.completion (CS.initial config) after history final_history fuel status last steps /\
        Send.policy plan.write plan.write_index (snd (L.splitAt 2 steps)) /\
        initial_policy plan sent steps /\ HT.reads_from B.empty steps /\
        History.bytes_exact_prefix (HT.received B.empty steps) (E.to_bytes sent))
      (ensures (fun sample ->
        let prefix = Entry.observe x p256 config serialize fuel plan.write plan.write_index (Some? last) sample in
        let result = Pair.observe_prefix plan sent prefix client server in
        (None? sample <==> None? last \/ fuel == 0) /\
        (match sample,steps with
         | Some startup,first::_ -> first.HT.final_history == L.append history startup.Sampling.draws
         | None,_ -> True
         | _ -> False) /\
        result.client_status == (match last with | None -> status | Some inner -> inner) /\
        result.client_status == status /\ E.to_bytes result.client_sent == HT.sent B.empty steps /\
        E.to_bytes result.client_received == HT.received B.empty steps /\
        final_history == Send.startup_history history sample /\
        Program.executes (program x p256 config serialize fuel (Some? last) plan sent client server)
          (Initial.entropy sample) result))
  =
  let sample = Entry.actual x p256 config serialize after history final_history fuel steps status last
    plan.write plan.write_index in
  let prefix = Entry.observe x p256 config serialize fuel plan.write plan.write_index (Some? last) sample in
  E.bytes_inverse B.empty;
  encoded_empty ();
  (match prefix with
   | Send.Stopped _ stopped ->
     assert (stopped == status);
     assert (final_history == Send.startup_history history sample)
   | Send.Sent written remaining ->
     assert (Some? last);
     assert (Some? sample /\ (Some?.v sample).successful);
     let inner = Some?.v last in
     let suffix = Send.startup_tail sample steps in
     assert (HT.reads_from B.empty suffix);
     let next = Pair.after_client_hello plan written remaining in
     Pair.prefix_entry plan written remaining after (Send.startup_history history sample) final_history suffix inner;
     (match suffix with
      | send::drained::tail ->
        entry_empty (Transcript.payload written) send.after;
        assert (Output.read_free [send;drained])
          by (FStar.Tactics.norm [delta_only [`%Output.read_free]; iota; zeta]; FStar.Tactics.smt ());
        Output.read_free_history B.empty [send;drained];
        assert (L.append [send;drained] tail == send::drained::tail) by (FStar.Tactics.trefl ());
        HT.reads_append B.empty [send;drained] tail;
        assert (HT.reads_from B.empty tail);
        drop_four steps;
        Split.split_pair 0 send drained tail;
        assert (L.splitAt 0 tail == ([],tail)) by (FStar.Tactics.trefl ());
        assert (tail == snd (L.splitAt 4 steps));
        Seq.lemma_eq_intro (E.to_bytes []) (Seq.slice (E.to_bytes sent) 0 0);
        partial next sent hello send.after.cs_model.model_record.record_read client server;
        Transport.prefix_transitive (HT.received B.empty steps) (E.to_bytes sent) (Wire.packet hello);
        empty_around (Wire.packet hello);
        assert (HT.received B.empty tail == HT.received B.empty steps);
        actual next sent client server hello send.after after (Send.startup_history history sample)
          final_history tail inner B.empty;
        assert (inner == DS.DriverWorkflowExhausted);
        assert (status == inner);
        assert (final_history == Send.startup_history history sample);
        assert (E.to_bytes (Pair.observe next sent client server).client_sent == HT.sent B.empty steps);
        assert (E.to_bytes (Pair.observe next sent client server).client_received == HT.received B.empty steps)
      | _ -> false_elim ()));
  program_trace x p256 config serialize fuel (Some? last) plan sent client server sample;
  sample
