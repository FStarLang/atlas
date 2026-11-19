module Atlas.KeySchedule.ClientEmptyServerReplay

module DS = TLS13.Impl.Client.Driver.State
module Read = Atlas.KeySchedule.ReadReplay
module Write = Atlas.KeySchedule.WriteReplay
module Hello = Atlas.KeySchedule.ClientServerHelloReplay
module Client = Atlas.KeySchedule.ClientHandshakeReplay
module Run = Atlas.KeySchedule.ClientReceiveController
module Pair = Atlas.KeySchedule.PairedHandshakeFrontend
module L = FStar.List.Tot
module B = TLS13.Bytes
module E = Atlas.KeySchedule.Encoding
module Seq = FStar.Seq
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Client.HandshakeTrace
module RT = TLS13.Crypto.RandomTrace
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module Prefix = Atlas.KeySchedule.ClientServerHelloPrefix
module Wire = Atlas.KeySchedule.ClientServerHelloWire
module Transport = Atlas.KeySchedule.ClientFlightTransport
module Round = Atlas.KeySchedule.ClientReceiveRound
module BS = Common.BufferedStream
module History = Common.TCP.History
module Connect = TLS13.Impl.Client.Driver.Connect
module Entry = Atlas.KeySchedule.ClientConnectReplay
module Initial = Atlas.KeySchedule.ClientInitialReplay
module Sampling = Atlas.KeySchedule.ClientStartupSampling
module Metadata = Atlas.KeySchedule.ClientHelloSampling
module Serialize = Atlas.KeySchedule.HelloSerializer
module X = Atlas.KeySchedule.X25519
module Send = Atlas.KeySchedule.ClientHelloSendReplay
module Transcript = Atlas.KeySchedule.ClientHelloTranscript
module Split = Atlas.KeySchedule.ClientInstallationPrefix

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let empty_reader (_:nat) (_ _:TLS.Types.bytes) : TLS.Types.bytes = []

private let empty_extend (bytes:TLS.Types.bytes)
  : Lemma (Write.extend bytes [] == bytes)
  =
  E.bytes_roundtrip bytes;
  Seq.lemma_eq_intro (B.append (E.to_bytes bytes) (E.to_bytes [])) (E.to_bytes bytes);
  Seq.lemma_eq_elim (B.append (E.to_bytes bytes) (E.to_bytes [])) (E.to_bytes bytes)

let rec no_input (fuel:nat) (more:Read.classifier{Read.realizes more})
  (read:Read.reader) (index:nat) (received:TLS.Types.bytes)
  : Lemma
      (requires forall i. read i received [] == [])
      (ensures (
        let result = Read.run fuel more read index received [] in
        result.status == Read.ReadExhausted /\ result.pending == [] /\ result.received == received /\
        L.length result.chunks == fuel))
      (decreases fuel)
  =
  if fuel = 0 then ()
  else (
    Read.record_more_realizes ();
    assert (more []);
    empty_extend received;
    empty_extend [];
    assert (read index received [] == []);
    no_input (fuel-1) more read (index+1) received
  )

let public (plan:Pair.client_plan) (client server:TLS.Secrets.secret)
  : Lemma
      (requires Read.realizes plan.more /\ plan.before.pending == [] /\ plan.before.received == [] /\
        (forall i. plan.reader [] i [] [] == []))
      (ensures Pair.observe plan [] client server ==
        {Pair.server_sent=[]; Pair.client_sent=plan.initial;
         Pair.client_received=[]; Pair.client_status=DS.DriverWorkflowExhausted})
  =
  if plan.fuel = 0 then ()
  else (
    no_input plan.fuel plan.more (plan.reader []) plan.before.read_index [];
    assert ((Hello.run plan.fuel plan.more (plan.reader []) plan.packet plan.fragment plan.seen plan.suites plan.before).outcome ==
      Run.InputExhausted)
  )

private let empty_bytes (bytes:B.bytes)
  : Lemma (requires B.length bytes == 0) (ensures bytes == B.empty)
  =
  Seq.lemma_eq_intro bytes B.empty;
  Seq.lemma_eq_elim bytes B.empty

let rec empty_policy (index:nat) (chunks:list B.bytes)
  : Lemma
      (requires BS.received_after B.empty chunks == B.empty)
      (ensures Read.policy empty_reader index [] [] chunks)
      (decreases chunks)
  =
  match chunks with
  | [] -> ()
  | chunk::rest ->
    Transport.read_extends (B.append B.empty chunk) rest;
    empty_bytes chunk;
    empty_bytes (B.append B.empty chunk);
    empty_extend [];
    empty_policy (index+1) rest

let rec empty_suffix (count:nat) (steps:list HT.step)
  : Lemma
      (requires HT.reads_from B.empty steps /\ HT.received B.empty steps == B.empty)
      (ensures HT.reads_from B.empty (snd (L.splitAt count steps)) /\
        HT.received B.empty (snd (L.splitAt count steps)) == B.empty)
      (decreases count)
  =
  if count = 0 then (
    assert (L.splitAt 0 steps == ([],steps)) by (FStar.Tactics.trefl ())
  ) else match steps with
  | [] -> ()
  | first::rest ->
    let next = HT.step_received B.empty first.action in
    Transport.journal_extends next rest;
    empty_bytes next;
    empty_suffix (count-1) rest

let actual (hello:TLS13.Wire.Generated.ServerHello.serverHello{Wire.profile hello})
  (before:Run.state) (origin:CS.connection_state{Prefix.pending origin})
  (after:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status)
  : Lemma
      (requires Round.matches before origin /\ before.received == [] /\ before.pending == [] /\
        origin.cs_wire_log.raw_received == B.empty /\
        HT.follows origin after history final_history steps /\ HT.reads_from B.empty steps /\
        HT.received B.empty steps == B.empty /\ Workflow.replay_status fuel after steps == Some last)
      (ensures last == DS.DriverWorkflowExhausted /\
        HT.sent origin.cs_wire_log.raw_sent steps == origin.cs_wire_log.raw_sent /\ final_history == history)
  =
  let packet = Wire.packet hello in
  let fragment = TLS13.Wire.Spec.serialize_handshake (TLS13.Messages.ServerHello hello) in
  let seen = Some? origin.cs_model.model_handshake.hs_server_hello in
  let suites = match origin.cs_model.model_handshake.hs_start with
    | None -> None | Some start -> Some start.start_cipher_suites in
  empty_bytes (E.to_bytes []);
  Seq.lemma_eq_intro B.empty (Seq.slice (B.append origin.cs_wire_log.raw_received (B.append packet B.empty)) 0 0);
  Prefix.extract hello origin after history final_history B.empty steps fuel last B.empty;
  if fuel = 0 then ()
  else match steps with
  | first::network::rest ->
    let received = HT.step_received B.empty network.action in
    Transport.journal_extends received rest;
    empty_bytes received;
    (match network.action with
     | HT.Network _ _ _ _ execution ->
       empty_policy before.read_index (FStar.Ghost.reveal execution.completed_drive_read_chunks)
     | _ -> false_elim ());
    Read.record_more_realizes ();
    no_input fuel Read.record_more empty_reader before.read_index [];
    Hello.head fuel Read.record_more empty_reader (E.from_bytes packet) (E.from_bytes fragment)
      hello seen suites before origin after history final_history first network rest last B.empty;
    assert ((Hello.run fuel Read.record_more empty_reader (E.from_bytes packet) (E.from_bytes fragment)
      seen suites before).outcome == Run.InputExhausted);
    assert (rest == []);
    assert (HT.sent origin.cs_wire_log.raw_sent [first;network] == origin.cs_wire_log.raw_sent)
      by (FStar.Tactics.norm [delta_only [`%HT.sent]; iota; zeta]; FStar.Tactics.smt ())
  | _ -> false_elim ()

let terminal (prefix:Send.result) : Pair.observation =
  match prefix with
  | Send.Stopped sent status ->
    {Pair.server_sent=[]; Pair.client_sent=sent; Pair.client_received=[]; Pair.client_status=status}
  | Send.Sent sent _ ->
    {Pair.server_sent=[]; Pair.client_sent=sent; Pair.client_received=[]; Pair.client_status=DS.DriverWorkflowExhausted}

private let entry_empty (transcript:TLS.Types.bytes) (st:CS.connection_state)
  : Lemma
      (requires Round.matches (Client.initial transcript) st)
      (ensures st.cs_wire_log.raw_received == B.empty)
  = empty_bytes st.cs_wire_log.raw_received

let initial_actual (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function{Metadata.realizes_p256 p256}) (config:Initial.config)
  (serialize:Serialize.client_serializer{Serialize.client_agrees config serialize})
  (hello:TLS13.Wire.Generated.ServerHello.serverHello{Wire.profile hello})
  (after:CS.connection_state) (history final_history:RT.trace) (fuel:nat)
  (steps:list HT.step) (status:DS.driver_workflow_status) (last:option DS.driver_workflow_status)
  (write:Write.writer) (index:nat)
  : Ghost (option Sampling.outcome)
      (requires HT.follows (CS.initial config) after history final_history steps /\
        Connect.completion (CS.initial config) after history final_history fuel status last steps /\
        Send.policy write index (snd (L.splitAt 2 steps)) /\
        HT.reads_from B.empty steps /\ HT.received B.empty steps == B.empty)
      (ensures (fun sample ->
        let result = terminal (Entry.observe x p256 config serialize fuel write index (Some? last) sample) in
        result.client_status == status /\ E.to_bytes result.client_sent == HT.sent B.empty steps /\
        E.to_bytes result.client_received == HT.received B.empty steps /\
        final_history == Send.startup_history history sample))
  =
  let sample = Entry.actual x p256 config serialize after history final_history fuel steps status last write index in
  let prefix = Entry.observe x p256 config serialize fuel write index (Some? last) sample in
  empty_bytes (E.to_bytes []);
  (match prefix with
   | Send.Stopped _ stopped ->
     assert (stopped == status);
     assert (final_history == Send.startup_history history sample)
   | Send.Sent sent remaining ->
     assert (Some? last);
     let inner = Some?.v last in
     assert (prefix == Initial.observe x p256 config serialize fuel write index sample);
     assert (prefix == Send.from_initial fuel sample (Metadata.metadata_ready config)
       (Initial.packet x p256 config serialize sample) write index);
     assert (Some? sample /\ (Some?.v sample).successful);
     empty_suffix 2 steps;
     let suffix = Send.startup_tail sample steps in
     assert (suffix == snd (L.splitAt 2 steps));
     (match suffix with
      | send::drained::tail ->
        empty_suffix 2 suffix;
        Split.split_pair 0 send drained tail;
        assert (L.splitAt 0 tail == ([],tail)) by (FStar.Tactics.trefl ());
        entry_empty (Transcript.payload sent) send.after;
        actual hello (Client.initial (Transcript.payload sent)) send.after after
          (Send.startup_history history sample) final_history tail remaining inner;
        assert (inner == DS.DriverWorkflowExhausted);
        assert (status == inner);
        assert (final_history == Send.startup_history history sample)
      | _ -> false_elim ()));
  sample
