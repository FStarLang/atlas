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
