module Atlas.KeySchedule.ClientStartupHandshake

open FStar.Real

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Client.HandshakeTrace
module RT = TLS13.Crypto.RandomTrace
module DS = TLS13.Impl.Client.Driver.State
module Connect = TLS13.Impl.Client.Driver.Connect
module Entry = Atlas.KeySchedule.ClientConnectReplay
module Initial = Atlas.KeySchedule.ClientInitialReplay
module Sampling = Atlas.KeySchedule.ClientStartupSampling
module Metadata = Atlas.KeySchedule.ClientHelloSampling
module Send = Atlas.KeySchedule.ClientHelloSendReplay
module Receiving = Atlas.KeySchedule.ClientStartupReceiving
module Pair = Atlas.KeySchedule.PairedHandshakeFrontend
module Transcript = Atlas.KeySchedule.ClientHelloTranscript
module Serialize = Atlas.KeySchedule.HelloSerializer
module X = Atlas.KeySchedule.X25519
module P = TLS.Crypto
module Primitives = Atlas.KeySchedule.Primitives
module E = Atlas.KeySchedule.Encoding
module Wire = Atlas.KeySchedule.ClientServerHelloWire
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module Flight = Atlas.KeySchedule.ClientFlight
module Stream = Atlas.KeySchedule.ClientFlightStream
module Stop = Atlas.KeySchedule.ClientServerHelloStopReplay
module Journal = Atlas.KeySchedule.ClientReceiveJournal
module Completion = Atlas.KeySchedule.ClientFinished
module Output = Atlas.KeySchedule.ClientFinishedOutput
module Run = Atlas.KeySchedule.ClientReceiveController
module History = Common.TCP.History
module Split = Atlas.KeySchedule.ClientInstallationPrefix
module Program = Atlas.KeySchedule.EntropyProgram
module O = SSProve.Oracle
module D = SSProve.Distribution
module Random = Atlas.KeySchedule.RandomTrace
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let sent_sample (x:X.functions) (p256:Metadata.p256_public_function) (config:Initial.config)
  (serialize:Serialize.client_serializer) (fuel:nat) (connected:bool)
  (plan:Pair.client_plan) (sample:option Sampling.outcome)
  : Lemma (
      Send.Sent? (Entry.observe x p256 config serialize fuel plan.write plan.write_index connected sample) ==>
      Some? sample /\ (Some?.v sample).successful)
  =
  if not connected || fuel = 0 then ()
  else match sample with
  | None -> ()
  | Some startup -> if startup.successful then () else ()

let observe (p:P.primitives) (x:X.functions) (p256:Metadata.p256_public_function)
  (config:Initial.config) (serialize:Serialize.client_serializer) (fuel:nat) (connected:bool)
  (plan:Pair.client_plan) (peer:C.x25519_private) (server_sent:TLS.Types.bytes)
  (sample:option Sampling.outcome) : Pair.observation =
  let prefix = Entry.observe x p256 config serialize fuel plan.write plan.write_index connected sample in
  sent_sample x p256 config serialize fuel connected plan sample;
  match prefix with
  | Send.Stopped sent status ->
    {Pair.server_sent=server_sent; Pair.client_sent=sent; Pair.client_received=[]; Pair.client_status=status}
  | Send.Sent sent remaining ->
    let transcript = E.from_bytes (B.append (E.to_bytes (Transcript.payload sent)) (E.to_bytes plan.fragment)) in
    let keys = Receiving.keys p x (Some?.v sample) peer transcript in
    Pair.observe_prefix plan server_sent prefix keys.client_handshake keys.server_handshake

let sampled (p:P.primitives) (x:X.functions) (p256:Metadata.p256_public_function)
  (config:Initial.config) (serialize:Serialize.client_serializer) (fuel:nat) (connected:bool)
  (plan:Pair.client_plan) (peer:C.x25519_private) (server_sent:TLS.Types.bytes)
  (sample:Sampling.outcome) : Pair.observation =
  observe p x p256 config serialize fuel connected plan peer server_sent (Some sample)

let program (p:P.primitives) (x:X.functions) (p256:Metadata.p256_public_function)
  (config:Initial.config) (serialize:Serialize.client_serializer) (fuel:nat) (connected:bool)
  (plan:Pair.client_plan) (peer:C.x25519_private) (server_sent:TLS.Types.bytes)
  : Program.code Pair.observation =
  if connected && fuel > 0 then
    Sampling.with_samples (sampled p x p256 config serialize fuel connected plan peer server_sent)
  else O.Ret (observe p x p256 config serialize fuel connected plan peer server_sent None)

let program_trace (p:P.primitives) (x:X.functions) (p256:Metadata.p256_public_function)
  (config:Initial.config) (serialize:Serialize.client_serializer) (fuel:nat) (connected:bool)
  (plan:Pair.client_plan) (peer:C.x25519_private) (server_sent:TLS.Types.bytes)
  (sample:option Sampling.outcome{None? sample <==> not connected \/ fuel == 0})
  : Lemma (Program.executes (program p x p256 config serialize fuel connected plan peer server_sent)
      (Initial.entropy sample)
      (observe p x p256 config serialize fuel connected plan peer server_sent sample))
  =
  match sample with
  | None -> ()
  | Some startup ->
    Sampling.with_samples_trace (sampled p x p256 config serialize fuel connected plan peer server_sent) startup

let distribution (p:P.primitives) (x:X.functions) (p256:Metadata.p256_public_function)
  (config:Initial.config) (serialize:Serialize.client_serializer) (fuel:nat) (connected:bool)
  (plan:Pair.client_plan) (peer:C.x25519_private) (server_sent:TLS.Types.bytes)
  (rng:Random.source) (failure:Random.failure_policy) (history:RT.trace)
  : Lemma
      (requires Random.per_call rng failure)
      (ensures (
        let code = program p x p256 config serialize fuel connected plan peer server_sent in
        Program.sequential code /\ D.mass (Program.run code rng history) == 1.0R /\
        D.equivalent (Program.run code rng history)
          (Program.run code (Random.ideal_source failure) history)))
  =
  if connected && fuel > 0 then (
    Sampling.with_samples_sequential (sampled p x p256 config serialize fuel connected plan peer server_sent);
    Sampling.run_normalized rng failure history;
    Sampling.run_refines rng failure history;
    Sampling.with_samples_expectation
      (sampled p x p256 config serialize fuel connected plan peer server_sent) rng history (fun _ -> 1.0R);
    let law (test:Pair.observation -> Tot real)
      : Lemma (
          D.expect (Program.run (program p x p256 config serialize fuel connected plan peer server_sent)
            rng history) test ==
          D.expect (Program.run (program p x p256 config serialize fuel connected plan peer server_sent)
            (Random.ideal_source failure) history) test) =
      Sampling.with_samples_expectation
        (sampled p x p256 config serialize fuel connected plan peer server_sent) rng history test;
      Sampling.with_samples_expectation
        (sampled p x p256 config serialize fuel connected plan peer server_sent)
        (Random.ideal_source failure) history test in
    FStar.Classical.forall_intro law
  )

let recorded (history:RT.trace) (sample:option Sampling.outcome) (steps:list HT.step) : prop =
  match sample,steps with
  | Some startup,first::_ -> first.HT.final_history == L.append history startup.Sampling.draws
  | None,_ -> True
  | _ -> False

let unique (history:RT.trace) (left right:option Sampling.outcome) (steps:list HT.step)
  : Lemma
      (requires recorded history left steps /\ recorded history right steps /\ (None? left <==> None? right))
      (ensures left == right)
  =
  match left,right,steps with
  | Some a,Some b,_::_ ->
    FStar.List.Tot.Properties.append_injective history history a.Sampling.draws b.Sampling.draws
  | None,None,_ -> ()
  | _ -> false_elim ()

let continuation (p:P.primitives) (x:X.functions) (config:Initial.config)
  (peer:C.x25519_private) (hello:TLS13.Wire.Generated.ServerHello.serverHello)
  (flight:Flight.server_flight) (plan:Pair.client_plan) (server_sent:TLS.Types.bytes)
  (sample:option Sampling.outcome) (prefix:Send.result) (steps:list HT.step) : GTot prop =
  match prefix with
  | Send.Stopped _ _ -> True
  | Send.Sent sent remaining ->
    (match sample with
     | Some startup ->
       if startup.successful then
         let keys = Receiving.keys p x startup peer (E.from_bytes flight.hello) in
         let tail = snd (L.splitAt 4 steps) in
         let next = Pair.after_client_hello plan sent remaining in
         let reception = Stop.reception next server_sent in
         flight.hello == B.append (E.to_bytes (Transcript.payload sent))
           (W.serialize_handshake (M.ServerHello hello)) /\
         History.bytes_exact_prefix (HT.received B.empty steps)
           (B.append (Wire.packet hello)
             (Stream.wire_prefix flight (Receiving.algorithm hello) (Receiving.secret keys.server_handshake) 4)) /\
         Stop.policy next server_sent tail /\
         (4 <= remaining /\ reception.outcome == Run.Proceed ==>
           (let rest = snd (L.splitAt 8 tail) in
            Journal.policy (plan.reader server_sent) reception.next.read_index reception.next.received rest /\
            Completion.network_room rest /\
            Output.completion_policy plan.write (plan.write_index+1) (snd (Completion.receiving_split rest))))
       else False
     | None -> False)

private let drop_four (steps:list HT.step)
  : Lemma (snd (L.splitAt 2 (snd (L.splitAt 2 steps))) == snd (L.splitAt 4 steps))
  =
  match steps with
  | first::second::rest ->
    Split.split_pair 0 first second rest;
    assert (L.splitAt 0 rest == ([],rest)) by (FStar.Tactics.trefl ());
    Split.split_pair 1 first second rest
  | [] | [_] -> ()

private let encoded_empty ()
  : Lemma (E.to_bytes [] == B.empty)
  =
  FStar.Seq.lemma_eq_intro (E.to_bytes []) B.empty;
  FStar.Seq.lemma_eq_elim (E.to_bytes []) B.empty

let actual (p:P.primitives{Primitives.agrees 16762 p}) (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function{Metadata.realizes_p256 p256}) (config:Initial.config)
  (serialize:Serialize.client_serializer{Serialize.client_agrees config serialize})
  (plan:Pair.client_plan) (peer:C.x25519_private) (server_sent:TLS.Types.bytes)
  (hello:TLS13.Wire.Generated.ServerHello.serverHello{Wire.profile hello}) (flight:Flight.server_flight)
  (after:CS.connection_state) (history final_history:RT.trace) (fuel:nat)
  (steps:list HT.step) (status:DS.driver_workflow_status) (last:option DS.driver_workflow_status)
  (sample:option Sampling.outcome{None? sample <==> None? last \/ fuel == 0})
  : Lemma
      (requires Receiving.realizes config (Receiving.algorithm hello) plan /\
        CS.server_hello_kex hello == Some (| C.KexX25519, x.public peer |) /\
        plan.packet == E.from_bytes (Wire.packet hello) /\
        plan.fragment == E.from_bytes (W.serialize_handshake (M.ServerHello hello)) /\
        plan.suites == Some config.config_cipher_suites /\
        B.length flight.hello <= 16762 /\ B.length flight.certificate_chain <= 16384 /\
        C.credential_signature_scheme flight.certificate_chain == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        HT.follows (CS.initial config) after history final_history steps /\
        Connect.completion (CS.initial config) after history final_history fuel status last steps /\
        Send.policy plan.write plan.write_index (snd (L.splitAt 2 steps)) /\
        HT.reads_from B.empty steps /\ recorded history sample steps /\
        continuation p x config peer hello flight plan server_sent sample
          (Entry.observe x p256 config serialize fuel plan.write plan.write_index (Some? last) sample) steps)
      (ensures (
        let result = observe p x p256 config serialize fuel (Some? last) plan peer server_sent sample in
        result.client_status == (match last with | None -> status | Some inner -> inner) /\
        (result.client_status <> DS.DriverWorkflowOk ==> result.client_status == status) /\
        E.to_bytes result.client_sent == HT.sent B.empty steps /\
        E.to_bytes result.client_received == HT.received B.empty steps /\
        final_history == Send.startup_history history sample /\
        Program.executes (program p x p256 config serialize fuel (Some? last) plan peer server_sent)
          (Initial.entropy sample) result))
  =
  let actual = Entry.actual x p256 config serialize after history final_history fuel steps status last
    plan.write plan.write_index in
  unique history actual sample steps;
  let prefix = Entry.observe x p256 config serialize fuel plan.write plan.write_index (Some? last) sample in
  let observed = observe p x p256 config serialize fuel (Some? last) plan peer server_sent sample in
  let suffix = Send.startup_tail sample steps in
  assert (HT.sent B.empty steps == HT.sent B.empty suffix /\
          HT.received B.empty steps == HT.received B.empty suffix);
  sent_sample x p256 config serialize fuel (Some? last) plan sample;
  (match prefix with
   | Send.Stopped _ stopped ->
     encoded_empty ();
     assert (stopped == (match last with | None -> status | Some inner -> inner));
     assert (E.to_bytes observed.client_sent == HT.sent B.empty suffix /\
             E.to_bytes observed.client_received == HT.received B.empty suffix)
   | Send.Sent sent remaining ->
     let startup = Some?.v sample in
     let inner = Some?.v last in
     (match suffix with
      | send::drained::tail ->
        assert (Output.read_free [send;drained])
          by (FStar.Tactics.norm [delta_only [`%Output.read_free]; iota; zeta]; FStar.Tactics.smt ());
        Output.read_free_history B.empty [send;drained];
        assert (L.append [send;drained] tail == send::drained::tail) by (FStar.Tactics.trefl ());
        HT.reads_append B.empty [send;drained] tail;
        drop_four steps;
        Split.split_pair 0 send drained tail;
        assert (L.splitAt 0 tail == ([],tail)) by (FStar.Tactics.trefl ());
        assert (tail == snd (L.splitAt 4 steps));
        Entry.suffix_capacities 4 steps;
        E.bytes_inverse (W.serialize_handshake (M.ServerHello hello));
        Receiving.replay config p x startup peer hello flight plan server_sent sent remaining
          send drained tail after (Send.startup_history history sample) final_history inner;
        assert (observed.client_status == inner);
        assert (E.to_bytes observed.client_sent == HT.sent B.empty suffix /\
                E.to_bytes observed.client_received == HT.received B.empty suffix)
      | _ -> false_elim ()));
  program_trace p x p256 config serialize fuel (Some? last) plan peer server_sent sample
