module Atlas.KeySchedule.ClientFlightPeer

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module K = TLS13.Keys
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Client.HandshakeTrace
module LT = TLS13.Impl.Server.LocalTrace
module DS = TLS13.Impl.Client.Driver.State
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module RT = TLS13.Crypto.RandomTrace
module History = Common.TCP.History
module SF = Atlas.KeySchedule.ServerFlight
module Replay = Atlas.KeySchedule.ServerFlightReplay
module Signing = Atlas.KeySchedule.Signing
module Flight = Atlas.KeySchedule.ClientFlight
module Stream = Atlas.KeySchedule.ClientFlightStream
module Transport = Atlas.KeySchedule.ClientFlightTransport
module F = Atlas.KeySchedule.ClientFinished
module Write = Atlas.KeySchedule.WriteReplay
module E = Atlas.KeySchedule.Encoding
module Seq = FStar.Seq
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let rec causal_from_received (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret)
  (initial received:B.bytes) (steps:list HT.step)
  : Lemma
      (requires HT.reads_from received steps /\
        History.bytes_exact_prefix (HT.received received steps)
          (B.append initial (Stream.wire_prefix flight alg traffic 4)))
      (ensures Stream.causal_reads flight alg traffic initial steps)
      (decreases steps)
  =
  match steps with
  | [] -> ()
  | first::rest ->
    let next = HT.step_received received first.action in
    Transport.journal_extends next rest;
    Transport.prefix_transitive next (HT.received next rest)
      (B.append initial (Stream.wire_prefix flight alg traffic 4));
    causal_from_received flight alg traffic initial next rest

let signing_matches (flight:Flight.server_flight) (signer:Signing.functions)
  (capacity:nat) (sample:option Signing.nonce) (traffic:C.secret) : GTot prop =
  match SF.signing_result flight.certificate_chain signer capacity sample flight.hello with
  | None -> True
  | Some signature ->
    signature == flight.signature /\
    flight.finished == K.finished_verify_data traffic
      (C.sha256 (B.append flight.hello (SF.suffix flight.certificate_chain signature)))

let sampled_flight (flight:Flight.server_flight) (signer:Signing.functions)
  (capacity:nat) (sample:option Signing.nonce) (traffic:C.secret)
  : GTot (result:Flight.server_flight{
      result.hello == flight.hello /\ result.certificate_chain == flight.certificate_chain /\
      signing_matches result signer capacity sample traffic}) =
  match SF.signing_result flight.certificate_chain signer capacity sample flight.hello with
  | None -> flight
  | Some signature ->
    {flight with signature; finished=K.finished_verify_data traffic
      (C.sha256 (B.append flight.hello (SF.suffix flight.certificate_chain signature)))}

private let empty_command (successful:bool) (rest:list Write.command)
  : Lemma (Write.wire ({Write.wire=[]; Write.successful=successful}::rest) == Write.wire rest)
  =
  Seq.lemma_eq_intro (B.append (E.to_bytes []) (Write.wire rest)) (Write.wire rest);
  Seq.lemma_eq_elim (B.append (E.to_bytes []) (Write.wire rest)) (Write.wire rest)

private let packet_command (bytes:B.bytes) (rest:list Write.command)
  : Lemma (Write.wire ({Write.wire=E.from_bytes bytes; Write.successful=true}::rest) ==
      B.append bytes (Write.wire rest))
  = E.bytes_inverse bytes

private let prefix_two (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret)
  : Lemma (Stream.wire_prefix flight alg traffic 2 ==
      B.append (Stream.packet flight alg traffic 0) (B.append (Stream.packet flight alg traffic 1) B.empty))
  =
  let p0 = Stream.packet flight alg traffic 0 in
  let p1 = Stream.packet flight alg traffic 1 in
  assert (Stream.wire_prefix flight alg traffic 0 == B.empty);
  assert (Stream.wire_prefix flight alg traffic 1 == B.append B.empty p0);
  assert (Stream.wire_prefix flight alg traffic 2 == B.append (B.append B.empty p0) p1);
  Seq.lemma_eq_intro (B.append (B.append B.empty p0) p1) (B.append p0 (B.append p1 B.empty));
  Seq.lemma_eq_elim (B.append (B.append B.empty p0) p1) (B.append p0 (B.append p1 B.empty))

private let prefix_four (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret)
  : Lemma (Stream.wire_prefix flight alg traffic 4 ==
      B.append (Stream.packet flight alg traffic 0)
        (B.append (Stream.packet flight alg traffic 1)
          (B.append (Stream.packet flight alg traffic 2) (B.append (Stream.packet flight alg traffic 3) B.empty))))
  =
  let p0 = Stream.packet flight alg traffic 0 in
  let p1 = Stream.packet flight alg traffic 1 in
  let p2 = Stream.packet flight alg traffic 2 in
  let p3 = Stream.packet flight alg traffic 3 in
  assert (Stream.wire_prefix flight alg traffic 0 == B.empty);
  assert (Stream.wire_prefix flight alg traffic 1 == B.append B.empty p0);
  assert (Stream.wire_prefix flight alg traffic 2 == B.append (B.append B.empty p0) p1);
  assert (Stream.wire_prefix flight alg traffic 3 == B.append (B.append (B.append B.empty p0) p1) p2);
  assert (Stream.wire_prefix flight alg traffic 4 ==
    B.append (B.append (B.append (B.append B.empty p0) p1) p2) p3);
  let right = B.append p0 (B.append p1 (B.append p2 (B.append p3 B.empty))) in
  Seq.lemma_eq_intro (Stream.wire_prefix flight alg traffic 4) right;
  Seq.lemma_eq_elim (Stream.wire_prefix flight alg traffic 4) right

let commands_prefix (flight:Flight.server_flight) (signer:Signing.functions)
  (capacity:nat) (sample:option Signing.nonce) (alg:C.aead_alg) (traffic:C.secret)
  : Lemma
      (requires signing_matches flight signer capacity sample traffic)
      (ensures History.bytes_exact_prefix
        (Write.wire (Replay.commands flight.certificate_chain signer capacity sample alg 0 flight.hello traffic))
        (Stream.wire_prefix flight alg traffic 4))
  =
  let p0 = Stream.packet flight alg traffic 0 in
  let p1 = Stream.packet flight alg traffic 1 in
  let p2 = Stream.packet flight alg traffic 2 in
  let p3 = Stream.packet flight alg traffic 3 in
  let c0 = {Write.wire=E.from_bytes p0; Write.successful=true} in
  let c1 = {Write.wire=E.from_bytes p1; Write.successful=true} in
  let c2 = {Write.wire=E.from_bytes p2; Write.successful=true} in
  let c3 = {Write.wire=E.from_bytes p3; Write.successful=true} in
  Stream.wire_split flight alg traffic 2;
  let commands = Replay.commands flight.certificate_chain signer capacity sample alg 0 flight.hello traffic in
  match SF.signing_result flight.certificate_chain signer capacity sample flight.hello with
  | None ->
    let failed = {Write.wire=[]; Write.successful=false} in
    assert (commands == [c0;c1;failed]);
    empty_command false [];
    packet_command p1 [failed];
    packet_command p0 [c1;failed];
    prefix_two flight alg traffic;
    assert (Write.wire commands == Stream.wire_prefix flight alg traffic 2);
    Seq.lemma_eq_intro (Stream.wire_prefix flight alg traffic 2)
      (Seq.slice (Stream.wire_prefix flight alg traffic 4) 0
        (B.length (Stream.wire_prefix flight alg traffic 2)))
  | Some _ ->
    let signed = {Write.wire=[]; Write.successful=true} in
    assert (commands == [c0;c1;signed;c2;c3]);
    packet_command p3 [];
    packet_command p2 [c3];
    empty_command true [c2;c3];
    packet_command p1 [signed;c2;c3];
    packet_command p0 [c1;signed;c2;c3];
    prefix_four flight alg traffic;
    assert (Write.wire commands == Stream.wire_prefix flight alg traffic 4);
    Seq.lemma_eq_intro (Write.wire commands)
      (Seq.slice (Stream.wire_prefix flight alg traffic 4) 0 (B.length (Write.wire commands)))

let receive_from_server (flight:Flight.server_flight) (signer:Signing.functions)
  (capacity:nat) (sample:option Signing.nonce) (alg:C.aead_alg) (traffic:C.secret) (initial:B.bytes)
  (before after:CS.connection_state) (history final_history:RT.trace)
  (received:B.bytes) (steps:list HT.step) (fuel:nat) (last:DS.driver_workflow_status)
  (server_fuel:nat) (ready:Write.gate) (write:Write.writer) (index:nat)
  (server_steps:list LT.step) (terminal:Write.status)
  : Lemma
      (requires signing_matches flight signer capacity sample traffic /\
        Stream.receiving_state flight alg traffic initial before /\ F.receiving_control before /\
        before.cs_model.model_config.config_role == CS.ClientEndpoint /\
        before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        F.network_room steps /\ HT.follows before after history final_history steps /\
        HT.reads_from received steps /\ Workflow.replay_status fuel after steps == Some last /\
        Write.server_checked_commands server_fuel ready write index (E.from_bytes initial)
          (Replay.commands flight.certificate_chain signer capacity sample alg 0 flight.hello traffic)
          server_steps terminal /\
        History.bytes_exact_prefix (HT.received received steps) (LT.sent initial server_steps))
      (ensures exists middle.
        Flight.completion_receipt flight before after history final_history steps fuel last middle /\
        Stream.read_alignment alg traffic middle /\ Stream.wire_alignment flight alg traffic initial middle)
  =
  let commands = Replay.commands flight.certificate_chain signer capacity sample alg 0 flight.hello traffic in
  let full = B.append initial (Stream.wire_prefix flight alg traffic 4) in
  E.bytes_inverse initial;
  Transport.server_prefix server_fuel ready write index (E.from_bytes initial) commands server_steps terminal;
  commands_prefix flight signer capacity sample alg traffic;
  Transport.prefix_prepend initial (Write.wire commands) (Stream.wire_prefix flight alg traffic 4);
  Transport.prefix_transitive (LT.sent initial server_steps) (B.append initial (Write.wire commands)) full;
  Transport.prefix_transitive (HT.received received steps) (LT.sent initial server_steps) full;
  causal_from_received flight alg traffic initial received steps;
  Stream.receive_workflow flight alg traffic initial before after history final_history steps fuel last
