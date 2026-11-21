module Atlas.KeySchedule.ClientHandshakeReplay

module HT = TLS13.Impl.Client.HandshakeTrace
module E = Atlas.KeySchedule.Encoding
module Run = Atlas.KeySchedule.ClientReceiveController
module Journal = Atlas.KeySchedule.ClientReceiveJournal
module Completion = Atlas.KeySchedule.ClientReceiveCompletion
module Prefix = Atlas.KeySchedule.ClientInstallationPrefix
module Frame = Atlas.KeySchedule.ClientReceiveFrame
module L = FStar.List.Tot
module CS = TLS13.Spec.StateMachine
module Derive = Atlas.KeySchedule.ClientDerivationPrefix
module CM = TLS13.Impl.ConnectionState.Model
module Hello = Atlas.KeySchedule.ClientServerHelloReplay
module HelloPrefix = Atlas.KeySchedule.ClientServerHelloPrefix
module HelloWire = Atlas.KeySchedule.ClientServerHelloWire
module HelloNative = Atlas.KeySchedule.ClientServerHello
module Seq = FStar.Seq
module B = TLS13.Bytes
module Startup = Atlas.KeySchedule.ClientStartup
module Production = Atlas.KeySchedule.ClientHelloProduction
module Initial = Atlas.KeySchedule.ClientInitialPrefix
module Stream = Atlas.KeySchedule.ClientFlightStream
module ReceiveBounds = Atlas.KeySchedule.ClientReceiveBounds
module BufferedFlight = Atlas.KeySchedule.ClientFlight
module FlightAuthentication = Atlas.KeySchedule.ClientFlightAuthentication

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

private let empty_prefix (bytes:B.bytes)
  : Lemma (B.append B.empty bytes == bytes)
  =
  Seq.lemma_eq_intro (B.append B.empty bytes) bytes;
  Seq.lemma_eq_elim (B.append B.empty bytes) bytes

let initial_actual config start initialized after draws transcript =
  Startup.selected_frame (CS.initial config) initialized draws;
  Production.state initialized after start;
  reveal_opaque (`%Startup.selected) Startup.selected;
  let actual = FStar.IndefiniteDescription.indefinite_description_ghost CS.handshake_start
    (fun selected -> initialized == CM.started_handshake_state (CS.initial config) selected) in
  assert (actual == start);
  Seq.lemma_eq_intro (E.to_bytes []) B.empty;
  Seq.lemma_eq_elim (E.to_bytes []) B.empty;
  empty_prefix B.empty;
  empty_prefix (Production.packet start);
  let fragment = TLS13.Wire.Spec.serialize_handshake (TLS13.Messages.ClientHello (CM.client_hello_of_start start)) in
  empty_prefix fragment

let sent_actual config draws send capacity =
  Initial.initial config;
  Initial.selected_pending (CS.initial config) send.HT.before draws capacity;
  Startup.selected_frame (CS.initial config) send.before draws;
  Production.actual send capacity;
  let start = Some?.v send.before.cs_model.model_handshake.hs_start in
  Production.state send.before send.after start;
  let fragment = TLS13.Wire.Spec.serialize_handshake (TLS13.Messages.ClientHello (CM.client_hello_of_start start)) in
  empty_prefix fragment;
  initial_actual config start send.before send.after draws
    (E.from_bytes send.after.cs_model.model_handshake.hs_transcript);
  HT.step_sent_complete send

let derived_actual origin shared before =
  Derive.derived origin shared

let installed_actual origin public authentication received pending read_index =
  Prefix.completed_keys origin;
  Prefix.state_frame origin 2;
  Frame.installed origin;
  reveal_opaque (`%Prefix.state) Prefix.state

let actual fuel input_limit transcript_limit alg hostname anchors time capacity certificate
  key_limit signature_input_limit signature_limit signature more read decoders finished build output
  write write_index initial before client server st0 after middle history final_history steps last =
  Journal.actual fuel input_limit transcript_limit alg hostname anchors time capacity certificate
    key_limit signature_input_limit signature_limit signature more read decoders finished build server
    before st0 after middle history final_history steps last;
  Journal.scope_networks input_limit transcript_limit key_limit signature_input_limit signature_limit steps;
  let receiving = Run.run fuel hostname certificate signature more read decoders finished build (E.encode server) before in
  Completion.actual transcript_limit alg 0 output client server write write_index fuel receiving
    st0 after middle history final_history steps last;
  E.bytes_inverse (HT.received (E.to_bytes before.Run.received) steps)

let stream_actual flight wire_initial fuel alg hostname anchors time capacity certificate
  key_limit signature_input_limit signature_limit signature more read decoders finished build output
  write write_index initial before client server st0 after history final_history steps last =
  let middle = FlightAuthentication.completion flight alg server wire_initial st0 after history final_history steps
    fuel last key_limit signature_input_limit signature_limit in
  actual fuel ReceiveBounds.input_limit ReceiveBounds.transcript_limit alg hostname anchors time capacity certificate
    key_limit signature_input_limit signature_limit signature more read decoders finished build output
    write write_index initial before client server st0 after middle history final_history steps last

private let rec successful_complete (steps:list HT.step)
  : Lemma (requires HT.successful steps) (ensures HT.complete steps) (decreases steps)
  = match steps with | [] -> () | _::rest -> successful_complete rest

private let complete_cut (count:nat) (steps:list HT.step)
  : Lemma (requires count == 2) (ensures L.splitAt (2*count) steps == L.splitAt 4 steps)
  = ()

private let prefix_length (count:nat) : n:nat{n == 2 * count} = 2 * count

let pending_actual fuel input_limit transcript_limit alg hostname anchors time capacity certificate
  key_limit signature_input_limit signature_limit signature more read decoders finished build output
  write write_index initial before client server origin after middle history final_history steps last =
  Prefix.extract origin fuel last after history final_history steps;
  Prefix.initial_state origin;
  let count = Prefix.rounds 0 fuel in
  let front, rest = L.splitAt (prefix_length count) steps in
  Prefix.state_frame origin count;
  successful_complete front;
  HT.sent_complete origin (Prefix.state origin count) history history front;
  HT.sent_append origin.CS.cs_wire_log.raw_sent front rest;
  Prefix.reads_unchanged (E.to_bytes before.Run.received) front;
  HT.reads_append (E.to_bytes before.received) front rest;
  E.bytes_inverse origin.cs_wire_log.raw_sent;
  if fuel < 2 then ()
  else (
    assert (count == 2);
    complete_cut count steps;
    assert (rest == snd (L.splitAt 4 steps));
    installed_actual origin before.public before.authentication before.received before.pending before.read_index;
    Prefix.phase_control origin 2;
    let entry = installed before.public before.authentication before.received before.pending before.read_index in
    actual (fuel-2) input_limit transcript_limit alg hostname anchors time capacity certificate
      key_limit signature_input_limit signature_limit signature more read decoders finished build output
      write write_index initial entry client server (Prefix.state origin 2) after middle
      history final_history rest last
  )

let pending_stream_actual flight fuel alg hostname anchors time capacity certificate
  key_limit signature_input_limit signature_limit signature more read decoders finished build output
  write write_index initial before client server origin after history final_history steps last =
  let middle =
    if fuel < 2 then after
    else (
      Prefix.extract origin fuel last after history final_history steps;
      assert (Prefix.rounds 0 fuel == 2);
      complete_cut (Prefix.rounds 0 fuel) steps;
      let rest = snd (L.splitAt 4 steps) in
      Stream.installed_state flight origin;
      Prefix.state_frame origin 2;
      reveal_opaque (`%Prefix.state) Prefix.state;
      assert (FlightAuthentication.matches flight (Prefix.state origin 2));
      FlightAuthentication.completion flight alg server origin.CS.cs_wire_log.raw_received
        (Prefix.state origin 2) after history final_history rest (fuel-2) last
        key_limit signature_input_limit signature_limit
    ) in
  pending_actual fuel ReceiveBounds.input_limit ReceiveBounds.transcript_limit alg hostname anchors time capacity certificate
    key_limit signature_input_limit signature_limit signature more read decoders finished build output
    write write_index initial before client server origin after middle history final_history steps last

let honest_actual fuel input_limit transcript_limit alg hostname anchors time capacity certificate
  key_limit signature_input_limit signature_limit signature more read decoders finished build output
  write write_index initial before client server origin x start hello own peer shared
  after middle history final_history steps last =
  Derive.extract origin after history final_history steps fuel last;
  E.bytes_inverse origin.CS.cs_wire_log.raw_sent;
  if fuel = 0 then ()
  else match steps with
  | first::rest ->
    let value = Derive.honest x first start hello own peer in
    assert (value == shared);
    let drained, tail = match rest with | [] -> false_elim () | drained::tail -> drained,tail in
    derived_actual origin shared before;
    let next = CM.derived_shared_secret_state origin shared in
    assert (L.append [first;drained] tail == first::drained::tail)
      by (FStar.Tactics.trefl ());
    assert (Prefix.local_only [first;drained])
      by (FStar.Tactics.norm [delta_only [`%Prefix.local_only]; iota; zeta]; FStar.Tactics.smt ());
    Prefix.reads_unchanged (E.to_bytes before.Run.received) [first;drained];
    HT.reads_append (E.to_bytes before.received) [first;drained] tail;
    HT.single first;
    HT.single drained;
    HT.append origin next next history history history [first] [drained];
    HT.sent_complete origin next history history [first;drained];
    HT.sent_append origin.cs_wire_log.raw_sent [first;drained] tail;
    Prefix.split_pair 2 first drained tail;
    pending_actual (fuel-1) input_limit transcript_limit alg hostname anchors time capacity certificate
      key_limit signature_input_limit signature_limit signature more read decoders finished build output
      write write_index initial (derived before) client server next after middle history final_history tail last
  | _ -> false_elim ()

let honest_stream_actual flight fuel alg hostname anchors time capacity certificate
  key_limit signature_input_limit signature_limit signature more read decoders finished build output
  write write_index initial before client server origin x start hello own peer shared
  after history final_history steps last =
  Derive.extract origin after history final_history steps fuel last;
  E.bytes_inverse origin.CS.cs_wire_log.raw_sent;
  if fuel = 0 then ()
  else match steps with
  | first::rest ->
    let value = Derive.honest x first start hello own peer in
    assert (value == shared);
    let drained, tail = match rest with | [] -> false_elim () | drained::tail -> drained,tail in
    derived_actual origin shared before;
    let next = CM.derived_shared_secret_state origin shared in
    assert (L.append [first;drained] tail == first::drained::tail)
      by (FStar.Tactics.trefl ());
    assert (Prefix.local_only [first;drained])
      by (FStar.Tactics.norm [delta_only [`%Prefix.local_only]; iota; zeta]; FStar.Tactics.smt ());
    Prefix.reads_unchanged (E.to_bytes before.Run.received) [first;drained];
    HT.reads_append (E.to_bytes before.received) [first;drained] tail;
    HT.single first;
    HT.single drained;
    HT.append origin next next history history history [first] [drained];
    HT.sent_complete origin next history history [first;drained];
    HT.sent_append origin.cs_wire_log.raw_sent [first;drained] tail;
    Prefix.split_pair 2 first drained tail;
    pending_stream_actual flight (fuel-1) alg hostname anchors time capacity certificate
      key_limit signature_input_limit signature_limit signature more read decoders finished build output
      write write_index initial (derived before) client server next after history final_history tail last
  | _ -> false_elim ()

let hello_actual fuel input_limit transcript_limit alg hostname anchors time capacity certificate
  key_limit signature_input_limit signature_limit signature more read decoders finished build output
  write write_index initial before packet fragment seen suites client server origin x start hello own peer shared
  after middle history final_history steps last tail =
  HelloPrefix.extract hello origin after history final_history (E.to_bytes before.Run.received)
    steps fuel last tail;
  E.bytes_inverse origin.CS.cs_wire_log.raw_sent;
  if fuel = 0 then ()
  else match steps with
  | first::network::rest ->
    Hello.head fuel more read packet fragment hello seen suites before origin after
      history final_history first network rest last tail;
    let reception = Hello.run fuel more read packet fragment seen suites before in
    assert (L.append [first;network] rest == first::network::rest)
      by (FStar.Tactics.trefl ());
    assert (HT.sent origin.cs_wire_log.raw_sent [first;network] == origin.cs_wire_log.raw_sent)
      by (FStar.Tactics.norm [delta_only [`%HT.sent]; iota; zeta]; FStar.Tactics.smt ());
    HT.sent_append origin.cs_wire_log.raw_sent [first;network] rest;
    HT.reads_single (E.to_bytes before.received) network;
    if reception.outcome = Run.Proceed then (
      HelloNative.derivation_entry hello origin network.after (HelloWire.packet hello);
      Seq.lemma_eq_intro (B.append origin.cs_wire_log.raw_sent B.empty) origin.cs_wire_log.raw_sent;
      Seq.lemma_eq_elim (B.append origin.cs_wire_log.raw_sent B.empty) origin.cs_wire_log.raw_sent;
      Prefix.split_pair 3 first network rest;
      honest_actual (fuel-1) input_limit transcript_limit alg hostname anchors time capacity certificate
        key_limit signature_input_limit signature_limit signature more read decoders finished build output
        write write_index initial reception.next client server network.after x start hello own peer shared
        after middle history final_history rest last
    )
  | _ -> false_elim ()

let hello_stream_actual flight fuel alg hostname anchors time capacity certificate
  key_limit signature_input_limit signature_limit signature more read decoders finished build output
  write write_index initial before packet fragment seen suites client server origin x start hello own peer shared
  after history final_history steps last =
  let tail = Stream.wire_prefix flight alg server 4 in
  HelloPrefix.extract hello origin after history final_history (E.to_bytes before.Run.received)
    steps fuel last tail;
  E.bytes_inverse origin.CS.cs_wire_log.raw_sent;
  if fuel = 0 then ()
  else match steps with
  | first::network::rest ->
    Hello.head fuel more read packet fragment hello seen suites before origin after
      history final_history first network rest last tail;
    let reception = Hello.run fuel more read packet fragment seen suites before in
    assert (L.append [first;network] rest == first::network::rest)
      by (FStar.Tactics.trefl ());
    assert (HT.sent origin.cs_wire_log.raw_sent [first;network] == origin.cs_wire_log.raw_sent)
      by (FStar.Tactics.norm [delta_only [`%HT.sent]; iota; zeta]; FStar.Tactics.smt ());
    HT.sent_append origin.cs_wire_log.raw_sent [first;network] rest;
    HT.reads_single (E.to_bytes before.received) network;
    if reception.outcome = Run.Proceed then (
      HelloNative.derivation_entry hello origin network.after (HelloWire.packet hello);
      Seq.lemma_eq_intro (B.append origin.cs_wire_log.raw_sent B.empty) origin.cs_wire_log.raw_sent;
      Seq.lemma_eq_elim (B.append origin.cs_wire_log.raw_sent B.empty) origin.cs_wire_log.raw_sent;
      Seq.append_assoc origin.cs_wire_log.raw_received (HelloWire.packet hello) tail;
      let wire_initial = B.append origin.cs_wire_log.raw_received (HelloWire.packet hello) in
      Stream.journal_causal flight alg server wire_initial (E.to_bytes before.received) steps;
      Stream.causal_suffix flight alg server wire_initial 8 steps;
      Prefix.split_pair 3 first network rest;
      honest_stream_actual flight (fuel-1) alg hostname anchors time capacity certificate
        key_limit signature_input_limit signature_limit signature more read decoders finished build output
        write write_index initial reception.next client server network.after x start hello own peer shared
        after history final_history rest last
    )
  | _ -> false_elim ()
