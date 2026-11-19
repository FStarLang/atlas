module Atlas.KeySchedule.ClientHelloSendReplay

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module CM = TLS13.Impl.ConnectionState.Model
module HT = TLS13.Impl.Client.HandshakeTrace
module DS = TLS13.Impl.Client.Driver.State
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module CPI = Common.ProtocolImplementation
module Startup = Atlas.KeySchedule.ClientStartup
module Metadata = Atlas.KeySchedule.ClientHelloSampling
module Sampling = Atlas.KeySchedule.ClientStartupSampling
module Initial = Atlas.KeySchedule.ClientInitialPrefix
module Hello = Atlas.KeySchedule.ClientHelloPrefix
module Production = Atlas.KeySchedule.ClientHelloProduction
module Transport = Atlas.KeySchedule.ClientHelloTransport
module Replay = Atlas.KeySchedule.ClientHandshakeReplay
module Transcript = Atlas.KeySchedule.ClientHelloTranscript
module Prefix = Atlas.KeySchedule.ClientInstallationPrefix
module Output = Atlas.KeySchedule.ClientFinishedOutput
module Records = Atlas.KeySchedule.Records
module E = Atlas.KeySchedule.Encoding
module Seq = FStar.Seq
module SZ = FStar.SizeT
module L = FStar.List.Tot
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let ready config before draws capacity =
  Initial.initial config;
  Initial.selected_pending (CS.initial config) before draws capacity;
  Startup.selected_frame (CS.initial config) before draws;
  reveal_opaque (`%Startup.selected) Startup.selected;
  let start = ID.indefinite_description_ghost CS.handshake_start
    (fun start -> before == CM.started_handshake_state (CS.initial config) start /\
      CM.can_start_handshake (CS.initial config) start) in
  Seq.lemma_eq_elim start.start_server_name config.config_server_name

private let empty_append (bytes:B.bytes)
  : Lemma (B.append B.empty bytes == bytes)
  =
  Seq.lemma_eq_intro (B.append B.empty bytes) bytes;
  Seq.lemma_eq_elim (B.append B.empty bytes) bytes

private let sent_configuration (config:CS.connection_config) (before after:CS.connection_state)
  (draws:TLS13.Crypto.RandomTrace.trace) (start:CS.handshake_start{CM.valid_start start})
  : Lemma
      (requires Startup.selected (CS.initial config) before draws /\
        before.cs_model.model_handshake.hs_start == Some start /\
        after == CM.sent_client_hello_state before (CM.client_hello_of_start start) (Production.packet start))
      (ensures after.cs_model.model_config == config /\
        after.cs_model.model_handshake.hs_server_hello == None /\
        after.cs_model.model_handshake.hs_start == Some start /\
        start.start_cipher_suites == config.config_cipher_suites)
  =
  reveal_opaque (`%Startup.selected) Startup.selected;
  assert (CM.can_start_handshake (CS.initial config) start);
  assert (before == CM.started_handshake_state (CS.initial config) start);
  Production.state before after start

let actual config before after draws history final_history capacity fuel steps last wire write index =
  Initial.initial config;
  Initial.selected_pending (CS.initial config) before draws capacity;
  Startup.selected_frame (CS.initial config) before draws;
  Hello.extract capacity before after history final_history steps fuel last;
  ready config before draws capacity;
  E.bytes_inverse B.empty;
  if fuel = 0 then ()
  else match steps with
  | send::rest ->
    (match send.HT.action with
    | HT.Local action network application ->
      if action.ready_local_resp.status <> CT.StepOk then ()
      else (
        let start = Some?.v before.cs_model.model_handshake.hs_start in
        Production.written before send.after start action network application;
        E.bytes_inverse (Production.packet start);
        assert (wire == E.from_bytes (CT.response_network_out action.ready_local_resp network));
        Transport.prefix_written (E.to_bytes wire) network action.ready_local_resp.network_out_len action.ready_local_written;
        empty_append (CPI.output_prefix network action.ready_local_written);
        SZ.size_v_inj action.ready_local_written;
        SZ.size_v_inj action.ready_local_resp.network_out_len;
        let output = Records.observe_write wire (write index [] wire) in
        E.bytes_inverse (Seq.slice (E.to_bytes wire) 0 (write index [] wire));
        assert (output.complete == HT.write_complete send.action);
        if HT.write_complete send.action then (
          assert (output.sent == wire);
          assert (run fuel (Metadata.metadata_ready config) wire write index == Sent wire (fuel-1));
          sent_configuration config before send.after draws start;
          Replay.sent_actual config draws send capacity;
          Transcript.sent config draws send capacity;
          match rest with
          | drained::tail ->
            assert (HT.sent B.empty [send;drained] == HT.step_sent B.empty send.action)
              by (FStar.Tactics.norm [delta_only [`%HT.sent]; iota; zeta]; FStar.Tactics.smt ());
            assert (L.append [send;drained] tail == send::drained::tail) by (FStar.Tactics.trefl ());
            HT.sent_append B.empty [send;drained] tail;
            assert (Output.read_free [send;drained])
              by (FStar.Tactics.norm [delta_only [`%Output.read_free]; iota; zeta]; FStar.Tactics.smt ());
            Output.read_free_history B.empty [send;drained];
            HT.reads_append B.empty [send;drained] tail
          | [] -> false_elim ()
        ) else (
          assert (rest == []);
          assert (HT.sent B.empty steps == E.to_bytes output.sent);
          assert (run fuel (Metadata.metadata_ready config) wire write index ==
            Stopped output.sent DS.DriverWorkflowStepFailed)
        )
      )
    | _ -> false_elim ())
  | [] -> false_elim ()

let initial_actual config after history final_history capacity fuel steps last wire write index =
  Initial.initial config;
  Initial.extract capacity (CS.initial config) after history final_history steps fuel last;
  E.bytes_inverse B.empty;
  if fuel = 0 then None
  else match steps with
  | first::rest ->
    let startup = Sampling.actual first in
    let draws = ID.indefinite_description_ghost TLS13.Crypto.RandomTrace.trace
      (Startup.outcome (CS.initial config) after history final_history first rest fuel last) in
    FStar.List.Tot.Properties.append_injective history history draws startup.draws;
    (if startup.successful then (
      match rest with
      | drained::tail ->
        Prefix.split_pair 0 first drained tail;
        assert (L.splitAt 0 tail == ([],tail)) by (FStar.Tactics.trefl ());
        assert (L.splitAt 2 steps == ([first;drained],tail));
        assert (startup_tail (Some startup) steps == tail);
        actual config first.after after startup.draws first.final_history final_history
          capacity (fuel-1) tail last wire write index;
        let _ = Startup.actual first in
        assert (HT.sent B.empty [first;drained] == B.empty)
          by (FStar.Tactics.norm [delta_only [`%HT.sent]; iota; zeta]; FStar.Tactics.smt ());
        assert (L.append [first;drained] tail == first::drained::tail) by (FStar.Tactics.trefl ());
        HT.sent_append B.empty [first;drained] tail;
        assert (HT.Local? first.action /\ HT.Drained? drained.action);
        assert (Output.read_free [first;drained])
          by (FStar.Tactics.norm [delta_only [`%Output.read_free]; iota; zeta]; FStar.Tactics.smt ());
        Output.read_free_history B.empty [first;drained];
        HT.reads_append B.empty [first;drained] tail;
        assert (HT.received B.empty steps == HT.received B.empty (startup_tail (Some startup) steps))
      | [] -> false_elim ()
    ) else (
      let _ = Startup.actual first in
      assert (rest == []);
      assert (startup_tail (Some startup) steps == steps);
      assert (HT.received B.empty steps == HT.received B.empty (startup_tail (Some startup) steps))
    ));
    Some startup
  | [] -> false_elim ()
