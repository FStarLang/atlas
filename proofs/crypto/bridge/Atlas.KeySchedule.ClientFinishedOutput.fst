module Atlas.KeySchedule.ClientFinishedOutput

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module K = TLS13.Keys
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module R = TLS13.Record.Spec
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module HT = TLS13.Impl.Client.HandshakeTrace
module CM = TLS13.Impl.ConnectionState.Model
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module Finished = Atlas.KeySchedule.ClientFinished
module Records = Atlas.KeySchedule.Records
module ID = FStar.IndefiniteDescription
module L = FStar.List.Tot
module Seq = FStar.Seq
module SP = FStar.Seq.Properties
module SZ = FStar.SizeT
module CPI = Common.ProtocolImplementation
module Prefix = Atlas.KeySchedule.ClientInstallationPrefix

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let concrete limit alg sequence =
  let table = F.tabulate2 limit 32
    (fun before traffic ->
      let key = E.to_bytes traffic in
      if B.length key = 32 then E.from_bytes (packet alg sequence (E.to_bytes before) key)
      else []) [] in
  let build (before:TLS.Types.bytes) (traffic:TLS.Secrets.secret) : TLS.Types.bytes =
    table before (E.unbits traffic) in
  let law (before:TLS.Types.bytes) (traffic:SSProve.Word.word 256)
    : Lemma
        (L.length before <= limit ==>
          build before traffic == E.from_bytes (packet alg sequence (E.to_bytes before) (E.decode traffic)))
    = () in
  FStar.Classical.forall_intro (fun before -> FStar.Classical.forall_intro (law before));
  build

private let length_58 (n:SZ.t{n == 58sz}) : Lemma (SZ.v n == 58) =
  assert_norm (SZ.v 58sz == 58)

let correspondence limit alg sequence build traffic step =
  let fin,raw = Finished.recorded step in
  assert (step.after.cs_wire_log.raw_sent == B.append step.before.cs_wire_log.raw_sent raw);
  let transcript = step.before.cs_model.model_handshake.hs_transcript in
  E.bytes_inverse transcript;
  E.decode_encode traffic;
  assert (CS.legal_handshake_message step.before.cs_model TLS13.ConnectionLog.Sent (M.Finished fin));
  (match step.before.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic with
   | None -> false_elim ()
   | Some material ->
     assert (TLS13.Handshake.Spec.verify_finished material.traffic_secret (C.sha256 transcript) fin));
  Seq.lemma_eq_elim fin (K.finished_verify_data traffic (C.sha256 transcript));
  Records.sealed_correspondence R.Handshake alg sequence traffic (M.Finished fin) raw;
  E.bytes_inverse raw;
  assert (build (E.from_bytes transcript) (E.encode traffic) == E.from_bytes raw);
  match step.HT.action with
  | HT.Local result network app ->
    Finished.executed step;
    length_58 result.ready_local_resp.network_out_len;
    let payload = ID.indefinite_description_ghost B.bytes
      (fun payload -> CT.local_event_end_to_end_correct step.before step.after result.ready_local_resp
        result.ready_local_action.next_local_kind payload network app) in
    DS.lemma_local_event_wire_lengths step.before step.after result.ready_local_resp
      result.ready_local_action.next_local_kind payload network app;
    assert (B.length step.after.cs_wire_log.raw_sent == B.length step.before.cs_wire_log.raw_sent + 58);
    assert (B.length raw == 58);
    Seq.lemma_eq_elim step.after.cs_wire_log.raw_sent
      (B.append step.before.cs_wire_log.raw_sent (CT.response_network_out result.ready_local_resp network));
    SP.lemma_append_inj step.before.cs_wire_log.raw_sent raw
      step.before.cs_wire_log.raw_sent (CT.response_network_out result.ready_local_resp network)
  | _ -> false_elim ()

private let drained_tail (initial:B.bytes) (tail:list HT.step)
  : Lemma
      (requires tail == [] \/ (exists (step:HT.step). tail == [step] /\ HT.Drained? step.action))
      (ensures HT.sent initial tail == initial /\ read_free tail)
  =
  match tail with
  | [] -> ()
  | _::rest -> (match rest with | [] -> () | _::_ -> false_elim ())

let rec read_free_history initial steps =
  match steps with
  | [] -> ()
  | first::rest -> read_free_history initial rest

let actual limit alg sequence build traffic write index fuel first after final_history tail last =
  Finished.workflow fuel first after final_history tail last;
  Finished.executed first;
  correspondence limit alg sequence build traffic first;
  let wire = build (E.from_bytes first.before.cs_model.model_handshake.hs_transcript) (E.encode traffic) in
  match first.HT.action with
  | HT.Local result network _ ->
    E.bytes_roundtrip wire;
    Records.write_correspondence wire network result.ready_local_resp.network_out_len result.ready_local_written;
    E.bytes_inverse first.before.cs_wire_log.raw_sent;
    E.bytes_inverse (B.append first.before.cs_wire_log.raw_sent (CPI.output_prefix network result.ready_local_written));
    drained_tail (B.append first.before.cs_wire_log.raw_sent
      (CPI.output_prefix network result.ready_local_written)) tail
  | _ -> false_elim ()

private let positive_tail (fuel:nat{fuel <> 0 /\ fuel <> 1}) : Lemma (0 < fuel-1) = ()

private let rec successful_complete (steps:list HT.step)
  : Lemma (requires HT.successful steps) (ensures HT.complete steps) (decreases steps) =
  match steps with | [] -> () | _::rest -> successful_complete rest

private let local_drained_read_free (first second:HT.step) (tail:list HT.step)
  : Lemma
      (requires HT.Local? first.action /\ HT.Drained? second.action /\ read_free tail)
      (ensures read_free (first::second::tail))
  = ()

let completed limit alg sequence build traffic write index fuel origin after history final_history steps last =
  Finished.application_workflow origin fuel last after history final_history steps;
  Prefix.application_extract origin fuel last after history final_history steps;
  Prefix.application_frame origin;
  E.bytes_inverse origin.cs_wire_log.raw_sent;
  if fuel = 0 then ()
  else match steps with
  | install::drained::remaining ->
    Finished.replay_local fuel after install (drained::remaining) last;
    Prefix.application_selected origin install;
    assert (HT.Drained? drained.action);
    Prefix.split_pair 0 install drained remaining;
    assert (L.splitAt 0 remaining == ([],remaining)) by (FStar.Tactics.trefl ());
    assert (L.splitAt 2 steps == ([install;drained],remaining));
    let front = [install;drained] in
    let middle = Prefix.application_state origin in
    successful_complete front;
    HT.sent_complete origin middle history history front;
    HT.sent_append origin.cs_wire_log.raw_sent front remaining;
    if fuel = 1 then (
      assert (L.length (install::drained::remaining) == 1 + (1 + L.length remaining))
        by (FStar.Tactics.trefl ());
      assert (remaining == []);
      local_drained_read_free install drained remaining;
      assert (last == DS.DriverWorkflowExhausted);
      assert ((completion 1 build write index (E.from_bytes origin.cs_wire_log.raw_sent)
        (E.from_bytes origin.cs_model.model_handshake.hs_transcript) (E.encode traffic)).status ==
          DS.DriverWorkflowExhausted) by (FStar.Tactics.trefl ());
      assert (HT.sent origin.cs_wire_log.raw_sent steps == origin.cs_wire_log.raw_sent)
    ) else (
      positive_tail fuel;
      match remaining with
      | [] -> false_elim ()
      | first::tail ->
        actual limit alg sequence build traffic write index (fuel-1) first after final_history tail last;
        local_drained_read_free install drained remaining)
  | _ -> false_elim ()
