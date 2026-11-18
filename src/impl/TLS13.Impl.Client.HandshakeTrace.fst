module TLS13.Impl.Client.HandshakeTrace

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module AT = TLS13.Impl.Client.ActionTrace
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module D = TLS13.Impl.Client.Drain
module NO = TLS13.Impl.Client.Driver.NetworkOutput
module CP = TLS13.Impl.Client.CanonicalProtocol
module BS = Common.BufferedStream
module RT = TLS13.Crypto.RandomTrace
module SZ = FStar.SizeT
module Seq = FStar.Seq
module LP = FStar.List.Tot.Properties

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

let rec capacity_append capacity left right =
  match left with
  | [] -> ()
  | _::rest -> capacity_append capacity rest right

let rec certificate_checks_append capacity left right =
  match left with
  | [] -> ()
  | _::rest -> certificate_checks_append capacity rest right

let single s = ()

let rec append before middle after history midway final_history left right =
  match left with
  | [] -> ()
  | s::rest ->
    append s.after middle after s.final_history midway final_history rest right;
    LP.append_length left right

let drained_network_sent (before after:CS.connection_state) (response:CT.client_buffer_response)
  (input old_network network old_application application:B.bytes)
  : Lemma
      (requires D.drained_network_bytes_end_to_end_correct
        before after response input old_network network old_application application)
      (ensures after.CS.cs_wire_log.CL.raw_sent == before.CS.cs_wire_log.CL.raw_sent)
  =
  let middle = D.drained_network_middle before after response input
    old_network network old_application application in
  NO.lemma_empty before middle response input old_network network old_application application;
  if CT.network_bytes_end_to_end_correct before middle response input
    old_network network old_application application then (
    DS.lemma_network_bytes_wire_lengths before middle response input
      old_network network old_application application;
    Seq.lemma_eq_intro (CT.response_network_out response.CT.response network) Seq.empty;
    Seq.lemma_eq_elim (CT.response_network_out response.CT.response network) Seq.empty;
    Seq.append_empty_r before.CS.cs_wire_log.CL.raw_sent)
  else CP.lemma_client_coalesced_head_wire_logs before middle response input
    old_network network old_application application;
  Seq.lemma_eq_elim middle.CS.cs_wire_log.CL.raw_sent before.CS.cs_wire_log.CL.raw_sent;
  D.lemma_drained_facts middle after;
  Seq.lemma_eq_elim after.CS.cs_wire_log.CL.raw_sent middle.CS.cs_wire_log.CL.raw_sent

let network_sent before after old_network network old_application application result =
  match result.BN.completed_drive_outcome with
  | BS.DriveExhausted -> ()
  | BS.DriveYield input _ _ _
  | BS.DriveReject input _ _ ->
    drained_network_sent before after input.DS.buffered_network_read.DS.network_read_buffer_resp
      (Ghost.reveal input.DS.buffered_network_read.DS.network_read_prefix)
      old_network network old_application application
  | _ -> assert False

let step_sent_complete s =
  match s.action with
  | Local result network application -> AT.sent_complete s.before s.after result network application
  | Drained ->
    D.lemma_drained_facts s.before s.after;
    Seq.lemma_eq_elim s.after.CS.cs_wire_log.CL.raw_sent s.before.CS.cs_wire_log.CL.raw_sent
  | Network old_network network old_application application result ->
    network_sent s.before s.after old_network network old_application application result

let rec sent_complete before after history final_history steps =
  match steps with
  | [] -> ()
  | s::rest ->
    step_sent_complete s;
    sent_complete s.after after s.final_history final_history rest

let rec sent_append initial left right =
  match left with
  | [] -> ()
  | s::rest -> sent_append (step_sent initial s.action) rest right

let rec partial_is_last prefix s suffix =
  match prefix with
  | [] -> ()
  | _::rest -> partial_is_last rest s suffix

let reads_single initial s = ()

let rec reads_append initial left right =
  match left with
  | [] -> ()
  | s::rest -> reads_append (step_received initial s.action) rest right
