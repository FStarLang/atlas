module TLS13.Impl.Server.HandshakeTrace

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CL = TLS13.ConnectionLog
module LT = TLS13.Impl.Server.LocalTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BS = Common.BufferedStream
module DN = TLS13.Impl.Server.Driver.Network
module NO = TLS13.Impl.Server.Driver.NetworkOutput
module Seq = FStar.Seq
module LP = FStar.List.Tot.Properties

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

let single identity secret s =
  LP.append_l_nil (step_draws s.action)

let rec append identity secret before middle after left right =
  match left with
  | [] -> ()
  | s::rest ->
    append identity secret s.after middle after rest right;
    LP.append_assoc (step_draws s.action) (draws rest) (draws right);
    LP.append_length left right

let network_sent before after old_network network old_application application result =
  match result.BN.completed_drive_outcome with
  | BS.DriveExhausted -> ()
  | BS.DriveYield read _ _ _
  | BS.DriveReject read _ _ ->
    let resp = read.BN.buffered_network_read.BN.network_read_buffer_resp in
    let input = Ghost.reveal read.BN.buffered_network_read.BN.network_read_prefix in
    NO.lemma_empty before after resp input network application;
    NO.lemma_zero_output resp.TLS13.Impl.Server.Types.response network;
    DN.lemma_server_network_wire_accounting before after resp input network application
      before.CS.cs_wire_log.CL.raw_received;
    Seq.append_empty_r before.CS.cs_wire_log.CL.raw_sent;
    Seq.lemma_eq_elim after.CS.cs_wire_log.CL.raw_sent before.CS.cs_wire_log.CL.raw_sent
  | _ -> ()

let step_sent_complete identity secret s =
  match s.action with
  | StartServer ->
    assert (s.after == CM.started_server_state s.before);
    assert (s.after.CS.cs_wire_log.CL.raw_sent == B.append s.before.CS.cs_wire_log.CL.raw_sent B.empty);
    Seq.lemma_eq_intro B.empty Seq.empty;
    Seq.lemma_eq_elim B.empty Seq.empty;
    Seq.append_empty_r s.before.CS.cs_wire_log.CL.raw_sent
  | Local _ steps -> LT.sent_complete identity secret s.before s.after steps
  | Flight _ _ output ->
    Seq.lemma_eq_elim s.after.CS.cs_wire_log.CL.raw_sent
      (step_sent s.before.CS.cs_wire_log.CL.raw_sent s.action)
  | Network old_network network old_application application result ->
    network_sent s.before s.after old_network network old_application application result
  | StoppedRefresh _ _ -> ()

let rec sent_complete identity secret before after steps =
  match steps with
  | [] -> ()
  | s::rest ->
    step_sent_complete identity secret s;
    sent_complete identity secret s.after after rest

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
