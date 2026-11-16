module TLS13.Impl.Server.Driver.BufferedLocal

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module A = Pulse.Lib.Array
module Bounds = TLS13.Impl.ConnectionState.Bounds
module CS = TLS13.Spec.StateMachine
module CQ = TLS13.Impl.ConnectionState.Queries
module CR = TLS13.Impl.ConnectionState.Repr
module DS = TLS13.Impl.Server.Driver.State
module Interrupted = TLS13.Impl.Server.Driver.Interrupted
module LocalOutput = TLS13.Impl.Server.Driver.LocalOutput
module IM = TLS13.Impl.Messages
module LL = TLS13.Impl.Server.Driver.LocalLengths
module LR = TLS13.Impl.Server.Driver.LocalReady
module M = TLS13.Messages
module O = TLS13.Impl.ServerCredentials
module S = TLS13.Impl.Server
module Seq = FStar.Seq
module SS = TLS13.Impl.Server.Send
module ST = TLS13.Impl.Server.Types
module SZ = FStar.SizeT
module U8 = FStar.UInt8
module V = Pulse.Lib.Vec
module W = TLS13.Wire.Spec
module RT = TLS13.Crypto.RandomTrace
module GR = Pulse.Lib.GhostReference
module List = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module LT = TLS13.Impl.Server.LocalTrace
module CL = TLS13.ConnectionLog
module MR = Pulse.Lib.MonotonicGhostRef
module CPI = Common.ProtocolImplementation

let dispatch_draws
  (kind:ST.local_event_kind) (resp:ST.server_response) (draws:RT.trace)
  : Lemma
    (requires S.local_event_draws kind resp draws)
    (ensures bounded_draws 1
      (if resp.ST.status = ST.StepOk then LocalProcessed else LocalStepFailed)
      draws)
  =
  match kind with
  | ST.LocalSignCertificateVerify ->
    (match draws with | [] -> () | [_] -> () | _ -> ())
  | _ -> ()

let rec append_finished
  (first rest:RT.trace) (last:local_status)
  : Lemma
    (requires finished_draws LocalProcessed first /\ finished_draws last rest)
    (ensures finished_draws last (List.append first rest))
  =
  match first with
  | [] -> ()
  | event::tail ->
    if Some? event.RT.value then append_finished tail rest last
    else ()

ghost fn close_draws
  (#log:GR.ref RT.trace)
  (#history:RT.trace)
  (#draws:RT.trace)
  (fuel:nat)
  (last:local_status)
  requires GR.pts_to log (List.append history draws) **
           pure (bounded_draws fuel last draws)
  ensures traced_actions log history fuel last
{
  introduce exists* (suffix:RT.trace).
    GR.pts_to log (List.append history suffix) **
    pure (bounded_draws fuel last suffix)
    with draws;
  fold (traced_actions log history fuel last);
}

ghost fn forget_execution
  (#log:GR.ref RT.trace) (d:DS.buffered_driver) (fuel:nat) (last:local_status)
  requires traced_execution d log 'history 'before 'after 'identity 'secret fuel last
  ensures traced_actions log 'history fuel last
{
  unfold (traced_execution d log 'history 'before 'after 'identity 'secret fuel last);
  with steps. _;
  close_draws #log #'history #(LT.draws steps) fuel last;
}

ghost fn close_snapshot_execution
  (#log:GR.ref RT.trace) (d:DS.buffered_driver) (#history:RT.trace)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#steps:list LT.step)
  (fuel:nat) (last:local_status)
  requires GR.pts_to log (List.append history (LT.draws steps)) **
    MR.snapshot d.DS.buffered_driver_tcp_history
      (DS.server_driver_history 'received (LT.sent before.CS.cs_wire_log.CL.raw_sent steps)) **
    pure (execution before after identity secret fuel last steps)
  ensures traced_execution d log history before after identity secret fuel last
{
  introduce exists* (events:list LT.step).
    (exists* received.
    GR.pts_to log (List.append history (LT.draws events)) **
    MR.snapshot d.DS.buffered_driver_tcp_history
      (DS.server_driver_history received (LT.sent before.CS.cs_wire_log.CL.raw_sent events)) **
    pure (execution before after identity secret fuel last events))
    with steps;
  fold (traced_execution d log history before after identity secret fuel last);
}

ghost fn observe_execution
  (#log:GR.ref RT.trace) (d:DS.buffered_driver) (fuel:nat) (last:local_status)
  requires current_execution d log 'history 'before 'after 'certificate_chain 'identity 'secret
    'buffered 'buffered_len fuel last
  ensures traced_execution d log 'history 'before 'after 'identity 'secret fuel last **
    Interrupted.after_write (last <> LocalTransportFailed)
      d 'after 'certificate_chain 'identity 'buffered 'buffered_len
{
  unfold (current_execution d log 'history 'before 'after 'certificate_chain 'identity 'secret
    'buffered 'buffered_len fuel last);
  with steps. _;
  Interrupted.observe_sent d (last <> LocalTransportFailed);
  close_snapshot_execution #log d #'history #'before #'after #'identity #'secret #steps fuel last;
}

let append_execution (before middle after:CS.connection_state) (identity secret:B.bytes)
  (fuel1 fuel2:nat) (last:local_status) (left right:list LT.step)
  : Lemma
      (requires execution before middle identity secret fuel1 LocalProcessed left /\
        execution middle after identity secret fuel2 last right)
      (ensures execution before after identity secret (fuel1 + fuel2) last
        (List.append left right) /\
        LT.draws (List.append left right) == List.append (LT.draws left) (LT.draws right) /\
        LT.sent before.CS.cs_wire_log.CL.raw_sent (List.append left right) ==
          LT.sent middle.CS.cs_wire_log.CL.raw_sent right)
  =
  LP.append_length left right;
  LT.append identity secret before middle after left right;
  LT.sent_complete identity secret before middle left;
  LT.sent_append before.CS.cs_wire_log.CL.raw_sent left right;
  append_finished (LT.draws left) (LT.draws right) last;
  LP.append_length (LT.draws left) (LT.draws right)

ghost fn close_execution
  (#log:GR.ref RT.trace) (d:DS.buffered_driver) (#history:RT.trace)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#steps:list LT.step)
  (fuel:nat) (last:local_status)
  requires GR.pts_to log (List.append history (LT.draws steps)) **
    Interrupted.settled_indexed (last <> LocalTransportFailed)
      d after 'certificate_chain identity 'buffered 'buffered_len
      'model 'received 'committed
      (LT.sent before.CS.cs_wire_log.CL.raw_sent steps) **
    pure (execution before after identity secret fuel last steps)
  ensures current_execution_indexed d 'model 'received 'committed log history before after 'certificate_chain identity secret
    'buffered 'buffered_len fuel last
{
  introduce exists* (events:list LT.step).
    GR.pts_to log (List.append history (LT.draws events)) **
    Interrupted.settled_indexed (last <> LocalTransportFailed)
      d after 'certificate_chain identity 'buffered 'buffered_len
      'model 'received 'committed
      (LT.sent before.CS.cs_wire_log.CL.raw_sent events) **
    pure (execution before after identity secret fuel last events)
    with steps;
  fold (current_execution_indexed d 'model 'received 'committed log history before after 'certificate_chain identity secret
    'buffered 'buffered_len fuel last);
}

ghost fn close_empty_execution
  (#log:GR.ref RT.trace) (d:DS.buffered_driver)
  (#st:CS.connection_state) (#identity:B.bytes) (#secret:B.bytes)
  (fuel:nat)
  (last:local_status)
  requires GR.pts_to log 'history **
    DS.buffered_driver_indexed d st 'certificate_chain identity 'buffered 'buffered_len
      'model 'received 'committed 'sent **
    pure (last <> LocalTransportFailed /\ last <> LocalProcessed /\
      (last == LocalStepFailed ==> certificate_guard_failed st) /\
      (last == LocalUnsupported ==> unsupported st) /\
      (last == LocalNotReady /\ fuel > 0 ==>
        not (TLS13.Impl.Server.Schedule.local_available st)))
  ensures current_execution_indexed d 'model 'received 'committed log 'history st st 'certificate_chain identity secret
    'buffered 'buffered_len fuel last
{
  unfold (DS.buffered_driver_indexed d st 'certificate_chain identity 'buffered 'buffered_len
    'model 'received 'committed 'sent);
  Seq.lemma_eq_elim 'sent st.CS.cs_wire_log.CL.raw_sent;
  fold (DS.buffered_driver_indexed d st 'certificate_chain identity 'buffered 'buffered_len
    'model 'received 'committed 'sent);
  fold (Interrupted.settled_indexed true d st 'certificate_chain identity 'buffered 'buffered_len
    'model 'received 'committed 'sent);
  rewrite (Interrupted.settled_indexed true d st 'certificate_chain identity
    'buffered 'buffered_len 'model 'received 'committed 'sent)
    as (Interrupted.settled_indexed (last <> LocalTransportFailed)
      d st 'certificate_chain identity 'buffered 'buffered_len
      'model 'received 'committed
      (LT.sent st.CS.cs_wire_log.CL.raw_sent []));
  LP.append_l_nil (Ghost.reveal 'history);
  close_execution #log d #'history #st #st #identity #secret #[] fuel last;
}

ghost fn widen_execution
  (#log:GR.ref RT.trace) (d:DS.buffered_driver)
  (small:nat)
  (large:nat)
  (last:local_status)
  requires current_execution_indexed d 'model 'received 'committed log 'history 'before 'after 'certificate_chain 'identity 'secret
    'buffered 'buffered_len small last **
    pure (small <= large /\ last <> LocalProcessed /\
      (last == LocalNotReady ==> not (TLS13.Impl.Server.Schedule.local_available 'after)))
  ensures current_execution_indexed d 'model 'received 'committed log 'history 'before 'after 'certificate_chain 'identity 'secret
    'buffered 'buffered_len large last
{
  unfold (current_execution_indexed d 'model 'received 'committed log 'history 'before 'after 'certificate_chain 'identity 'secret
    'buffered 'buffered_len small last);
  with steps. _;
  close_execution #log d #'history #'before #'after #'identity #'secret #steps large last;
}

ghost fn record_dispatch
  (#log:GR.ref RT.trace) (d:DS.buffered_driver)
  (#network:B.bytes) (#application:B.bytes)
  (kind:ST.local_event_kind) (resp:ST.server_response) (written:SZ.t)
  requires S.traced_local_transition log 'history 'before 'after 'identity 'secret kind resp **
    Interrupted.settled_indexed (SZ.eq written resp.ST.network_out_len)
      d 'after 'certificate_chain 'identity 'buffered 'buffered_len
      'model 'received 'committed
      (B.append 'before.CS.cs_wire_log.CL.raw_sent (CPI.output_prefix network written)) **
    pure (ST.server_local_event_input_ready_with_credentials
      'before kind B.empty 'certificate_chain 'identity /\
      S.flight_send_result 'before kind (B.length network) resp /\
      (LT.flight_send kind ==> S.exact_flight_capacity 'before kind (B.length network)) /\
      TLS13.Impl.Server.Schedule.flight_gate 'before kind /\
      ST.server_local_event_end_to_end_correct
      'before 'after resp kind B.empty network application /\
      SZ.v written <= SZ.v resp.ST.network_out_len /\
      (resp.ST.status <> ST.StepOk ==> resp.ST.network_out_len == 0sz))
  ensures current_execution_indexed d 'model 'received 'committed log 'history 'before 'after 'certificate_chain 'identity 'secret
    'buffered 'buffered_len 1 (write_status resp written)
{
  unfold (S.traced_local_transition log 'history 'before 'after 'identity 'secret kind resp);
  with entropy. _;
  let step = {
    LT.before = Ghost.reveal 'before; LT.after = Ghost.reveal 'after;
    LT.kind = kind; LT.response = resp; LT.entropy = entropy;
    LT.network = network; LT.application = application; LT.written = written
  };
  LT.single 'identity 'secret step;
  dispatch_draws kind resp entropy;
  if not (SZ.eq written resp.ST.network_out_len) {
    assert (pure (resp.ST.status == ST.StepOk));
    append_finished entropy [] LocalTransportFailed;
    LP.append_l_nil entropy;
    ();
  };
  rewrite (Interrupted.settled_indexed (SZ.eq written resp.ST.network_out_len)
    d 'after 'certificate_chain 'identity 'buffered 'buffered_len
    'model 'received 'committed
    (B.append 'before.CS.cs_wire_log.CL.raw_sent (CPI.output_prefix network written)))
    as (Interrupted.settled_indexed (write_status resp written <> LocalTransportFailed)
      d 'after 'certificate_chain 'identity 'buffered 'buffered_len
      'model 'received 'committed
      (LT.sent 'before.CS.cs_wire_log.CL.raw_sent [step]));
  close_execution #log d #'history #'before #'after #'identity #'secret #[step] 1
    (write_status resp written);
}

inline_for_extraction
fn classify_write (#log:GR.ref RT.trace) (d:DS.buffered_driver) (result:BN.local_write_result)
  requires
    current_execution_indexed d 'model 'received 'committed log 'history 'before 'after 'certificate_chain 'credential_identity
      (O.private_material d.DS.buffered_driver_credentials) 'buffered 'buffered_len 1
      (write_status result.BN.local_write_resp result.BN.local_write_written) **
    pure (
      SZ.v result.BN.local_write_written <= SZ.v result.BN.local_write_resp.ST.network_out_len /\
      (result.BN.local_write_resp.ST.status <> ST.StepOk ==>
       result.BN.local_write_resp.ST.network_out_len == 0sz))
  returns status:local_status
  ensures
    current_execution_indexed d 'model 'received 'committed log 'history 'before 'after 'certificate_chain 'credential_identity
      (O.private_material d.DS.buffered_driver_credentials) 'buffered 'buffered_len 1 status **
    pure (status == write_status result.BN.local_write_resp result.BN.local_write_written)
{
  let status = write_status result.BN.local_write_resp result.BN.local_write_written;
  rewrite (current_execution_indexed d 'model 'received 'committed log 'history 'before 'after 'certificate_chain 'credential_identity
    (O.private_material d.DS.buffered_driver_credentials) 'buffered 'buffered_len 1
    (write_status result.BN.local_write_resp result.BN.local_write_written))
    as (current_execution_indexed d 'model 'received 'committed log 'history 'before 'after 'certificate_chain 'credential_identity
      (O.private_material d.DS.buffered_driver_credentials) 'buffered 'buffered_len 1 status);
  status
}

#push-options "--z3rlimit 10"
fn certificate_chain_length
  (d:DS.buffered_driver)
  requires
    DS.buffered_driver_indexed
      d
      'st0
      'certificate_chain
      'credential_identity
      'buffered
      'buffered_len 'model 'received 'committed 'sent
  returns result:option SZ.t
  ensures
    DS.buffered_driver_indexed
      d
      'st0
      'certificate_chain
      'credential_identity
      'buffered
      'buffered_len 'model 'received 'committed 'sent **
    pure (
      match result with
      | Some written ->
        SZ.v written == B.length (Ghost.reveal 'certificate_chain)
      | None -> B.length (Ghost.reveal 'certificate_chain) > 32768)
{
  unfold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len 'model 'received 'committed 'sent);
  assert_norm (IM.max_certificate_chain_bytes == 32768);
  let chain_bytes = V.alloc 0uy 32768sz;
  with old_chain_bytes. assert (V.pts_to chain_bytes old_chain_bytes);
  assert (pure (V.is_full_vec chain_bytes));
  assert (pure (B.length old_chain_bytes == 32768));
  V.to_array_pts_to chain_bytes;
  let copy_result =
    O.copy_server_certificate_chain
      d.buffered_driver_credentials
      (V.vec_to_array chain_bytes)
      32768sz;
  V.to_vec_pts_to chain_bytes;
  V.free chain_bytes;
  fold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len 'model 'received 'committed 'sent);
  copy_result
}

#pop-options
fn process_empty_local_event_exact_once
  (#log:GR.ref RT.trace)
  (d:DS.buffered_driver)
  (kind:ST.local_event_kind)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (exact_network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    GR.pts_to log 'history **
    DS.buffered_driver_indexed
      d
      'st0
      'certificate_chain
      'credential_identity
      'buffered
      'buffered_len 'model 'received 'committed 'sent **
    pts_to empty_payload 'empty_payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'empty_payload_bytes == 0 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      SZ.v exact_network_out_len <= SZ.v network_out_len /\
      S.exact_flight_capacity 'st0 kind (SZ.v exact_network_out_len) /\
      TLS13.Impl.Server.Schedule.flight_gate 'st0 kind /\
      BN.local_event_ready
        'st0
        kind
        (Ghost.reveal 'empty_payload_bytes)
        (Ghost.reveal 'certificate_chain)
        (Ghost.reveal 'credential_identity))
  returns status:local_status
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      current_execution_indexed d 'model 'received 'committed log 'history 'st0 st1 'certificate_chain 'credential_identity
        (O.private_material d.DS.buffered_driver_credentials) 'buffered 'buffered_len 1 status **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        status <> LocalNotReady /\ status <> LocalUnsupported /\
        st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
          'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection)
{
  Seq.lemma_eq_intro 'empty_payload_bytes B.empty;
  A.pts_to_len network_out;
  A.to_mask network_out;
  with network_out_mask.
    assert (A.pts_to_mask
      network_out #1.0R network_out_mask (fun _ -> True));
  assert (pure (Seq.length network_out_mask == SZ.v network_out_len));
  assert (pure (forall (i:nat). i < Seq.length network_out_mask ==>
    Some? (Seq.index network_out_mask i)));
  let exact_network_out =
    A.sub
      network_out
      #1.0R
      #(fun _ -> True)
      0sz
      (SZ.v exact_network_out_len);
  with exact_network_out_mask.
    assert (A.pts_to_mask
      exact_network_out #1.0R exact_network_out_mask (fun _ -> True));
  assert (pure (forall (i:nat). i < Seq.length exact_network_out_mask ==>
    Some? (Seq.index exact_network_out_mask i)));
  A.from_mask exact_network_out;
  with old_exact_network_out.
    assert (pts_to exact_network_out old_exact_network_out);
  assert (pure (
    B.length old_exact_network_out == SZ.v exact_network_out_len));
  let result =
    BN.process_local_event_indexed #log #'model #'received #'committed #'sent
      d
      kind
      empty_payload
      0sz
      exact_network_out
      exact_network_out_len
      app_out
      app_out_len;
  with st1 exact_network_out_bytes app_out_bytes.
    assert (
      Interrupted.settled_indexed
        (SZ.eq result.BN.local_write_written result.BN.local_write_resp.ST.network_out_len)
        d st1 'certificate_chain 'credential_identity
        'buffered 'buffered_len
        'model 'received 'committed
        (B.append 'st0.CS.cs_wire_log.CL.raw_sent
          (CPI.output_prefix exact_network_out_bytes result.BN.local_write_written)) **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to exact_network_out exact_network_out_bytes **
      pts_to app_out app_out_bytes);
  LocalOutput.lemma_failed_empty 'st0 st1 result.BN.local_write_resp
    kind B.empty exact_network_out_bytes app_out_bytes;
  record_dispatch #log d #exact_network_out_bytes #app_out_bytes kind
    result.BN.local_write_resp result.BN.local_write_written;
  A.to_mask exact_network_out;
  with exact_network_out_mask_after.
    assert (A.pts_to_mask
      exact_network_out
      #1.0R
      exact_network_out_mask_after
      (fun _ -> True));
  assert (pure (
    forall (i:nat). i < Seq.length exact_network_out_mask_after ==>
      Some? (Seq.index exact_network_out_mask_after i)));
  rewrite
    (A.pts_to_mask
      exact_network_out
      #1.0R
      exact_network_out_mask_after
      (fun _ -> True))
    as
    (A.pts_to_mask
      (A.gsub network_out 0 (SZ.v exact_network_out_len))
      #1.0R
      exact_network_out_mask_after
      (fun _ -> True));
  A.return_sub
    network_out
    #1.0R
    #network_out_mask
    #exact_network_out_mask_after
    #(fun k ->
      True /\ ~(0 <= k /\ k < SZ.v exact_network_out_len))
    #(fun _ -> True)
    #0
    #(SZ.v exact_network_out_len);
  with network_out_joined_mask.
    assert (A.pts_to_mask
      network_out
      #1.0R
      network_out_joined_mask
      (fun k ->
        (True /\ ~(0 <= k /\ k < SZ.v exact_network_out_len)) \/
        (0 <= k /\ k < SZ.v exact_network_out_len /\ True)));
  assert (pure (
    forall (i:nat). i < Seq.length network_out_joined_mask ==>
      Some? (Seq.index network_out_joined_mask i)));
  A.from_mask network_out;
  with network_out_bytes.
    assert (pts_to network_out network_out_bytes);
  assert (pure (B.length network_out_bytes == SZ.v network_out_len));
  classify_write #log d result
}

fn process_empty_local_event_once
  (#log:GR.ref RT.trace)
  (d:DS.buffered_driver)
  (kind:ST.local_event_kind)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    GR.pts_to log 'history **
    DS.buffered_driver_indexed
      d
      'st0
      'certificate_chain
      'credential_identity
      'buffered
      'buffered_len 'model 'received 'committed 'sent **
    pts_to empty_payload 'empty_payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'empty_payload_bytes == 0 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      not (LT.flight_send kind) /\
      TLS13.Impl.Server.Schedule.flight_gate 'st0 kind /\
      BN.local_event_ready
        'st0
        kind
        (Ghost.reveal 'empty_payload_bytes)
        (Ghost.reveal 'certificate_chain)
        (Ghost.reveal 'credential_identity))
  returns status:local_status
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      current_execution_indexed d 'model 'received 'committed log 'history 'st0 st1 'certificate_chain 'credential_identity
        (O.private_material d.DS.buffered_driver_credentials) 'buffered 'buffered_len 1 status **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        status <> LocalNotReady /\ status <> LocalUnsupported /\
        st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
          'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection)
{
  Seq.lemma_eq_intro 'empty_payload_bytes B.empty;
  let result =
    BN.process_local_event_indexed #log #'model #'received #'committed #'sent
      d
      kind
      empty_payload
      0sz
      network_out
      network_out_len
      app_out
      app_out_len;
  with st1 network_out_bytes app_out_bytes.
    assert (
      Interrupted.settled_indexed
        (SZ.eq result.BN.local_write_written result.BN.local_write_resp.ST.network_out_len)
        d st1 'certificate_chain 'credential_identity 'buffered 'buffered_len
        'model 'received 'committed
        (B.append 'st0.CS.cs_wire_log.CL.raw_sent
          (CPI.output_prefix network_out_bytes result.BN.local_write_written)) **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes);
  LocalOutput.lemma_failed_empty 'st0 st1 result.BN.local_write_resp
    kind B.empty network_out_bytes app_out_bytes;
  record_dispatch #log d #network_out_bytes #app_out_bytes kind
    result.BN.local_write_resp result.BN.local_write_written;
  classify_write #log d result
}

fn process_ready_empty_local_action_once_indexed
  (#log:GR.ref RT.trace)
  (d:DS.buffered_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    GR.pts_to log 'history **
    DS.buffered_driver_indexed
      d
      'st0
      'certificate_chain
      'credential_identity
      'buffered
      'buffered_len 'model 'received 'committed 'sent **
    pts_to empty_payload 'empty_payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'empty_payload_bytes == 0 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      16645 <= SZ.v network_out_len)
  returns status:local_status
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      current_execution_indexed d 'model 'received 'committed log 'history 'st0 st1 'certificate_chain 'credential_identity
        (O.private_material d.DS.buffered_driver_credentials) 'buffered 'buffered_len 1 status **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        (status == LocalNotReady ==>
          not (TLS13.Impl.Server.Schedule.local_available 'st0) /\
          not (TLS13.Impl.Server.Schedule.local_available st1)) /\
        (status == LocalUnsupported ==> unsupported 'st0) /\
        st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
          'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection)
{
  assert (pure (Seq.equal
    (Ghost.reveal 'empty_payload_bytes)
    B.empty));
  Seq.lemma_eq_elim
    (Ghost.reveal 'empty_payload_bytes)
    B.empty;
  unfold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len 'model 'received 'committed 'sent);
  assert (pure (ST.server_state_correct 'st0));
  let action = S.next_local_action d.buffered_driver_server;
  assert (pure (ST.next_local_action_sound 'st0 action));
  fold (DS.buffered_driver_indexed
    d 'st0 'certificate_chain 'credential_identity
    'buffered 'buffered_len 'model 'received 'committed 'sent);
  if action.ST.next_local_ready {
    assert (pure (action.ST.next_local_ready == true));
    LR.lemma_internal_action_ready_with_credentials
      'st0
      action
      (Ghost.reveal 'certificate_chain)
      (Ghost.reveal 'credential_identity);
    match action.ST.next_local_kind {
      ST.LocalInstallServerHandshakeTrafficKeys -> {
        assert (pure (BN.local_event_ready
          'st0
          action.ST.next_local_kind
          B.empty
          (Ghost.reveal 'certificate_chain)
          (Ghost.reveal 'credential_identity)));
        process_empty_local_event_once #log
          d
          action.ST.next_local_kind
          empty_payload
          network_out
          network_out_len
          app_out
          app_out_len
      }
      ST.LocalInstallClientHandshakeTrafficKeys -> {
        assert (pure (BN.local_event_ready
          'st0
          action.ST.next_local_kind
          B.empty
          (Ghost.reveal 'certificate_chain)
          (Ghost.reveal 'credential_identity)));
        process_empty_local_event_once #log
          d
          action.ST.next_local_kind
          empty_payload
          network_out
          network_out_len
          app_out
          app_out_len
      }
      ST.LocalInstallServerApplicationTrafficKeys -> {
        assert (pure (BN.local_event_ready
          'st0
          action.ST.next_local_kind
          B.empty
          (Ghost.reveal 'certificate_chain)
          (Ghost.reveal 'credential_identity)));
        process_empty_local_event_once #log
          d
          action.ST.next_local_kind
          empty_payload
          network_out
          network_out_len
          app_out
          app_out_len
      }
      ST.LocalInstallClientApplicationTrafficKeys -> {
        assert (pure (BN.local_event_ready
          'st0
          action.ST.next_local_kind
          B.empty
          (Ghost.reveal 'certificate_chain)
          (Ghost.reveal 'credential_identity)));
        process_empty_local_event_once #log
          d
          action.ST.next_local_kind
          empty_payload
          network_out
          network_out_len
          app_out
          app_out_len
      }
      ST.LocalSendEncryptedExtensions -> {
        assert (pure (BN.local_event_ready
          'st0
          action.ST.next_local_kind
          B.empty
          (Ghost.reveal 'certificate_chain)
          (Ghost.reveal 'credential_identity)));
        process_empty_local_event_exact_once #log
          d
          action.ST.next_local_kind
          empty_payload
          network_out
          network_out_len
          28sz
          app_out
          app_out_len
      }
      ST.LocalSendServerFinished -> {
        assert (pure (BN.local_event_ready
          'st0
          action.ST.next_local_kind
          B.empty
          (Ghost.reveal 'certificate_chain)
          (Ghost.reveal 'credential_identity)));
        process_empty_local_event_exact_once #log
          d
          action.ST.next_local_kind
          empty_payload
          network_out
          network_out_len
          58sz
          app_out
          app_out_len
      }
      ST.LocalSendCertificate -> {
        assert (pure (ST.server_local_event_input_ready
          'st0 action.ST.next_local_kind B.empty));
        ST.server_local_event_input_ready_with_state_credentials
          'st0
          action.ST.next_local_kind
          B.empty
          (Ghost.reveal 'certificate_chain)
          (Ghost.reveal 'credential_identity);
        assert (pure (B.length (Ghost.reveal 'certificate_chain) <=
          Bounds.max_server_certificate_chain_len));
        let chain_len = certificate_chain_length d;
        match chain_len {
          Some written -> {
          let nonempty = SZ.gt written 0sz;
          if nonempty {
          assert (pure (1 <= B.length (Ghost.reveal 'certificate_chain)));
          SS.lemma_mk_cert_witness_bytesize
            (Ghost.reveal 'certificate_chain);
          assert (pure (BN.local_event_ready
            'st0
            action.ST.next_local_kind
            B.empty
            (Ghost.reveal 'certificate_chain)
            (Ghost.reveal 'credential_identity)));
          assert (pure (SZ.v written <= Bounds.max_server_certificate_chain_len));
          LL.lemma_certificate_fragment_length_fits written;
          let fragment_len = SZ.add written 13sz;
          LL.lemma_size_add_value written 13sz;
          LL.lemma_certificate_network_length_fits written fragment_len;
          let exact_network_out_len = SZ.add fragment_len 22sz;
          LL.lemma_size_add_value fragment_len 22sz;
          process_empty_local_event_exact_once #log
            d
            action.ST.next_local_kind
            empty_payload
            network_out
            network_out_len
            exact_network_out_len
            app_out
            app_out_len
          } else {
            close_empty_execution #log d #'st0 #'credential_identity
              #(O.private_material d.DS.buffered_driver_credentials) 1 LocalStepFailed;
            LocalStepFailed
          }
          }
          None -> {
            close_empty_execution #log d #'st0 #'credential_identity
              #(O.private_material d.DS.buffered_driver_credentials) 1 LocalStepFailed;
            LocalStepFailed
          }
        }
      }
      ST.LocalSignCertificateVerify -> {
        LR.lemma_sign_certificate_verify_ready
          'st0
          action
          (Ghost.reveal 'certificate_chain)
          (Ghost.reveal 'credential_identity);
        assert (pure (BN.local_event_ready
          'st0
          action.ST.next_local_kind
          B.empty
          (Ghost.reveal 'certificate_chain)
          (Ghost.reveal 'credential_identity)));
        process_empty_local_event_once #log
          d
          action.ST.next_local_kind
          empty_payload
          network_out
          network_out_len
          app_out
          app_out_len
      }
      ST.LocalSendCertificateVerify -> {
        assert (pure (ST.server_local_event_input_ready
          'st0 action.ST.next_local_kind B.empty));
        LR.lemma_send_certificate_verify_transcript_bound 'st0;
        assert (pure (Some?
          'st0.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify));
        SS.lemma_serialize_handshake_certificate_verify_len
          (Some?.v
            'st0.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify);
        assert (pure (BN.local_event_ready
          'st0
          action.ST.next_local_kind
          B.empty
          (Ghost.reveal 'certificate_chain)
          (Ghost.reveal 'credential_identity)));
        unfold (DS.buffered_driver_indexed
          d 'st0 'certificate_chain 'credential_identity
          'buffered 'buffered_len 'model 'received 'committed 'sent);
        rewrite
          (S.connection_exactly d.buffered_driver_server 'st0)
          as
          (CR.connection_exactly d.buffered_driver_server 'st0);
        let snapshot =
          CQ.get_certificate_verify_signature_snapshot
            d.buffered_driver_server;
        rewrite
          (CR.connection_exactly d.buffered_driver_server 'st0)
          as
          (S.connection_exactly d.buffered_driver_server 'st0);
        fold (DS.buffered_driver_indexed
          d 'st0 'certificate_chain 'credential_identity
          'buffered 'buffered_len 'model 'received 'committed 'sent);
        assert (pure (SZ.v snapshot.CR.cv_signature_len <=
          IM.max_signature_len));
        assert_norm (IM.max_signature_len == 4096);
        LL.lemma_certificate_verify_fragment_length_fits
          snapshot.CR.cv_signature_len;
        let fragment_len =
          SZ.add snapshot.CR.cv_signature_len 8sz;
        LL.lemma_size_add_value snapshot.CR.cv_signature_len 8sz;
        LL.lemma_certificate_verify_network_length_fits
          snapshot.CR.cv_signature_len
          fragment_len;
        let exact_network_out_len = SZ.add fragment_len 22sz;
        LL.lemma_size_add_value fragment_len 22sz;
        process_empty_local_event_exact_once #log
          d
          action.ST.next_local_kind
          empty_payload
          network_out
          network_out_len
          exact_network_out_len
          app_out
          app_out_len
      }
      ST.LocalVerifyClientFinished -> {
        assert (pure (ST.server_local_event_input_ready
          'st0 action.ST.next_local_kind B.empty));
        LR.lemma_can_verify_client_finished 'st0;
        assert (pure (BN.local_event_ready
          'st0
          action.ST.next_local_kind
          B.empty
          (Ghost.reveal 'certificate_chain)
          (Ghost.reveal 'credential_identity)));
        process_empty_local_event_once #log
          d
          action.ST.next_local_kind
          empty_payload
          network_out
          network_out_len
          app_out
          app_out_len
      }
      _ -> {
        close_empty_execution #log d #'st0 #'credential_identity
          #(O.private_material d.DS.buffered_driver_credentials) 1 LocalUnsupported;
        LocalUnsupported
      }
    }
  } else {
    close_empty_execution #log d #'st0 #'credential_identity
      #(O.private_material d.DS.buffered_driver_credentials) 1 LocalNotReady;
    LocalNotReady
  }
}

fn rec drain_ready_empty_local_actions_indexed
  (#log:GR.ref RT.trace)
  (d:DS.buffered_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  (fuel:SZ.t)
  requires
    GR.pts_to log 'history **
    DS.buffered_driver_indexed
      d
      'st0
      'certificate_chain
      'credential_identity
      'buffered
      'buffered_len 'model 'received 'committed 'sent **
    pts_to empty_payload 'empty_payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'empty_payload_bytes == 0 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      16645 <= SZ.v network_out_len)
  returns result:drain_result
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      current_execution_indexed d 'model 'received 'committed log 'history 'st0 st1 'certificate_chain 'credential_identity
        (O.private_material d.DS.buffered_driver_credentials)
        'buffered 'buffered_len (SZ.v fuel) result.drain_last **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
          'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection)
  decreases (SZ.v fuel)
{
  if (fuel = 0sz) {
    close_empty_execution #log d #'st0 #'credential_identity
      #(O.private_material d.DS.buffered_driver_credentials) (SZ.v fuel) LocalNotReady;
    ({
      drain_last = LocalNotReady;
      drain_exhausted = true;
    })
  } else {
    assert (pure (0 < SZ.v fuel));
    let status =
      process_ready_empty_local_action_once_indexed #log
        d
        empty_payload
        network_out
        network_out_len
        app_out
        app_out_len;
    match status {
      LocalProcessed -> {
        with st1 network_out_bytes app_out_bytes.
          assert (
            current_execution_indexed d 'model 'received 'committed log 'history 'st0 st1 'certificate_chain 'credential_identity
              (O.private_material d.DS.buffered_driver_credentials)
              'buffered 'buffered_len 1 LocalProcessed **
            pts_to empty_payload 'empty_payload_bytes **
            pts_to network_out network_out_bytes **
            pts_to app_out app_out_bytes);
        unfold (current_execution_indexed d 'model 'received 'committed log 'history 'st0 st1 'certificate_chain 'credential_identity
          (O.private_material d.DS.buffered_driver_credentials)
          'buffered 'buffered_len 1 LocalProcessed);
        with first. _;
        unfold (Interrupted.settled_indexed true d st1 'certificate_chain 'credential_identity
          'buffered 'buffered_len 'model 'received 'committed
          (LT.sent 'st0.CS.cs_wire_log.CL.raw_sent first));
        let next_fuel = SZ.sub fuel 1sz;
        assert (pure (SZ.v next_fuel < SZ.v fuel));
        let result = drain_ready_empty_local_actions_indexed #log
          d
          empty_payload
          network_out
          network_out_len
          app_out
          app_out_len
          next_fuel;
        with st2 network_out_bytes2 app_out_bytes2. _;
        unfold (current_execution_indexed d 'model 'received 'committed log (List.append 'history (LT.draws first))
          st1 st2 'certificate_chain 'credential_identity (O.private_material d.DS.buffered_driver_credentials)
          'buffered 'buffered_len (SZ.v next_fuel) result.drain_last);
        with rest. _;
        append_execution 'st0 st1 st2 'credential_identity
          (O.private_material d.DS.buffered_driver_credentials)
          1 (SZ.v next_fuel) result.drain_last first rest;
        rewrite (Interrupted.settled_indexed (result.drain_last <> LocalTransportFailed)
          d st2 'certificate_chain 'credential_identity 'buffered 'buffered_len
          'model 'received 'committed
          (LT.sent st1.CS.cs_wire_log.CL.raw_sent rest))
          as (Interrupted.settled_indexed (result.drain_last <> LocalTransportFailed)
            d st2 'certificate_chain 'credential_identity 'buffered 'buffered_len
            'model 'received 'committed
            (LT.sent 'st0.CS.cs_wire_log.CL.raw_sent (List.append first rest)));
        LP.append_assoc (Ghost.reveal 'history) (LT.draws first) (LT.draws rest);
        rewrite (GR.pts_to log
          (List.append (List.append 'history (LT.draws first)) (LT.draws rest)))
          as (GR.pts_to log (List.append 'history (LT.draws (List.append first rest))));
        close_execution #log d #'history #'st0 #st2 #'credential_identity
          #(O.private_material d.DS.buffered_driver_credentials) #(List.append first rest)
          (SZ.v fuel) result.drain_last;
        result
      }
      LocalStepFailed -> {
        widen_execution #log d 1 (SZ.v fuel) LocalStepFailed;
        ({
          drain_last = LocalStepFailed;
          drain_exhausted = false;
        })
      }
      LocalNotReady -> {
        widen_execution #log d 1 (SZ.v fuel) LocalNotReady;
        ({
          drain_last = LocalNotReady;
          drain_exhausted = false;
        })
      }
      LocalUnsupported -> {
        widen_execution #log d 1 (SZ.v fuel) LocalUnsupported;
        ({
          drain_last = LocalUnsupported;
          drain_exhausted = false;
        })
      }
      LocalTransportFailed -> {
        widen_execution #log d 1 (SZ.v fuel) LocalTransportFailed;
        ({
          drain_last = LocalTransportFailed;
          drain_exhausted = false;
        })
      }
    }
  }
}

ghost fn forget_input_indices
  (#log:GR.ref RT.trace) (d:DS.buffered_driver) (fuel:nat) (last:local_status)
  requires current_execution_indexed d 'model 'received 'committed
    log 'history 'before 'after 'certificate_chain 'identity 'secret
    'buffered 'buffered_len fuel last
  ensures current_execution d log 'history 'before 'after 'certificate_chain 'identity 'secret
    'buffered 'buffered_len fuel last
{
  unfold (current_execution_indexed d 'model 'received 'committed
    log 'history 'before 'after 'certificate_chain 'identity 'secret
    'buffered 'buffered_len fuel last);
  with steps. _;
  Interrupted.package_write_sent d (last <> LocalTransportFailed);
  fold (current_execution d log 'history 'before 'after 'certificate_chain 'identity 'secret
    'buffered 'buffered_len fuel last)
}

fn process_ready_empty_local_action_once_traced
  (#log:GR.ref RT.trace)
  (d:DS.buffered_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    GR.pts_to log 'history **
    DS.buffered_driver_exactly
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len **
    pts_to empty_payload 'empty_payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'empty_payload_bytes == 0 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      16645 <= SZ.v network_out_len)
  returns status:local_status
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      current_execution d log 'history 'st0 st1 'certificate_chain 'credential_identity
        (O.private_material d.DS.buffered_driver_credentials) 'buffered 'buffered_len 1 status **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        (status == LocalNotReady ==>
          not (TLS13.Impl.Server.Schedule.local_available 'st0) /\
          not (TLS13.Impl.Server.Schedule.local_available st1)) /\
        st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
          'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection)
{
  unfold (DS.buffered_driver_exactly
    d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len);
  with model received committed sent. _;
  let status = process_ready_empty_local_action_once_indexed #log
    d empty_payload network_out network_out_len app_out app_out_len;
  with st1 network_out_bytes app_out_bytes. _;
  forget_input_indices #log d 1 status;
  status
}

fn drain_ready_empty_local_actions_traced
  (#log:GR.ref RT.trace)
  (d:DS.buffered_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  (fuel:SZ.t)
  requires
    GR.pts_to log 'history **
    DS.buffered_driver_exactly
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len **
    pts_to empty_payload 'empty_payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'empty_payload_bytes == 0 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      16645 <= SZ.v network_out_len)
  returns result:drain_result
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      current_execution d log 'history 'st0 st1 'certificate_chain 'credential_identity
        (O.private_material d.DS.buffered_driver_credentials)
        'buffered 'buffered_len (SZ.v fuel) result.drain_last **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        st1.CS.cs_model.CS.model_handshake.CS.hs_server_selection ==
          'st0.CS.cs_model.CS.model_handshake.CS.hs_server_selection)
{
  unfold (DS.buffered_driver_exactly
    d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len);
  with model received committed sent. _;
  let result = drain_ready_empty_local_actions_indexed #log
    d empty_payload network_out network_out_len app_out app_out_len fuel;
  with st1 network_out_bytes app_out_bytes. _;
  forget_input_indices #log d (SZ.v fuel) result.drain_last;
  result
}

fn process_ready_empty_local_action_once
  (d:DS.buffered_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    DS.buffered_driver_exactly
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len **
    pts_to empty_payload 'empty_payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'empty_payload_bytes == 0 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      16645 <= SZ.v network_out_len)
  returns status:local_status
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      Interrupted.after_write (status <> LocalTransportFailed)
        d st1 'certificate_chain 'credential_identity 'buffered 'buffered_len **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len)
{
  let log = GR.alloc #RT.trace [];
  let status = process_ready_empty_local_action_once_traced #log
    d empty_payload network_out network_out_len app_out app_out_len;
  observe_execution #log d 1 status;
  forget_execution #log d 1 status;
  with st1 network_out_bytes app_out_bytes.
    assert (
      Interrupted.after_write (status <> LocalTransportFailed)
        d st1 'certificate_chain 'credential_identity 'buffered 'buffered_len **
      traced_actions log [] 1 status **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes);
  unfold (traced_actions log [] 1 status);
  with draws. assert (GR.pts_to log (List.append [] draws));
  GR.free log;
  status
}

fn drain_ready_empty_local_actions
  (d:DS.buffered_driver)
  (empty_payload:array U8.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  (fuel:SZ.t)
  requires
    DS.buffered_driver_exactly
      d 'st0 'certificate_chain 'credential_identity 'buffered 'buffered_len **
    pts_to empty_payload 'empty_payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'empty_payload_bytes == 0 /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      16645 <= SZ.v network_out_len)
  returns result:drain_result
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      Interrupted.after_write (result.drain_last <> LocalTransportFailed)
        d st1 'certificate_chain 'credential_identity 'buffered 'buffered_len **
      pts_to empty_payload 'empty_payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len)
{
  let log = GR.alloc #RT.trace [];
  let result = drain_ready_empty_local_actions_traced #log
    d empty_payload network_out network_out_len app_out app_out_len fuel;
  observe_execution #log d (SZ.v fuel) result.drain_last;
  forget_execution #log d (SZ.v fuel) result.drain_last;
  with st1 network_out_bytes app_out_bytes.
    assert (
      Interrupted.after_write (result.drain_last <> LocalTransportFailed)
        d st1 'certificate_chain 'credential_identity 'buffered 'buffered_len **
      traced_actions log [] (SZ.v fuel) result.drain_last **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes);
  unfold (traced_actions log [] (SZ.v fuel) result.drain_last);
  with draws. assert (GR.pts_to log (List.append [] draws));
  GR.free log;
  result
}
