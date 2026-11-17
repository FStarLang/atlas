module TLS13.Impl.Client.Driver.BufferedNetwork

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module BS = Common.BufferedStream
module BT = Common.BufferedTCP
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module D = TLS13.Impl.Client.Drain
module DR = TLS13.Impl.Client.DrainReplay
module DS = TLS13.Impl.Client.Driver.State
module Seq = FStar.Seq
module SZ = FStar.SizeT
module U8 = FStar.UInt8
module HLocal = TLS13.Impl.Handle.Local
module RT = TLS13.Crypto.RandomTrace
module GR = Pulse.Lib.GhostReference
module Interrupted = TLS13.Impl.Client.Driver.Interrupted
module CL = TLS13.ConnectionLog
module CPI = Common.ProtocolImplementation
module MR = Pulse.Lib.MonotonicGhostRef
module List = FStar.List.Tot
module W = TLS13.Wire.Spec

noextract
let result_input (result:DS.buffered_network_result) : GTot B.bytes =
  Ghost.reveal result.DS.buffered_network_read.DS.network_read_prefix

noextract
let received_indexed (d:DS.top_buffered_driver) (st:CS.connection_state)
  (buffered:B.bytes) (buffered_len:SZ.t) (received:B.bytes) : slprop =
  exists* model committed sent.
    DS.buffered_driver_indexed d.DS.top_buffered_driver_core st buffered buffered_len
      model received committed sent

fn drain_pending_internal_indexed
  (#model:Ghost.erased BT.phys_buffer)
  (#received:Ghost.erased B.bytes) (#committed:Ghost.erased B.bytes) (#sent:Ghost.erased B.bytes)
  (d:DS.top_buffered_driver)
  requires
    DS.buffered_driver_indexed d.DS.top_buffered_driver_core
      'st0 'buffered 'buffered_len (Ghost.reveal model) (Ghost.reveal received) (Ghost.reveal committed) (Ghost.reveal sent)
  returns _:unit
  ensures
    exists* st1.
      DS.buffered_driver_indexed d.DS.top_buffered_driver_core
        st1 'buffered 'buffered_len (Ghost.reveal model) (Ghost.reveal received) (Ghost.reveal committed) (Ghost.reveal sent) **
      pure (D.drained (Ghost.reveal 'st0) st1 /\ DR.completed 'st0 st1)

fn drain_pending_internal
  (d:DS.top_buffered_driver)
  requires
    DS.top_buffered_driver_exactly d 'st0 'buffered 'buffered_len
  returns _:unit
  ensures
    exists* st1.
      DS.top_buffered_driver_exactly d st1 'buffered 'buffered_len **
      pure (D.drained (Ghost.reveal 'st0) st1 /\ DR.completed 'st0 st1)

fn process_local_event_indexed
  (#log:GR.ref RT.trace)
  (#model:Ghost.erased BT.phys_buffer)
  (#received:Ghost.erased B.bytes) (#committed:Ghost.erased B.bytes) (#sent:Ghost.erased B.bytes)
  (d:DS.top_buffered_driver)
  (kind:CT.local_event_kind)
  (payload:array U8.t)
  (payload_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    DS.buffered_driver_indexed d.DS.top_buffered_driver_core
      'st0 'buffered 'buffered_len (Ghost.reveal model) (Ghost.reveal received) (Ghost.reveal committed) (Ghost.reveal sent) **
    GR.pts_to log 'history **
    pts_to payload 'payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'payload_bytes == SZ.v payload_len /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      CT.local_input_wf 'st0 kind (Ghost.reveal 'payload_bytes))
  returns result:DS.local_write_result
  ensures
    exists* st1 network_out_bytes app_out_bytes.
      Interrupted.settled_indexed
        (SZ.eq result.DS.local_write_written result.DS.local_write_resp.CT.network_out_len)
        d.DS.top_buffered_driver_core st1 'buffered 'buffered_len (Ghost.reveal model) (Ghost.reveal received) (Ghost.reveal committed)
        (B.append 'st0.CS.cs_wire_log.CL.raw_sent
          (CPI.output_prefix network_out_bytes result.DS.local_write_written)) **
      HLocal.traced_local_event log 'history 'st0 st1 kind result.DS.local_write_resp **
      pure (HLocal.local_execution_result 'st0 st1 kind result.DS.local_write_resp (SZ.v network_out_len)) **
      pts_to payload 'payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      MR.snapshot d.DS.top_buffered_driver_core.DS.buffered_driver_tcp_history
        (DS.wire_history (Ghost.reveal received)
          (B.append 'st0.CS.cs_wire_log.CL.raw_sent
            (CPI.output_prefix network_out_bytes result.DS.local_write_written))) **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        CT.local_event_end_to_end_correct 'st0 st1 result.DS.local_write_resp kind
          (Ghost.reveal 'payload_bytes) network_out_bytes app_out_bytes /\
        SZ.v result.DS.local_write_written <=
          SZ.v result.DS.local_write_resp.CT.network_out_len)

fn process_local_event_traced
  (#log:GR.ref RT.trace)
  (d:DS.top_buffered_driver)
  (kind:CT.local_event_kind)
  (payload:array U8.t)
  (payload_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    DS.top_buffered_driver_exactly d 'st0 'buffered 'buffered_len **
    GR.pts_to log 'history **
    pts_to payload 'payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'payload_bytes == SZ.v payload_len /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      CT.local_input_wf 'st0 kind (Ghost.reveal 'payload_bytes))
  returns result:DS.local_write_result
  ensures
    exists* st1 network_out_bytes app_out_bytes received.
      Interrupted.after_write_sent
        (SZ.eq result.DS.local_write_written result.DS.local_write_resp.CT.network_out_len)
        d st1 'buffered 'buffered_len
        (B.append 'st0.CS.cs_wire_log.CL.raw_sent
          (CPI.output_prefix network_out_bytes result.DS.local_write_written)) **
      HLocal.traced_local_event log 'history 'st0 st1 kind result.DS.local_write_resp **
      pts_to payload 'payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      MR.snapshot d.DS.top_buffered_driver_core.DS.buffered_driver_tcp_history
        (DS.wire_history received
          (B.append 'st0.CS.cs_wire_log.CL.raw_sent
            (CPI.output_prefix network_out_bytes result.DS.local_write_written))) **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        CT.local_event_end_to_end_correct 'st0 st1 result.DS.local_write_resp kind
          (Ghost.reveal 'payload_bytes) network_out_bytes app_out_bytes /\
        SZ.v result.DS.local_write_written <=
          SZ.v result.DS.local_write_resp.CT.network_out_len)

fn process_local_event
  (d:DS.top_buffered_driver)
  (kind:CT.local_event_kind)
  (payload:array U8.t)
  (payload_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  (app_out:array U8.t)
  (app_out_len:SZ.t)
  requires
    DS.top_buffered_driver_exactly d 'st0 'buffered 'buffered_len **
    pts_to payload 'payload_bytes **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'payload_bytes == SZ.v payload_len /\
      B.length 'old_network_out == SZ.v network_out_len /\
      B.length 'old_app_out == SZ.v app_out_len /\
      CT.local_input_wf 'st0 kind (Ghost.reveal 'payload_bytes))
  returns result:DS.local_write_result
  ensures
    exists* st1 network_out_bytes app_out_bytes received.
      Interrupted.after_write
        (SZ.eq result.DS.local_write_written result.DS.local_write_resp.CT.network_out_len)
        d st1 'buffered 'buffered_len **
      pts_to payload 'payload_bytes **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      MR.snapshot d.DS.top_buffered_driver_core.DS.buffered_driver_tcp_history
        (DS.wire_history received
          (B.append 'st0.CS.cs_wire_log.CL.raw_sent
            (CPI.output_prefix network_out_bytes result.DS.local_write_written))) **
      pure (
        B.length network_out_bytes == SZ.v network_out_len /\
        B.length app_out_bytes == SZ.v app_out_len /\
        CT.local_event_end_to_end_correct
          'st0
          st1
          result.DS.local_write_resp
          kind
          (Ghost.reveal 'payload_bytes)
          network_out_bytes
          app_out_bytes /\
        SZ.v result.DS.local_write_written <=
          SZ.v result.DS.local_write_resp.CT.network_out_len)

noextract
val public_drive_post:
  DS.top_buffered_driver ->
  network_out:array U8.t ->
  network_out_capacity:SZ.t ->
  app_out:array U8.t ->
  app_out_capacity:SZ.t ->
  initial_state:TLS13.Spec.StateMachine.connection_state ->
  initial_network_out:B.bytes ->
  initial_app_out:B.bytes ->
  BS.drive_outcome unit CT.client_status DS.buffered_network_result ->
  slprop

inline_for_extraction
fn drive_until_conclusive
  (d:DS.top_buffered_driver)
  (network_out:array U8.t)
  (network_out_capacity:SZ.t)
  (app_out:array U8.t)
  (app_out_capacity:SZ.t)
  (buffered_len:SZ.t)
  (fuel:SZ.t)
  requires
    DS.top_buffered_driver_exactly d 'st0 'buffered buffered_len **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'old_network_out == SZ.v network_out_capacity /\
      B.length 'old_app_out == SZ.v app_out_capacity /\
      TLS13.Impl.Messages.max_record_fragment_len <= SZ.v app_out_capacity)
  returns outcome:BS.drive_outcome unit CT.client_status DS.buffered_network_result
  ensures
    public_drive_post
      d
      network_out
      network_out_capacity
      app_out
      app_out_capacity
      'st0
      'old_network_out
      'old_app_out
      outcome **
    pure (SZ.v (BS.drive_fuel_left outcome) <= SZ.v fuel)

noeq type completed_drive = {
  completed_drive_outcome:
    BS.drive_outcome unit CT.client_status DS.buffered_network_result;
  completed_drive_pending_len: SZ.t;
  completed_drive_read_start: Ghost.erased B.bytes;
  completed_drive_read_chunks: Ghost.erased (list B.bytes);
  completed_drive_read_fuel: Ghost.erased SZ.t;
}

noextract
let completed_drive_input (pending:B.bytes) (result:completed_drive) : prop =
  BS.reads_authorized W.record_prefix_incomplete pending
    (Ghost.reveal result.completed_drive_read_chunks) /\
  BS.drive_input_matches result_input
    (BS.received_after pending (Ghost.reveal result.completed_drive_read_chunks))
    result.completed_drive_outcome

noextract
let completed_drive_received_input (before:CS.connection_state) (result:completed_drive) : prop =
  CT.connection_control_not_failed before ==>
    (exists pending.
      Seq.equal (Ghost.reveal result.completed_drive_read_start)
        (B.append before.CS.cs_wire_log.CL.raw_received pending) /\
      completed_drive_input pending result)

noextract
let completed_drive_correct
  (st0 st1:CS.connection_state)
  (old_network_out network_out old_app_out app_out:B.bytes)
  (result:completed_drive)
  : prop =
  List.length (Ghost.reveal result.completed_drive_read_chunks) +
    SZ.v (BS.drive_fuel_left result.completed_drive_outcome) ==
      SZ.v (Ghost.reveal result.completed_drive_read_fuel) /\
  (BS.DriveExhausted? result.completed_drive_outcome \/
    0 < SZ.v (BS.drive_fuel_left result.completed_drive_outcome)) /\
  completed_drive_received_input st0 result /\
  (match result.completed_drive_outcome with
  | BS.DriveExhausted ->
    st1 == st0 /\
    Seq.equal network_out old_network_out /\
    Seq.equal app_out old_app_out
  | BS.DriveYield network consumed _ _ ->
    let buffer_resp =
      network.DS.buffered_network_read.DS.network_read_buffer_resp in
    not (W.record_prefix_incomplete (result_input network)) /\
    DR.network st0 st1 buffer_resp (result_input network)
      old_network_out network_out old_app_out app_out /\
    D.drained_network_bytes_end_to_end_correct
      st0
      st1
      buffer_resp
      (Ghost.reveal
        network.DS.buffered_network_read.DS.network_read_prefix)
      old_network_out
      network_out
      old_app_out
      app_out /\
    buffer_resp.CT.response.CT.status == CT.StepOk /\
    consumed == buffer_resp.CT.consumed_len
  | BS.DriveReject network error _ ->
    let buffer_resp =
      network.DS.buffered_network_read.DS.network_read_buffer_resp in
    not (W.record_prefix_incomplete (result_input network)) /\
    DR.network st0 st1 buffer_resp (result_input network)
      old_network_out network_out old_app_out app_out /\
    D.drained_network_bytes_end_to_end_correct
      st0
      st1
      buffer_resp
      (Ghost.reveal
        network.DS.buffered_network_read.DS.network_read_prefix)
      old_network_out
      network_out
      old_app_out
      app_out /\
    buffer_resp.CT.response.CT.status == error /\
    error <> CT.NeedMoreInput /\
    error <> CT.StepOk /\
    SZ.v buffer_resp.CT.response.CT.app_out_len == 0
  | BS.DriveProgress _ _ _
  | BS.DriveBufferFull _ _ ->
    False)

noextract
let lemma_completed_drive_reject_app_out_zero
  (st0 st1:CS.connection_state)
  (old_network_out network_out old_app_out app_out:B.bytes)
  (result:completed_drive)
  : Lemma
      (requires completed_drive_correct
        st0 st1 old_network_out network_out old_app_out app_out result)
      (ensures
        (match result.completed_drive_outcome with
        | BS.DriveReject network _ _ ->
          let buffer_resp =
            network.DS.buffered_network_read.DS.network_read_buffer_resp in
          SZ.v buffer_resp.CT.response.CT.app_out_len == 0
        | _ ->
          True))
=
  match result.completed_drive_outcome with
  | BS.DriveReject _ _ _ -> ()
  | _ -> ()

inline_for_extraction
fn drive_traced
  (#read_log:GR.ref (list B.bytes))
  (d:DS.top_buffered_driver)
  (network_out:array U8.t) (network_out_capacity:SZ.t)
  (app_out:array U8.t) (app_out_capacity:SZ.t)
  (buffered_len fuel:SZ.t)
  requires
    GR.pts_to read_log 'read_history **
    received_indexed d 'st0 'buffered buffered_len 'received **
    pts_to network_out 'old_network_out ** pts_to app_out 'old_app_out **
    pure (B.length 'old_network_out == SZ.v network_out_capacity /\
      B.length 'old_app_out == SZ.v app_out_capacity /\
      TLS13.Impl.Messages.max_record_fragment_len <= SZ.v app_out_capacity)
  returns result:completed_drive
  ensures exists* (chunks:list B.bytes) st1 buffered_after network_out_bytes app_out_bytes.
    GR.pts_to read_log (List.append 'read_history chunks) **
    received_indexed d st1 buffered_after result.completed_drive_pending_len
      (BS.received_after 'received chunks) **
    pts_to network_out network_out_bytes ** pts_to app_out app_out_bytes **
    pure (
      Ghost.reveal result.completed_drive_read_start == 'received /\
      Ghost.reveal result.completed_drive_read_chunks == chunks /\
      Ghost.reveal result.completed_drive_read_fuel == fuel /\
      completed_drive_input 'buffered result /\
      List.length chunks + SZ.v (BS.drive_fuel_left result.completed_drive_outcome) == SZ.v fuel /\
      B.length buffered_after == SZ.v result.completed_drive_pending_len /\
      B.length network_out_bytes == SZ.v network_out_capacity /\
      B.length app_out_bytes == SZ.v app_out_capacity /\
      st1.CS.cs_model.CS.model_config == 'st0.CS.cs_model.CS.model_config /\
      (CT.client_end_to_end_invariant 'st0 ==> CT.client_end_to_end_invariant st1) /\
      completed_drive_correct 'st0 st1 'old_network_out network_out_bytes 'old_app_out app_out_bytes result)

inline_for_extraction
fn drive
  (d:DS.top_buffered_driver)
  (network_out:array U8.t)
  (network_out_capacity:SZ.t)
  (app_out:array U8.t)
  (app_out_capacity:SZ.t)
  (buffered_len:SZ.t)
  (fuel:SZ.t)
  requires
    DS.top_buffered_driver_exactly d 'st0 'buffered buffered_len **
    pts_to network_out 'old_network_out **
    pts_to app_out 'old_app_out **
    pure (
      B.length 'old_network_out == SZ.v network_out_capacity /\
      B.length 'old_app_out == SZ.v app_out_capacity /\
      TLS13.Impl.Messages.max_record_fragment_len <= SZ.v app_out_capacity)
  returns result:completed_drive
  ensures
    exists* st1 buffered_after network_out_bytes app_out_bytes.
      DS.top_buffered_driver_exactly
        d
        st1
        buffered_after
        result.completed_drive_pending_len **
      pts_to network_out network_out_bytes **
      pts_to app_out app_out_bytes **
      pure (
        Ghost.reveal result.completed_drive_read_fuel == fuel /\
        List.length (Ghost.reveal result.completed_drive_read_chunks) +
          SZ.v (BS.drive_fuel_left result.completed_drive_outcome) == SZ.v fuel /\
        B.length buffered_after == SZ.v result.completed_drive_pending_len /\
        B.length network_out_bytes == SZ.v network_out_capacity /\
        B.length app_out_bytes == SZ.v app_out_capacity /\
        st1.TLS13.Spec.StateMachine.cs_model.TLS13.Spec.StateMachine.model_config ==
          'st0.TLS13.Spec.StateMachine.cs_model.TLS13.Spec.StateMachine.model_config /\
        (TLS13.Impl.Client.Types.client_end_to_end_invariant 'st0 ==>
         TLS13.Impl.Client.Types.client_end_to_end_invariant st1) /\
        completed_drive_correct
          'st0
          st1
          'old_network_out
          network_out_bytes
          'old_app_out
          app_out_bytes
          result)
