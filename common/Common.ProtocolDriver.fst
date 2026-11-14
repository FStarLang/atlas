module Common.ProtocolDriver

#lang-pulse

open Pulse.Lib.Pervasives

module CPI = Common.ProtocolImplementation
module PE = Common.ProtocolEndpoint
module SZ = FStar.SizeT
module TCP = Common.TCP
module H = Common.TCP.History
module Seq = FStar.Seq
module R = Pulse.Lib.Reference

#push-options "--z3rlimit 10"

let lemma_sent_prefix (before data:TCP.bytes) (requested written:SZ.t)
  : Lemma
      (requires SZ.v written <= SZ.v requested /\ SZ.v requested <= Seq.length data)
      (ensures H.bytes_exact_prefix
        (Seq.append before (CPI.output_prefix data written))
        (Seq.append before (CPI.output_prefix data requested)))
  =
  let actual = Seq.append before (CPI.output_prefix data written) in
  let produced = Seq.append before (CPI.output_prefix data requested) in
  assert (forall (i:nat{i < Seq.length actual}).
    Seq.index actual i == Seq.index produced i);
  Seq.lemma_eq_intro actual (Seq.slice produced 0 (Seq.length actual))

let lemma_sent_prefix_refl (sent:TCP.bytes)
  : Lemma (H.bytes_exact_prefix sent sent)
  =
  Seq.lemma_eq_intro sent (Seq.slice sent 0 (Seq.length sent))

// Generic fuel-bounded driver over a ProtocolEndpoint and a Common.TCP channel.
//
// The endpoint owns the concrete frame and I/O buffer discipline, while this
// module owns the scheduling structure: ask for the next action, run the
// corresponding network/local handler, finish endpoint action resources, finish
// TCP/output resources, and iterate until done, failure, or fuel exhaustion.
// A short write stops the loop with separate protocol-produced and physical
// sent histories; equality is retained for every other return status.
// Custard specializes this loop to the concrete protocol/endpoint dictionaries
// at each call site, as in the calc sample's extracted runner.
type driver_status =
  | DriverNetworkStep
  | DriverLocalStep
  | DriverDone
  | DriverFailed
  | DriverTransportFailed

noeq
type driver_result = {
  driver_status: driver_status;
  driver_process_result: option CPI.process_result;
}

type driver_run_status =
  | DriverRunDone
  | DriverRunFailed
  | DriverRunFuelExhausted
  | DriverRunTransportFailed

noeq
type driver_run_result = {
  driver_run_status: driver_run_status;
  driver_run_last_step: option CPI.process_result;
}

let network_driver_status
  (result:CPI.process_result)
  : Tot (status:driver_status { status == DriverNetworkStep \/ status == DriverFailed }) =
  match result.CPI.process_status with
  | CPI.StepOk
  | CPI.NeedMoreInput -> DriverNetworkStep
  | CPI.ParseFailed
  | CPI.DecodeError
  | CPI.IllegalTransition
  | CPI.OutputBufferTooSmall
  | CPI.ConnectionFailed -> DriverFailed

let local_driver_status
  (result:CPI.process_result)
  : Tot (status:driver_status { status == DriverLocalStep \/ status == DriverFailed }) =
  match result.CPI.process_status with
  | CPI.StepOk -> DriverLocalStep
  | CPI.NeedMoreInput
  | CPI.ParseFailed
  | CPI.DecodeError
  | CPI.IllegalTransition
  | CPI.OutputBufferTooSmall
  | CPI.ConnectionFailed -> DriverFailed

fn drive_once
  #impl #state #wire_message #local_event #local_output
  (#protocol:CPI.protocol_implementation
    impl
    state
    wire_message
    local_event
    local_output)
  (#endpoint:PE.protocol_endpoint
    impl
    state
    wire_message
    local_event
    local_output
    protocol)
  (i:impl)
  (cfg:endpoint.PE.pe_config)
  (frame:endpoint.PE.pe_frame)
  (ch:TCP.channel)
  (received:Ghost.erased TCP.bytes)
  (sent:Ghost.erased TCP.bytes)
  (st:Ghost.erased state)
requires
  protocol.CPI.pi_invariant
    i
    (Ghost.reveal received)
    (Ghost.reveal sent)
    (Ghost.reveal st) **
  endpoint.PE.pe_frame_ready
    i
    cfg
    frame
    (Ghost.reveal st) **
  endpoint.PE.pe_io_ready
    i
    ch
    frame
    (Ghost.reveal received)
    (Ghost.reveal sent)
    (Ghost.reveal st)
returns result:driver_result
ensures
  (match result.driver_status with
  | DriverTransportFailed ->
    exists* (received1:Ghost.erased TCP.bytes)
            (sent1:Ghost.erased TCP.bytes)
            (st1:Ghost.erased state)
            (actual_sent:Ghost.erased TCP.bytes).
      protocol.CPI.pi_invariant i (Ghost.reveal received1)
        (Ghost.reveal sent1) (Ghost.reveal st1) **
      endpoint.PE.pe_frame_ready i cfg frame (Ghost.reveal st1) **
      endpoint.PE.pe_io_ready i ch frame (Ghost.reveal received1)
        (Ghost.reveal actual_sent) (Ghost.reveal st1) **
      pure (H.bytes_exact_prefix (Ghost.reveal actual_sent) (Ghost.reveal sent1))
  | DriverNetworkStep
  | DriverLocalStep
  | DriverFailed ->
    exists* (received1:Ghost.erased TCP.bytes)
            (sent1:Ghost.erased TCP.bytes)
            (st1:Ghost.erased state).
      protocol.CPI.pi_invariant
        i
        (Ghost.reveal received1)
        (Ghost.reveal sent1)
        (Ghost.reveal st1) **
      endpoint.PE.pe_frame_ready
        i
        cfg
        frame
        (Ghost.reveal st1) **
      endpoint.PE.pe_io_ready
        i
        ch
        frame
        (Ghost.reveal received1)
        (Ghost.reveal sent1)
        (Ghost.reveal st1)
  | DriverDone ->
      protocol.CPI.pi_invariant
        i
        (Ghost.reveal received)
        (Ghost.reveal sent)
        (Ghost.reveal st) **
      endpoint.PE.pe_frame_ready
        i
        cfg
        frame
        (Ghost.reveal st) **
      endpoint.PE.pe_io_ready
        i
        ch
        frame
        (Ghost.reveal received)
        (Ghost.reveal sent)
        (Ghost.reveal st))
{
  let action =
    PE.Mkprotocol_endpoint?.pe_next_action endpoint
      i
      cfg
      frame
      received
      sent
      st;
  match action {
    PE.EndpointNeedInput network_frame -> {
      let nio =
        PE.Mkprotocol_endpoint?.pe_prepare_network endpoint
        i
        cfg
        frame
        ch
        network_frame
        received
        sent
        st;
      let process_result =
        CPI.Mkprotocol_implementation?.pi_process_network protocol
          i
          network_frame
          (endpoint.PE.pe_network_input nio)
          (endpoint.PE.pe_network_input_len nio)
          (endpoint.PE.pe_network_output nio)
          (endpoint.PE.pe_network_output_len nio)
          received
          sent
          st
          (endpoint.PE.pe_network_input_contents nio)
          (endpoint.PE.pe_network_old_output nio);
      with received1 sent1 st1 out_contents consumed wire_outputs local_outputs.
      assert (
        protocol.CPI.pi_invariant
          i
          (Ghost.reveal received1)
          (Ghost.reveal sent1)
          (Ghost.reveal st1) **
        protocol.CPI.pi_network_frame_post
          network_frame
          process_result
          (Ghost.reveal (endpoint.PE.pe_network_input_contents nio))
          (endpoint.PE.pe_network_input_len nio)
          (Ghost.reveal (endpoint.PE.pe_network_old_output nio))
          out_contents
          (Ghost.reveal st)
          (Ghost.reveal st1)
          consumed
          wire_outputs
          local_outputs);
      let out_contentse = Ghost.hide out_contents;
      let consumede = Ghost.hide consumed;
      let wire_outputse = Ghost.hide wire_outputs;
      let local_outputse = Ghost.hide local_outputs;
      assert (pure ((Ghost.reveal out_contentse) == out_contents));
      assert (pure ((Ghost.reveal consumede) == consumed));
      assert (pure ((Ghost.reveal wire_outputse) == wire_outputs));
      assert (pure ((Ghost.reveal local_outputse) == local_outputs));
      rewrite
        (protocol.CPI.pi_network_frame_post
          network_frame
          process_result
          (Ghost.reveal (endpoint.PE.pe_network_input_contents nio))
          (endpoint.PE.pe_network_input_len nio)
          (Ghost.reveal (endpoint.PE.pe_network_old_output nio))
          out_contents
          (Ghost.reveal st)
          (Ghost.reveal st1)
          consumed
          wire_outputs
          local_outputs)
        as
        (protocol.CPI.pi_network_frame_post
          network_frame
          process_result
          (Ghost.reveal (endpoint.PE.pe_network_input_contents nio))
          (endpoint.PE.pe_network_input_len nio)
          (Ghost.reveal (endpoint.PE.pe_network_old_output nio))
          (Ghost.reveal out_contentse)
          (Ghost.reveal st)
          (Ghost.reveal st1)
          (Ghost.reveal consumede)
          (Ghost.reveal wire_outputse)
          (Ghost.reveal local_outputse));
      PE.Mkprotocol_endpoint?.pe_finish_network_action endpoint
        i
        cfg
        frame
        network_frame
        process_result
        (endpoint.PE.pe_network_input_contents nio)
        (endpoint.PE.pe_network_input_len nio)
        (endpoint.PE.pe_network_old_output nio)
        out_contentse
        st
        st1
        consumede
        wire_outputse
        local_outputse;
      CPI.lemma_network_process_sent_output_prefix
        (protocol.CPI.pi_system i)
        (Ghost.reveal (endpoint.PE.pe_network_input_contents nio))
        (endpoint.PE.pe_network_input_len nio)
        (Ghost.reveal (endpoint.PE.pe_network_old_output nio))
        out_contents (endpoint.PE.pe_network_output_len nio)
        (Ghost.reveal received) (Ghost.reveal sent) (Ghost.reveal st)
        process_result (Ghost.reveal received1) (Ghost.reveal sent1)
        (Ghost.reveal st1) consumed wire_outputs local_outputs;
      let written = PE.Mkprotocol_endpoint?.pe_finish_network_io endpoint
        i
        ch
        frame
        nio
        process_result
        received
        sent
        st
        received1
        sent1
        st1
        out_contentse
        consumede
        wire_outputse
        local_outputse;
      lemma_sent_prefix (Ghost.reveal sent) out_contents
        process_result.CPI.process_produced_len written;
      Seq.lemma_eq_elim (Ghost.reveal sent1)
        (Seq.append (Ghost.reveal sent)
          (CPI.output_prefix out_contents process_result.CPI.process_produced_len));
      if not (SZ.eq written process_result.CPI.process_produced_len) {
        return {
          driver_status = DriverTransportFailed;
          driver_process_result = Some process_result;
        };
      };
      rewrite (endpoint.PE.pe_io_ready i ch frame (Ghost.reveal received1)
        (Seq.append (Ghost.reveal sent) (CPI.output_prefix (Ghost.reveal out_contentse) written))
        (Ghost.reveal st1))
        as (endpoint.PE.pe_io_ready i ch frame (Ghost.reveal received1)
          (Ghost.reveal sent1) (Ghost.reveal st1));
      let status = network_driver_status process_result;
      assert (pure (status == DriverNetworkStep \/ status == DriverFailed));
      match status {
        DriverNetworkStep -> {
          ({ driver_status = DriverNetworkStep; driver_process_result = Some process_result; })
        }
        _ -> {
          ({ driver_status = DriverFailed; driver_process_result = Some process_result; })
        }
      }
    }
    PE.EndpointLocal ev local_frame -> {
      let lio =
        PE.Mkprotocol_endpoint?.pe_prepare_local endpoint
        i
        cfg
        frame
        ch
        ev
        local_frame
        received
        sent
        st;
      let process_result =
        CPI.Mkprotocol_implementation?.pi_process_local protocol
          i
          ev
          local_frame
          (endpoint.PE.pe_local_output lio)
          (endpoint.PE.pe_local_output_len lio)
          received
          sent
          st
          (endpoint.PE.pe_local_old_output lio);
      with received1 sent1 st1 out_contents wire_outputs local_outputs.
      assert (
        protocol.CPI.pi_invariant
          i
          (Ghost.reveal received1)
          (Ghost.reveal sent1)
          (Ghost.reveal st1) **
        protocol.CPI.pi_local_frame_post
          ev
          local_frame
          process_result
          (Ghost.reveal (endpoint.PE.pe_local_old_output lio))
          out_contents
          (Ghost.reveal st)
          (Ghost.reveal st1)
          wire_outputs
          local_outputs);
      let out_contentse = Ghost.hide out_contents;
      let wire_outputse = Ghost.hide wire_outputs;
      let local_outputse = Ghost.hide local_outputs;
      assert (pure ((Ghost.reveal out_contentse) == out_contents));
      assert (pure ((Ghost.reveal wire_outputse) == wire_outputs));
      assert (pure ((Ghost.reveal local_outputse) == local_outputs));
      rewrite
        (protocol.CPI.pi_local_frame_post
          ev
          local_frame
          process_result
          (Ghost.reveal (endpoint.PE.pe_local_old_output lio))
          out_contents
          (Ghost.reveal st)
          (Ghost.reveal st1)
          wire_outputs
          local_outputs)
        as
        (protocol.CPI.pi_local_frame_post
          ev
          local_frame
          process_result
          (Ghost.reveal (endpoint.PE.pe_local_old_output lio))
          (Ghost.reveal out_contentse)
          (Ghost.reveal st)
          (Ghost.reveal st1)
          (Ghost.reveal wire_outputse)
          (Ghost.reveal local_outputse));
      PE.Mkprotocol_endpoint?.pe_finish_local_action endpoint
        i
        cfg
        frame
        ev
        local_frame
        process_result
        (endpoint.PE.pe_local_old_output lio)
        out_contentse
        st
        st1
        wire_outputse
        local_outputse;
      CPI.lemma_local_process_sent_output_prefix
        (protocol.CPI.pi_system i) ev
        (Ghost.reveal (endpoint.PE.pe_local_old_output lio))
        out_contents (endpoint.PE.pe_local_output_len lio)
        (Ghost.reveal received) (Ghost.reveal sent) (Ghost.reveal st)
        process_result (Ghost.reveal received1) (Ghost.reveal sent1)
        (Ghost.reveal st1) wire_outputs local_outputs;
      let written = PE.Mkprotocol_endpoint?.pe_finish_local_io endpoint
        i
        ch
        frame
        lio
        ev
        process_result
        received
        sent
        st
        received1
        sent1
        st1
        out_contentse
        wire_outputse
        local_outputse;
      lemma_sent_prefix (Ghost.reveal sent) out_contents
        process_result.CPI.process_produced_len written;
      Seq.lemma_eq_elim (Ghost.reveal sent1)
        (Seq.append (Ghost.reveal sent)
          (CPI.output_prefix out_contents process_result.CPI.process_produced_len));
      if not (SZ.eq written process_result.CPI.process_produced_len) {
        return {
          driver_status = DriverTransportFailed;
          driver_process_result = Some process_result;
        };
      };
      rewrite (endpoint.PE.pe_io_ready i ch frame (Ghost.reveal received1)
        (Seq.append (Ghost.reveal sent) (CPI.output_prefix (Ghost.reveal out_contentse) written))
        (Ghost.reveal st1))
        as (endpoint.PE.pe_io_ready i ch frame (Ghost.reveal received1)
          (Ghost.reveal sent1) (Ghost.reveal st1));
      let status = local_driver_status process_result;
      assert (pure (status == DriverLocalStep \/ status == DriverFailed));
      match status {
        DriverLocalStep -> {
          ({ driver_status = DriverLocalStep; driver_process_result = Some process_result; })
        }
        _ -> {
          ({ driver_status = DriverFailed; driver_process_result = Some process_result; })
        }
      }
    }
    PE.EndpointDone -> {
      PE.Mkprotocol_endpoint?.pe_cancel_action endpoint i cfg frame st PE.EndpointDone;
      ({
        driver_status = DriverDone;
        driver_process_result = None;
      })
    }
    PE.EndpointFailed -> {
      PE.Mkprotocol_endpoint?.pe_cancel_action endpoint i cfg frame st PE.EndpointFailed;
      ({
        driver_status = DriverFailed;
        driver_process_result = None;
      })
    }
  }
}

fn drive_steps
    #impl #state #wire_message #local_event #local_output
    (#protocol:CPI.protocol_implementation
      impl
      state
      wire_message
      local_event
      local_output)
    (#endpoint:PE.protocol_endpoint
      impl
      state
      wire_message
      local_event
      local_output
      protocol)
    (i:impl)
    (cfg:endpoint.PE.pe_config)
    (frame:endpoint.PE.pe_frame)
    (ch:TCP.channel)
    (fuel:SZ.t)
    (received:Ghost.erased TCP.bytes)
    (sent:Ghost.erased TCP.bytes)
    (st:Ghost.erased state)
  requires
    protocol.CPI.pi_invariant
      i
      (Ghost.reveal received)
      (Ghost.reveal sent)
      (Ghost.reveal st) **
    endpoint.PE.pe_frame_ready
      i
      cfg
      frame
      (Ghost.reveal st) **
    endpoint.PE.pe_io_ready
      i
      ch
      frame
      (Ghost.reveal received)
      (Ghost.reveal sent)
      (Ghost.reveal st)
  returns result:driver_run_result
  ensures
    exists* (received1:Ghost.erased TCP.bytes)
            (sent1:Ghost.erased TCP.bytes)
            (st1:Ghost.erased state)
            (actual_sent:Ghost.erased TCP.bytes).
      protocol.CPI.pi_invariant
        i
        (Ghost.reveal received1)
        (Ghost.reveal sent1)
        (Ghost.reveal st1) **
      endpoint.PE.pe_frame_ready
        i
        cfg
        frame
        (Ghost.reveal st1) **
      endpoint.PE.pe_io_ready
        i
        ch
        frame
        (Ghost.reveal received1)
        (Ghost.reveal actual_sent)
        (Ghost.reveal st1) **
      pure (H.bytes_exact_prefix (Ghost.reveal actual_sent) (Ghost.reveal sent1) /\
        (result.driver_run_status <> DriverRunTransportFailed ==>
          Seq.equal (Ghost.reveal actual_sent) (Ghost.reveal sent1)))
  {
    // An explicit loop rather than recursion so that extracted C does not rely
    // on tail-call optimization to keep stack depth independent of [fuel].
    lemma_sent_prefix_refl (Ghost.reveal sent);
    let mut remaining = fuel;
    let mut result : driver_run_result = {
      driver_run_status = DriverRunFuelExhausted;
      driver_run_last_step = None;
    };
    let mut running = true;
    while (
      let keep = !running;
      let rem = !remaining;
      keep && not (rem = 0sz)
    )
      invariant live remaining
      invariant exists* (active:bool) (run_result:driver_run_result)
                        (received_loop:Ghost.erased TCP.bytes)
                        (sent_loop:Ghost.erased TCP.bytes)
                        (st_loop:Ghost.erased state)
                        (actual_sent_loop:Ghost.erased TCP.bytes).
        R.pts_to running active **
        R.pts_to result run_result **
        protocol.CPI.pi_invariant
          i
          (Ghost.reveal received_loop)
          (Ghost.reveal sent_loop)
          (Ghost.reveal st_loop) **
        endpoint.PE.pe_frame_ready
          i
          cfg
          frame
          (Ghost.reveal st_loop) **
        endpoint.PE.pe_io_ready
          i
          ch
          frame
          (Ghost.reveal received_loop)
          (Ghost.reveal actual_sent_loop)
          (Ghost.reveal st_loop) **
        pure (H.bytes_exact_prefix (Ghost.reveal actual_sent_loop) (Ghost.reveal sent_loop) /\
          ((active \/ run_result.driver_run_status <> DriverRunTransportFailed) ==>
            Seq.equal (Ghost.reveal actual_sent_loop) (Ghost.reveal sent_loop)))
      decreases %[(if !running then 1 else 0); SZ.v (!remaining)]
    {
      with active run_result received_loop sent_loop st_loop actual_sent_loop.
        assert (
          R.pts_to running active **
          R.pts_to result run_result **
          protocol.CPI.pi_invariant
            i
            (Ghost.reveal received_loop)
            (Ghost.reveal sent_loop)
            (Ghost.reveal st_loop) **
          endpoint.PE.pe_frame_ready
            i
            cfg
            frame
            (Ghost.reveal st_loop) **
          endpoint.PE.pe_io_ready
            i
            ch
            frame
            (Ghost.reveal received_loop)
            (Ghost.reveal actual_sent_loop)
            (Ghost.reveal st_loop));
      Seq.lemma_eq_elim (Ghost.reveal actual_sent_loop) (Ghost.reveal sent_loop);
      rewrite (endpoint.PE.pe_io_ready i ch frame (Ghost.reveal received_loop)
        (Ghost.reveal actual_sent_loop) (Ghost.reveal st_loop))
        as (endpoint.PE.pe_io_ready i ch frame (Ghost.reveal received_loop)
          (Ghost.reveal sent_loop) (Ghost.reveal st_loop));
      let step = drive_once i cfg frame ch received_loop sent_loop st_loop;
      match step.driver_status {
        DriverTransportFailed -> {
          result := {
            driver_run_status = DriverRunTransportFailed;
            driver_run_last_step = step.driver_process_result;
          };
          running := false
        }
        DriverNetworkStep -> {
          with r1 s1 st1.
            assert (protocol.CPI.pi_invariant i (Ghost.reveal r1)
              (Ghost.reveal s1) (Ghost.reveal st1));
          lemma_sent_prefix_refl (Ghost.reveal s1);
          remaining := SZ.sub !remaining 1sz
        }
        DriverLocalStep -> {
          with r1 s1 st1.
            assert (protocol.CPI.pi_invariant i (Ghost.reveal r1)
              (Ghost.reveal s1) (Ghost.reveal st1));
          lemma_sent_prefix_refl (Ghost.reveal s1);
          remaining := SZ.sub !remaining 1sz
        }
        DriverDone -> {
          lemma_sent_prefix_refl (Ghost.reveal sent_loop);
          result := {
            driver_run_status = DriverRunDone;
            driver_run_last_step = step.driver_process_result;
          };
          running := false
        }
        DriverFailed -> {
          with r1 s1 st1.
            assert (protocol.CPI.pi_invariant i (Ghost.reveal r1)
              (Ghost.reveal s1) (Ghost.reveal st1));
          lemma_sent_prefix_refl (Ghost.reveal s1);
          result := {
            driver_run_status = DriverRunFailed;
            driver_run_last_step = step.driver_process_result;
          };
          running := false
        }
      }
    };
    !result
  }

#pop-options
