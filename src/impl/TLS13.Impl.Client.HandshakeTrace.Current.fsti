module TLS13.Impl.Client.HandshakeTrace.Current

#lang-pulse

open Pulse.Lib.Pervasives

module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module DS = TLS13.Impl.Client.Driver.State
module I = TLS13.Impl.Client.Driver.Interrupted
module HT = TLS13.Impl.Client.HandshakeTrace
module O = TLS13.Impl.Client.HandshakeTrace.Output
module RT = TLS13.Crypto.RandomTrace
module B = TLS13.Bytes
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module SZ = FStar.SizeT

let outputs (d:DS.top_driver)
  (before after:CS.connection_state) (history final_history:RT.trace)
  (buffered:B.bytes) (buffered_len:SZ.t)
  (budget:nat) (transport all_continuing:bool) : slprop =
  exists* (steps:list HT.step).
    I.after_write_sent (not transport) (DS.top_driver_as_buffered d)
      after buffered buffered_len (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) **
    pure (O.execution before after history final_history budget transport all_continuing steps)

ghost fn empty
  (d:DS.top_driver) (#st:CS.connection_state) (#history:RT.trace)
  (budget:nat) (all_continuing:bool)
  requires DS.top_driver_exactly d st 'buffered 'buffered_len
  ensures outputs d st st history history 'buffered 'buffered_len budget false all_continuing

ghost fn record
  (d:DS.top_driver)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace) (#action:HT.action)
  (transport all_continuing:bool)
  requires I.after_write_sent (not transport) (DS.top_driver_as_buffered d)
      after 'buffered 'buffered_len (HT.step_sent before.CS.cs_wire_log.CL.raw_sent action) **
    pure (HT.valid { HT.before = before; HT.after = after; HT.history = history;
        HT.final_history = final_history; HT.action = action } /\
      (transport <==> not (HT.write_complete action)) /\
      (all_continuing ==> HT.continuing action /\ HT.write_complete action))
  ensures outputs d before after history final_history 'buffered 'buffered_len 1 transport all_continuing

ghost fn record_live
  (d:DS.top_driver)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace) (#action:HT.action)
  (all_continuing:bool)
  requires DS.top_driver_exactly d after 'buffered 'buffered_len **
    pure (HT.valid { HT.before = before; HT.after = after; HT.history = history;
        HT.final_history = final_history; HT.action = action } /\
      HT.write_complete action /\ (all_continuing ==> HT.continuing action))
  ensures outputs d before after history final_history 'buffered 'buffered_len 1 false all_continuing

ghost fn resume
  (d:DS.top_driver)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace) (budget:nat)
  requires outputs d before after history final_history 'buffered 'buffered_len budget false true
  ensures DS.top_driver_exactly d after 'buffered 'buffered_len **
    pure (exists (steps:list HT.step).
      O.execution before after history final_history budget false true steps)

ghost fn join
  (d:DS.top_driver)
  (#before:CS.connection_state) (#middle:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#midway:RT.trace) (#final_history:RT.trace)
  (left_budget right_budget budget:nat) (transport all_continuing:bool)
  requires outputs d middle after midway final_history 'buffered 'buffered_len
      right_budget transport all_continuing **
    pure ((exists (steps:list HT.step).
      O.execution before middle history midway left_budget false true steps) /\
      left_budget + right_budget <= budget)
  ensures outputs d before after history final_history 'buffered 'buffered_len budget transport all_continuing

ghost fn widen
  (d:DS.top_driver)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (small large:nat) (transport old_continuing new_continuing:bool)
  requires outputs d before after history final_history 'buffered 'buffered_len small transport old_continuing **
    pure (small <= large /\ (new_continuing ==> old_continuing))
  ensures outputs d before after history final_history 'buffered 'buffered_len large transport new_continuing

ghost fn observe
  (d:DS.top_driver)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (budget:nat) (transport all_continuing:bool)
  requires outputs d before after history final_history 'buffered 'buffered_len budget transport all_continuing
  ensures I.top_after_write (not transport) d after 'buffered 'buffered_len **
    O.outputs d.DS.top_driver_core.DS.driver_tcp_history
      before after history final_history budget transport all_continuing

let io_journal (d:DS.top_driver) (initial_received:B.bytes)
  (before after:CS.connection_state) (history final_history:RT.trace)
  (buffered:B.bytes) (buffered_len:SZ.t)
  (budget:nat) (transport all_continuing:bool) (steps:list HT.step) : slprop =
  exists* model committed.
    I.settled_indexed (not transport) (DS.driver_as_buffered d.DS.top_driver_core)
      after buffered buffered_len model (HT.received initial_received steps) committed
      (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) **
    pure (O.execution before after history final_history budget transport all_continuing steps /\
      HT.reads_from initial_received steps)

let io_outputs (d:DS.top_driver) (initial_received:B.bytes)
  (before after:CS.connection_state) (history final_history:RT.trace)
  (buffered:B.bytes) (buffered_len:SZ.t)
  (budget:nat) (transport all_continuing:bool) : slprop =
  exists* (steps:list HT.step).
    io_journal d initial_received before after history final_history buffered buffered_len
      budget transport all_continuing steps

ghost fn io_empty
  (d:DS.top_driver) (#initial_received:B.bytes) (#st:CS.connection_state) (#history:RT.trace)
  (budget:nat) (all_continuing:bool)
  requires BN.received_indexed (DS.top_driver_as_buffered d) st 'buffered 'buffered_len initial_received
  ensures io_outputs d initial_received st st history history 'buffered 'buffered_len budget false all_continuing

ghost fn io_record_named
  (d:DS.top_driver) (#initial_received:B.bytes)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace) (#action:HT.action)
  (transport all_continuing:bool)
  requires I.settled_indexed (not transport) (DS.driver_as_buffered d.DS.top_driver_core)
      after 'buffered 'buffered_len 'model (HT.step_received initial_received action) 'committed
      (HT.step_sent before.CS.cs_wire_log.CL.raw_sent action) **
    pure (HT.valid { HT.before = before; HT.after = after; HT.history = history;
        HT.final_history = final_history; HT.action = action } /\
      HT.step_reads_from initial_received action /\
      (transport <==> not (HT.write_complete action)) /\
      (all_continuing ==> HT.continuing action /\ HT.write_complete action))
  ensures io_journal d initial_received before after history final_history 'buffered 'buffered_len
    1 transport all_continuing
    [{HT.before=before; HT.after=after; HT.history=history; HT.final_history=final_history; HT.action=action}]

ghost fn io_record_live_named
  (d:DS.top_driver) (#initial_received:B.bytes)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace) (#action:HT.action)
  (all_continuing:bool)
  requires BN.received_indexed (DS.top_driver_as_buffered d) after 'buffered 'buffered_len
      (HT.step_received initial_received action) **
    pure (HT.valid { HT.before = before; HT.after = after; HT.history = history;
        HT.final_history = final_history; HT.action = action } /\
      HT.step_reads_from initial_received action /\
      HT.write_complete action /\ (all_continuing ==> HT.continuing action))
  ensures io_journal d initial_received before after history final_history 'buffered 'buffered_len
    1 false all_continuing
    [{HT.before=before; HT.after=after; HT.history=history; HT.final_history=final_history; HT.action=action}]

ghost fn io_resume_named
  (d:DS.top_driver) (#initial_received:B.bytes) (#steps:list HT.step)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace) (budget:nat)
  requires io_journal d initial_received before after history final_history 'buffered 'buffered_len budget false true steps
  ensures BN.received_indexed (DS.top_driver_as_buffered d) after 'buffered 'buffered_len
      (HT.received initial_received steps) **
    pure (O.execution before after history final_history budget false true steps /\
      HT.reads_from initial_received steps)

ghost fn io_join_named
  (d:DS.top_driver) (#initial_received:B.bytes) (#left:list HT.step) (#right:list HT.step)
  (#before:CS.connection_state) (#middle:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#midway:RT.trace) (#final_history:RT.trace)
  (left_budget right_budget budget:nat) (transport all_continuing:bool)
  requires io_journal d (HT.received initial_received left) middle after midway final_history
      'buffered 'buffered_len right_budget transport all_continuing right **
    pure (O.execution before middle history midway left_budget false true left /\
      HT.reads_from initial_received left /\ left_budget + right_budget <= budget)
  ensures io_journal d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing (FStar.List.Tot.append left right)

ghost fn io_widen
  (d:DS.top_driver) (#initial_received:B.bytes)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (small large:nat) (transport old_continuing new_continuing:bool)
  requires io_outputs d initial_received before after history final_history 'buffered 'buffered_len
      small transport old_continuing **
    pure (small <= large /\ (new_continuing ==> old_continuing))
  ensures io_outputs d initial_received before after history final_history 'buffered 'buffered_len
    large transport new_continuing

ghost fn io_forget
  (d:DS.top_driver) (#initial_received:B.bytes)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (budget:nat) (transport all_continuing:bool)
  requires io_outputs d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing
  ensures outputs d before after history final_history 'buffered 'buffered_len budget transport all_continuing

ghost fn io_name
  (d:DS.top_driver) (#initial_received:B.bytes)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (budget:nat) (transport all_continuing:bool)
  requires io_outputs d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing
  returns steps:Ghost.erased (list HT.step)
  ensures io_journal d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing (Ghost.reveal steps) **
    pure (O.execution before after history final_history budget transport all_continuing (Ghost.reveal steps) /\
      HT.reads_from initial_received (Ghost.reveal steps))

ghost fn io_hide
  (d:DS.top_driver) (#initial_received:B.bytes) (#steps:list HT.step)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (budget:nat) (transport all_continuing:bool)
  requires io_journal d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing steps
  ensures io_outputs d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing

ghost fn io_record
  (d:DS.top_driver) (#initial_received:B.bytes)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace) (#action:HT.action)
  (transport all_continuing:bool)
  requires I.settled_indexed (not transport) (DS.driver_as_buffered d.DS.top_driver_core)
      after 'buffered 'buffered_len 'model (HT.step_received initial_received action) 'committed
      (HT.step_sent before.cs_wire_log.raw_sent action) **
    pure (HT.valid {HT.before=before; HT.after=after; HT.history=history;
        HT.final_history=final_history; HT.action=action} /\
      HT.step_reads_from initial_received action /\
      (transport <==> not (HT.write_complete action)) /\
      (all_continuing ==> HT.continuing action /\ HT.write_complete action))
  ensures io_outputs d initial_received before after history final_history 'buffered 'buffered_len
    1 transport all_continuing

ghost fn io_record_live
  (d:DS.top_driver) (#initial_received:B.bytes)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace) (#action:HT.action)
  (all_continuing:bool)
  requires BN.received_indexed (DS.top_driver_as_buffered d) after 'buffered 'buffered_len
      (HT.step_received initial_received action) **
    pure (HT.valid {HT.before=before; HT.after=after; HT.history=history;
        HT.final_history=final_history; HT.action=action} /\
      HT.step_reads_from initial_received action /\
      HT.write_complete action /\ (all_continuing ==> HT.continuing action))
  ensures io_outputs d initial_received before after history final_history 'buffered 'buffered_len
    1 false all_continuing

ghost fn io_resume
  (d:DS.top_driver) (#initial_received:B.bytes)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace) (budget:nat)
  requires io_outputs d initial_received before after history final_history 'buffered 'buffered_len budget false true
  returns steps:Ghost.erased (list HT.step)
  ensures BN.received_indexed (DS.top_driver_as_buffered d) after 'buffered 'buffered_len
      (HT.received initial_received (Ghost.reveal steps)) **
    pure (O.execution before after history final_history budget false true (Ghost.reveal steps) /\
      HT.reads_from initial_received (Ghost.reveal steps))

ghost fn io_join
  (d:DS.top_driver) (#initial_received:B.bytes) (#left:list HT.step)
  (#before:CS.connection_state) (#middle:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#midway:RT.trace) (#final_history:RT.trace)
  (left_budget right_budget budget:nat) (transport all_continuing:bool)
  requires io_outputs d (HT.received initial_received left) middle after midway final_history
      'buffered 'buffered_len right_budget transport all_continuing **
    pure (O.execution before middle history midway left_budget false true left /\
      HT.reads_from initial_received left /\ left_budget + right_budget <= budget)
  ensures io_outputs d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing
