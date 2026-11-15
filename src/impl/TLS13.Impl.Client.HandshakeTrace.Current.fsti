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
