module TLS13.Impl.Client.HandshakeTrace.Output

#lang-pulse

open Pulse.Lib.Pervasives

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module CI = Common.ChannelImplementation
module DS = TLS13.Impl.Client.Driver.State
module HT = TLS13.Impl.Client.HandshakeTrace
module RT = TLS13.Crypto.RandomTrace
module MR = Pulse.Lib.MonotonicGhostRef
module L = FStar.List.Tot

let execution (before after:CS.connection_state) (history final_history:RT.trace)
  (budget:nat) (transport all_continuing:bool) (steps:list HT.step) : prop =
  HT.follows before after history final_history steps /\ HT.ordered steps /\
  L.length steps <= budget /\ (transport <==> not (HT.complete steps)) /\
  (all_continuing ==> HT.successful steps)

let outputs (hist:MR.mref CI.io_history_preorder)
  (before after:CS.connection_state) (history final_history:RT.trace)
  (budget:nat) (transport all_continuing:bool) : slprop =
  exists* received sent.
    MR.snapshot hist (DS.wire_history received sent) **
    pure (exists (steps:list HT.step).
      execution before after history final_history budget transport all_continuing steps /\
      sent == HT.sent before.CS.cs_wire_log.CL.raw_sent steps)

ghost fn empty
  (d:DS.top_driver) (#st:CS.connection_state) (#history:RT.trace)
  (budget:nat) (all_continuing:bool)
  requires DS.top_driver_exactly d st 'buffered 'buffered_len
  ensures DS.top_driver_exactly d st 'buffered 'buffered_len **
    outputs d.DS.top_driver_core.DS.driver_tcp_history st st history history budget false all_continuing

ghost fn record
  (hist:MR.mref CI.io_history_preorder)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace) (#action:HT.action) (#received:B.bytes)
  (transport all_continuing:bool)
  requires MR.snapshot hist
    (DS.wire_history received (HT.step_sent before.CS.cs_wire_log.CL.raw_sent action)) **
    pure (HT.valid { HT.before = before; HT.after = after; HT.history = history;
        HT.final_history = final_history; HT.action = action } /\
      (transport <==> not (HT.write_complete action)) /\
      (all_continuing ==> HT.continuing action /\ HT.write_complete action))
  ensures outputs hist before after history final_history 1 transport all_continuing

ghost fn record_live
  (d:DS.top_driver)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace) (#action:HT.action)
  (all_continuing:bool)
  requires DS.top_driver_exactly d after 'buffered 'buffered_len **
    pure (HT.valid { HT.before = before; HT.after = after; HT.history = history;
        HT.final_history = final_history; HT.action = action } /\
      HT.write_complete action /\ (all_continuing ==> HT.continuing action))
  ensures DS.top_driver_exactly d after 'buffered 'buffered_len **
    outputs d.DS.top_driver_core.DS.driver_tcp_history before after history final_history 1 false all_continuing

ghost fn join
  (hist:MR.mref CI.io_history_preorder)
  (#before:CS.connection_state) (#middle:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#midway:RT.trace) (#final_history:RT.trace)
  (left_budget right_budget budget:nat) (transport all_continuing:bool)
  requires outputs hist before middle history midway left_budget false true **
    outputs hist middle after midway final_history right_budget transport all_continuing **
    pure (left_budget + right_budget <= budget)
  ensures outputs hist before after history final_history budget transport all_continuing

ghost fn widen
  (hist:MR.mref CI.io_history_preorder)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (small large:nat) (transport old_continuing new_continuing:bool)
  requires outputs hist before after history final_history small transport old_continuing **
    pure (small <= large /\ (new_continuing ==> old_continuing))
  ensures outputs hist before after history final_history large transport new_continuing
