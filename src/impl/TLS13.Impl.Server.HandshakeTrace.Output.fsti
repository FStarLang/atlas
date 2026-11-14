module TLS13.Impl.Server.HandshakeTrace.Output

#lang-pulse

open Pulse.Lib.Pervasives

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module CI = Common.ChannelImplementation
module DS = TLS13.Impl.Server.Driver.State
module HT = TLS13.Impl.Server.HandshakeTrace
module RT = TLS13.Crypto.RandomTrace
module MR = Pulse.Lib.MonotonicGhostRef
module L = FStar.List.Tot

let execution (before after:CS.connection_state) (identity secret:B.bytes)
  (budget:nat) (transport all_continuing:bool) (draws:RT.trace) (steps:list HT.step) : prop =
  HT.follows identity secret before after steps /\ HT.ordered steps /\
  L.length steps <= budget /\ draws == HT.draws steps /\
  (transport <==> not (HT.complete steps)) /\
  (all_continuing ==> HT.successful steps)

let outputs (hist:MR.mref CI.io_history_preorder)
  (before after:CS.connection_state) (identity secret:B.bytes)
  (budget:nat) (transport all_continuing:bool) (draws:RT.trace) : slprop =
  exists* received sent.
    MR.snapshot hist (DS.server_driver_history received sent) **
    pure (exists (steps:list HT.step).
      execution before after identity secret budget transport all_continuing draws steps /\
      sent == HT.sent before.CS.cs_wire_log.CL.raw_sent steps)

ghost fn empty
  (d:DS.buffered_driver) (#st:CS.connection_state) (#identity:B.bytes) (#secret:B.bytes)
  (budget:nat) (all_continuing:bool)
  requires DS.buffered_driver_exactly d st 'certificate_chain 'credential_identity 'buffered 'buffered_len
  ensures DS.buffered_driver_exactly d st 'certificate_chain 'credential_identity 'buffered 'buffered_len **
    outputs d.DS.buffered_driver_tcp_history st st identity secret budget false all_continuing []

ghost fn record
  (hist:MR.mref CI.io_history_preorder) (#s:HT.step) (#identity:B.bytes) (#secret:B.bytes)
  (#received:B.bytes)
  (transport all_continuing:bool)
  requires MR.snapshot hist
    (DS.server_driver_history received (HT.step_sent s.HT.before.CS.cs_wire_log.CL.raw_sent s.HT.action)) **
    pure (HT.valid identity secret s /\
      (transport <==> not (HT.write_complete s.HT.action)) /\
      (all_continuing ==> HT.continuing s.HT.action /\ HT.write_complete s.HT.action))
  ensures outputs hist s.HT.before s.HT.after identity secret 1 transport all_continuing
    (HT.step_draws s.HT.action)

ghost fn record_live
  (d:DS.buffered_driver) (#s:HT.step) (#identity:B.bytes) (#secret:B.bytes)
  (all_continuing:bool)
  requires DS.buffered_driver_exactly d s.HT.after 'certificate_chain 'credential_identity 'buffered 'buffered_len **
    pure (HT.valid identity secret s /\ HT.write_complete s.HT.action /\
      (all_continuing ==> HT.continuing s.HT.action))
  ensures DS.buffered_driver_exactly d s.HT.after 'certificate_chain 'credential_identity 'buffered 'buffered_len **
    outputs d.DS.buffered_driver_tcp_history s.HT.before s.HT.after identity secret 1 false all_continuing
      (HT.step_draws s.HT.action)

ghost fn join
  (hist:MR.mref CI.io_history_preorder)
  (#before:CS.connection_state) (#middle:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#first:RT.trace) (#rest:RT.trace)
  (left_budget right_budget budget:nat) (transport all_continuing:bool)
  requires outputs hist before middle identity secret left_budget false true first **
    outputs hist middle after identity secret right_budget transport all_continuing rest **
    pure (left_budget + right_budget <= budget)
  ensures outputs hist before after identity secret budget transport all_continuing (L.append first rest)

ghost fn widen
  (hist:MR.mref CI.io_history_preorder)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#draws:RT.trace)
  (small large:nat) (transport old_continuing new_continuing:bool)
  requires outputs hist before after identity secret small transport old_continuing draws **
    pure (small <= large /\ (new_continuing ==> old_continuing))
  ensures outputs hist before after identity secret large transport new_continuing draws
