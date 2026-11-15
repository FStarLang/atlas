module TLS13.Impl.Server.HandshakeTrace.Current

#lang-pulse

open Pulse.Lib.Pervasives

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module DS = TLS13.Impl.Server.Driver.State
module I = TLS13.Impl.Server.Driver.Interrupted
module HT = TLS13.Impl.Server.HandshakeTrace
module O = TLS13.Impl.Server.HandshakeTrace.Output
module RT = TLS13.Crypto.RandomTrace
module SZ = FStar.SizeT
module L = FStar.List.Tot

let outputs (d:DS.buffered_driver) (before after:CS.connection_state)
  (certificate_chain identity secret:B.bytes) (buffered:B.bytes) (buffered_len:SZ.t)
  (budget:nat) (transport all_continuing:bool) (draws:RT.trace) : slprop =
  exists* (steps:list HT.step).
    I.after_write_sent (not transport) d after certificate_chain identity
      buffered buffered_len (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) **
    pure (O.execution before after identity secret budget transport all_continuing draws steps)

ghost fn empty
  (d:DS.buffered_driver) (#st:CS.connection_state) (#identity:B.bytes) (#secret:B.bytes)
  (budget:nat) (all_continuing:bool)
  requires DS.buffered_driver_exactly d st 'certificate_chain identity 'buffered 'buffered_len
  ensures outputs d st st 'certificate_chain identity secret 'buffered 'buffered_len
    budget false all_continuing []

ghost fn record
  (d:DS.buffered_driver) (#s:HT.step) (#identity:B.bytes) (#secret:B.bytes)
  (transport all_continuing:bool)
  requires I.after_write_sent (not transport) d s.HT.after 'certificate_chain identity
      'buffered 'buffered_len (HT.step_sent s.HT.before.CS.cs_wire_log.CL.raw_sent s.HT.action) **
    pure (HT.valid identity secret s /\
      (transport <==> not (HT.write_complete s.HT.action)) /\
      (all_continuing ==> HT.continuing s.HT.action /\ HT.write_complete s.HT.action))
  ensures outputs d s.HT.before s.HT.after 'certificate_chain identity secret 'buffered 'buffered_len
    1 transport all_continuing (HT.step_draws s.HT.action)

ghost fn record_live
  (d:DS.buffered_driver) (#s:HT.step) (#identity:B.bytes) (#secret:B.bytes)
  (all_continuing:bool)
  requires DS.buffered_driver_exactly d s.HT.after 'certificate_chain identity 'buffered 'buffered_len **
    pure (HT.valid identity secret s /\ HT.write_complete s.HT.action /\
      (all_continuing ==> HT.continuing s.HT.action))
  ensures outputs d s.HT.before s.HT.after 'certificate_chain identity secret 'buffered 'buffered_len
    1 false all_continuing (HT.step_draws s.HT.action)

ghost fn resume
  (d:DS.buffered_driver) (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#draws:RT.trace) (budget:nat)
  requires outputs d before after 'certificate_chain identity secret 'buffered 'buffered_len
    budget false true draws
  ensures DS.buffered_driver_exactly d after 'certificate_chain identity 'buffered 'buffered_len **
    pure (exists (steps:list HT.step).
      O.execution before after identity secret budget false true draws steps)

ghost fn join
  (d:DS.buffered_driver)
  (#before:CS.connection_state) (#middle:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#first:RT.trace) (#rest:RT.trace)
  (left_budget right_budget budget:nat) (transport all_continuing:bool)
  requires outputs d middle after 'certificate_chain identity secret 'buffered 'buffered_len
      right_budget transport all_continuing rest **
    pure ((exists (steps:list HT.step).
      O.execution before middle identity secret left_budget false true first steps) /\
      left_budget + right_budget <= budget)
  ensures outputs d before after 'certificate_chain identity secret 'buffered 'buffered_len
    budget transport all_continuing (L.append first rest)

ghost fn widen
  (d:DS.buffered_driver) (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#draws:RT.trace)
  (small large:nat) (transport old_continuing new_continuing:bool)
  requires outputs d before after 'certificate_chain identity secret 'buffered 'buffered_len
      small transport old_continuing draws **
    pure (small <= large /\ (new_continuing ==> old_continuing))
  ensures outputs d before after 'certificate_chain identity secret 'buffered 'buffered_len
    large transport new_continuing draws

ghost fn observe
  (d:DS.buffered_driver) (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#draws:RT.trace)
  (budget:nat) (transport all_continuing:bool)
  requires outputs d before after 'certificate_chain identity secret 'buffered 'buffered_len
    budget transport all_continuing draws
  ensures I.after_write (not transport) d after 'certificate_chain identity 'buffered 'buffered_len **
    O.outputs d.DS.buffered_driver_tcp_history before after identity secret
      budget transport all_continuing draws
