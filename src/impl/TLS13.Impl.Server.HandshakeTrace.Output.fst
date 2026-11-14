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
module Seq = FStar.Seq
module ID = FStar.IndefiniteDescription

ghost fn close
  (hist:MR.mref CI.io_history_preorder) (#steps:list HT.step)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#draws:RT.trace)
  (#received:B.bytes) (#sent:B.bytes)
  (budget:nat) (transport all_continuing:bool)
  requires MR.snapshot hist (DS.server_driver_history received sent) **
    pure (execution before after identity secret budget transport all_continuing draws steps /\
      sent == HT.sent before.CS.cs_wire_log.CL.raw_sent steps)
  ensures outputs hist before after identity secret budget transport all_continuing draws
{
  FStar.Classical.exists_intro
    (fun (events:list HT.step) ->
      execution before after identity secret budget transport all_continuing draws events /\
      sent == HT.sent before.CS.cs_wire_log.CL.raw_sent events)
    steps;
  fold (outputs hist before after identity secret budget transport all_continuing draws);
}

ghost fn empty
  (d:DS.buffered_driver) (#st:CS.connection_state) (#identity:B.bytes) (#secret:B.bytes)
  (budget:nat) (all_continuing:bool)
  requires DS.buffered_driver_exactly d st 'certificate_chain 'credential_identity 'buffered 'buffered_len
  ensures DS.buffered_driver_exactly d st 'certificate_chain 'credential_identity 'buffered 'buffered_len **
    outputs d.DS.buffered_driver_tcp_history st st identity secret budget false all_continuing []
{
  unfold (DS.buffered_driver_exactly d st 'certificate_chain 'credential_identity 'buffered 'buffered_len);
  with model received committed sent.
    assert (DS.buffered_driver_indexed d st 'certificate_chain 'credential_identity
      'buffered 'buffered_len model received committed sent);
  unfold (DS.buffered_driver_indexed d st 'certificate_chain 'credential_identity
    'buffered 'buffered_len model received committed sent);
  Seq.lemma_eq_elim sent st.CS.cs_wire_log.CL.raw_sent;
  MR.take_snapshot d.DS.buffered_driver_tcp_history (DS.server_driver_history received sent);
  rewrite (MR.snapshot d.DS.buffered_driver_tcp_history (DS.server_driver_history received sent))
    as (MR.snapshot d.DS.buffered_driver_tcp_history
      (DS.server_driver_history received (HT.sent st.CS.cs_wire_log.CL.raw_sent [])));
  fold (DS.buffered_driver_indexed d st 'certificate_chain 'credential_identity
    'buffered 'buffered_len model received committed sent);
  fold (DS.buffered_driver_exactly d st 'certificate_chain 'credential_identity 'buffered 'buffered_len);
  close d.DS.buffered_driver_tcp_history #[] #st #st #identity #secret #[]
    #received #(HT.sent st.CS.cs_wire_log.CL.raw_sent []) budget false all_continuing;
}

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
{
  HT.single identity secret s;
  rewrite (MR.snapshot hist
    (DS.server_driver_history received (HT.step_sent s.HT.before.CS.cs_wire_log.CL.raw_sent s.HT.action)))
    as (MR.snapshot hist
      (DS.server_driver_history received (HT.sent s.HT.before.CS.cs_wire_log.CL.raw_sent [s])));
  close hist #[s] #s.HT.before #s.HT.after #identity #secret #(HT.step_draws s.HT.action)
    #received #(HT.sent s.HT.before.CS.cs_wire_log.CL.raw_sent [s]) 1 transport all_continuing;
}

ghost fn record_live
  (d:DS.buffered_driver) (#s:HT.step) (#identity:B.bytes) (#secret:B.bytes)
  (all_continuing:bool)
  requires DS.buffered_driver_exactly d s.HT.after 'certificate_chain 'credential_identity 'buffered 'buffered_len **
    pure (HT.valid identity secret s /\ HT.write_complete s.HT.action /\
      (all_continuing ==> HT.continuing s.HT.action))
  ensures DS.buffered_driver_exactly d s.HT.after 'certificate_chain 'credential_identity 'buffered 'buffered_len **
    outputs d.DS.buffered_driver_tcp_history s.HT.before s.HT.after identity secret 1 false all_continuing
      (HT.step_draws s.HT.action)
{
  HT.step_sent_complete identity secret s;
  unfold (DS.buffered_driver_exactly d s.HT.after 'certificate_chain 'credential_identity 'buffered 'buffered_len);
  with model received committed sent.
    assert (DS.buffered_driver_indexed d s.HT.after 'certificate_chain 'credential_identity
      'buffered 'buffered_len model received committed sent);
  unfold (DS.buffered_driver_indexed d s.HT.after 'certificate_chain 'credential_identity
    'buffered 'buffered_len model received committed sent);
  Seq.lemma_eq_elim sent s.HT.after.CS.cs_wire_log.CL.raw_sent;
  MR.take_snapshot d.DS.buffered_driver_tcp_history (DS.server_driver_history received sent);
  rewrite (MR.snapshot d.DS.buffered_driver_tcp_history (DS.server_driver_history received sent))
    as (MR.snapshot d.DS.buffered_driver_tcp_history
      (DS.server_driver_history received (HT.step_sent s.HT.before.CS.cs_wire_log.CL.raw_sent s.HT.action)));
  fold (DS.buffered_driver_indexed d s.HT.after 'certificate_chain 'credential_identity
    'buffered 'buffered_len model received committed sent);
  fold (DS.buffered_driver_exactly d s.HT.after 'certificate_chain 'credential_identity 'buffered 'buffered_len);
  record d.DS.buffered_driver_tcp_history #s #identity #secret #received false all_continuing;
}

ghost fn summarize
  (hist:MR.mref CI.io_history_preorder)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#draws:RT.trace)
  (budget:nat) (transport all_continuing:bool)
  requires outputs hist before after identity secret budget transport all_continuing draws
  ensures pure (exists (steps:list HT.step).
    execution before after identity secret budget transport all_continuing draws steps)
{
  unfold (outputs hist before after identity secret budget transport all_continuing draws);
}

ghost fn join
  (hist:MR.mref CI.io_history_preorder)
  (#before:CS.connection_state) (#middle:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#first:RT.trace) (#rest:RT.trace)
  (left_budget right_budget budget:nat) (transport all_continuing:bool)
  requires outputs hist before middle identity secret left_budget false true first **
    outputs hist middle after identity secret right_budget transport all_continuing rest **
    pure (left_budget + right_budget <= budget)
  ensures outputs hist before after identity secret budget transport all_continuing (L.append first rest)
{
  summarize hist #before #middle #identity #secret #first left_budget false true;
  let left = ID.indefinite_description_ghost (list HT.step)
    (fun steps -> execution before middle identity secret left_budget false true first steps);
  unfold (outputs hist middle after identity secret right_budget transport all_continuing rest);
  with received sent.
    assert (MR.snapshot hist (DS.server_driver_history received sent));
  let right = ID.indefinite_description_ghost (list HT.step)
    (fun steps -> execution middle after identity secret right_budget transport all_continuing rest steps /\
      sent == HT.sent middle.CS.cs_wire_log.CL.raw_sent steps);
  HT.append identity secret before middle after left right;
  HT.sent_complete identity secret before middle left;
  HT.sent_append before.CS.cs_wire_log.CL.raw_sent left right;
  close hist #(L.append left right) #before #after #identity #secret #(L.append first rest)
    #received #sent budget transport all_continuing;
}

ghost fn widen
  (hist:MR.mref CI.io_history_preorder)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#draws:RT.trace)
  (small large:nat) (transport old_continuing new_continuing:bool)
  requires outputs hist before after identity secret small transport old_continuing draws **
    pure (small <= large /\ (new_continuing ==> old_continuing))
  ensures outputs hist before after identity secret large transport new_continuing draws
{
  unfold (outputs hist before after identity secret small transport old_continuing draws);
  with received sent.
    assert (MR.snapshot hist (DS.server_driver_history received sent));
  let steps = ID.indefinite_description_ghost (list HT.step)
    (fun steps -> execution before after identity secret small transport old_continuing draws steps /\
      sent == HT.sent before.CS.cs_wire_log.CL.raw_sent steps);
  close hist #steps #before #after #identity #secret #draws #received #sent large transport new_continuing;
}
