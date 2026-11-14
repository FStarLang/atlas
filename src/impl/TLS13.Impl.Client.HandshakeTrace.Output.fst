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
module Seq = FStar.Seq
module ID = FStar.IndefiniteDescription

ghost fn close
  (hist:MR.mref CI.io_history_preorder) (#steps:list HT.step)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace) (#received:B.bytes) (#sent:B.bytes)
  (budget:nat) (transport all_continuing:bool)
  requires MR.snapshot hist (DS.wire_history received sent) **
    pure (execution before after history final_history budget transport all_continuing steps /\
      sent == HT.sent before.CS.cs_wire_log.CL.raw_sent steps)
  ensures outputs hist before after history final_history budget transport all_continuing
{
  FStar.Classical.exists_intro
    (fun (events:list HT.step) ->
      execution before after history final_history budget transport all_continuing events /\
      sent == HT.sent before.CS.cs_wire_log.CL.raw_sent events) steps;
  fold (outputs hist before after history final_history budget transport all_continuing);
}

ghost fn empty
  (d:DS.top_driver) (#st:CS.connection_state) (#history:RT.trace)
  (budget:nat) (all_continuing:bool)
  requires DS.top_driver_exactly d st 'buffered 'buffered_len
  ensures DS.top_driver_exactly d st 'buffered 'buffered_len **
    outputs d.DS.top_driver_core.DS.driver_tcp_history st st history history budget false all_continuing
{
  unfold (DS.top_driver_exactly d st 'buffered 'buffered_len);
  unfold (DS.driver_exactly d.DS.top_driver_core st 'buffered 'buffered_len);
  unfold (DS.buffered_driver_exactly (DS.driver_as_buffered d.DS.top_driver_core) st 'buffered 'buffered_len);
  with model received committed sent.
    assert (DS.buffered_driver_indexed (DS.driver_as_buffered d.DS.top_driver_core)
      st 'buffered 'buffered_len model received committed sent);
  unfold (DS.buffered_driver_indexed (DS.driver_as_buffered d.DS.top_driver_core)
    st 'buffered 'buffered_len model received committed sent);
  Seq.lemma_eq_elim sent st.CS.cs_wire_log.CL.raw_sent;
  MR.take_snapshot d.DS.top_driver_core.DS.driver_tcp_history (DS.wire_history received sent);
  fold (DS.buffered_driver_indexed (DS.driver_as_buffered d.DS.top_driver_core)
    st 'buffered 'buffered_len model received committed sent);
  fold (DS.buffered_driver_exactly (DS.driver_as_buffered d.DS.top_driver_core) st 'buffered 'buffered_len);
  fold (DS.driver_exactly d.DS.top_driver_core st 'buffered 'buffered_len);
  fold (DS.top_driver_exactly d st 'buffered 'buffered_len);
  close d.DS.top_driver_core.DS.driver_tcp_history #[] #st #st #history #history #received #sent
    budget false all_continuing;
}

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
{
  let s = { HT.before = before; HT.after = after; HT.history = history;
    HT.final_history = final_history; HT.action = action };
  HT.single s;
  close hist #[s] #before #after #history #final_history #received
    #(HT.step_sent before.CS.cs_wire_log.CL.raw_sent action) 1 transport all_continuing;
}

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
{
  HT.step_sent_complete { HT.before = before; HT.after = after; HT.history = history;
    HT.final_history = final_history; HT.action = action };
  unfold (DS.top_driver_exactly d after 'buffered 'buffered_len);
  unfold (DS.driver_exactly d.DS.top_driver_core after 'buffered 'buffered_len);
  unfold (DS.buffered_driver_exactly (DS.driver_as_buffered d.DS.top_driver_core) after 'buffered 'buffered_len);
  with model received committed sent.
    assert (DS.buffered_driver_indexed (DS.driver_as_buffered d.DS.top_driver_core)
      after 'buffered 'buffered_len model received committed sent);
  unfold (DS.buffered_driver_indexed (DS.driver_as_buffered d.DS.top_driver_core)
    after 'buffered 'buffered_len model received committed sent);
  Seq.lemma_eq_elim sent after.CS.cs_wire_log.CL.raw_sent;
  MR.take_snapshot d.DS.top_driver_core.DS.driver_tcp_history (DS.wire_history received sent);
  rewrite (MR.snapshot d.DS.top_driver_core.DS.driver_tcp_history (DS.wire_history received sent))
    as (MR.snapshot d.DS.top_driver_core.DS.driver_tcp_history
      (DS.wire_history received (HT.step_sent before.CS.cs_wire_log.CL.raw_sent action)));
  fold (DS.buffered_driver_indexed (DS.driver_as_buffered d.DS.top_driver_core)
    after 'buffered 'buffered_len model received committed sent);
  fold (DS.buffered_driver_exactly (DS.driver_as_buffered d.DS.top_driver_core) after 'buffered 'buffered_len);
  fold (DS.driver_exactly d.DS.top_driver_core after 'buffered 'buffered_len);
  fold (DS.top_driver_exactly d after 'buffered 'buffered_len);
  record d.DS.top_driver_core.DS.driver_tcp_history #before #after #history #final_history #action #received
    false all_continuing;
}

ghost fn summarize
  (hist:MR.mref CI.io_history_preorder)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (budget:nat) (transport all_continuing:bool)
  requires outputs hist before after history final_history budget transport all_continuing
  ensures pure (exists (steps:list HT.step).
    execution before after history final_history budget transport all_continuing steps)
{
  unfold (outputs hist before after history final_history budget transport all_continuing);
}

ghost fn join
  (hist:MR.mref CI.io_history_preorder)
  (#before:CS.connection_state) (#middle:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#midway:RT.trace) (#final_history:RT.trace)
  (left_budget right_budget budget:nat) (transport all_continuing:bool)
  requires outputs hist before middle history midway left_budget false true **
    outputs hist middle after midway final_history right_budget transport all_continuing **
    pure (left_budget + right_budget <= budget)
  ensures outputs hist before after history final_history budget transport all_continuing
{
  summarize hist #before #middle #history #midway left_budget false true;
  let left = ID.indefinite_description_ghost (list HT.step)
    (fun steps -> execution before middle history midway left_budget false true steps);
  unfold (outputs hist middle after midway final_history right_budget transport all_continuing);
  with received sent. assert (MR.snapshot hist (DS.wire_history received sent));
  let right = ID.indefinite_description_ghost (list HT.step)
    (fun steps -> execution middle after midway final_history right_budget transport all_continuing steps /\
      sent == HT.sent middle.CS.cs_wire_log.CL.raw_sent steps);
  HT.append before middle after history midway final_history left right;
  HT.sent_complete before middle history midway left;
  HT.sent_append before.CS.cs_wire_log.CL.raw_sent left right;
  close hist #(L.append left right) #before #after #history #final_history #received #sent
    budget transport all_continuing;
}

ghost fn widen
  (hist:MR.mref CI.io_history_preorder)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (small large:nat) (transport old_continuing new_continuing:bool)
  requires outputs hist before after history final_history small transport old_continuing **
    pure (small <= large /\ (new_continuing ==> old_continuing))
  ensures outputs hist before after history final_history large transport new_continuing
{
  unfold (outputs hist before after history final_history small transport old_continuing);
  with received sent. assert (MR.snapshot hist (DS.wire_history received sent));
  let steps = ID.indefinite_description_ghost (list HT.step)
    (fun steps -> execution before after history final_history small transport old_continuing steps /\
      sent == HT.sent before.CS.cs_wire_log.CL.raw_sent steps);
  close hist #steps #before #after #history #final_history #received #sent large transport new_continuing;
}
