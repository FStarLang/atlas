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
module MR = Pulse.Lib.MonotonicGhostRef
module Seq = FStar.Seq
module L = FStar.List.Tot
module ID = FStar.IndefiniteDescription

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

ghost fn close
  (d:DS.top_driver) (#steps:list HT.step)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (budget:nat) (transport all_continuing:bool)
  requires I.after_write_sent (not transport) (DS.top_driver_as_buffered d)
      after 'buffered 'buffered_len (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) **
    pure (O.execution before after history final_history budget transport all_continuing steps)
  ensures outputs d before after history final_history 'buffered 'buffered_len budget transport all_continuing
{
  introduce exists* (events:list HT.step).
    I.after_write_sent (not transport) (DS.top_driver_as_buffered d)
      after 'buffered 'buffered_len (HT.sent before.CS.cs_wire_log.CL.raw_sent events) **
    pure (O.execution before after history final_history budget transport all_continuing events)
    with steps;
  fold (outputs d before after history final_history 'buffered 'buffered_len budget transport all_continuing);
}

ghost fn empty
  (d:DS.top_driver) (#st:CS.connection_state) (#history:RT.trace)
  (budget:nat) (all_continuing:bool)
  requires DS.top_driver_exactly d st 'buffered 'buffered_len
  ensures outputs d st st history history 'buffered 'buffered_len budget false all_continuing
{
  I.from_top d;
  rewrite (I.after_write_sent true (DS.top_driver_as_buffered d)
    st 'buffered 'buffered_len st.CS.cs_wire_log.CL.raw_sent)
    as (I.after_write_sent true (DS.top_driver_as_buffered d) st 'buffered 'buffered_len
      (HT.sent st.CS.cs_wire_log.CL.raw_sent []));
  close d #[] #st #st #history #history budget false all_continuing;
}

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
{
  let s = { HT.before = before; HT.after = after; HT.history = history;
    HT.final_history = final_history; HT.action = action };
  HT.single s;
  rewrite (I.after_write_sent (not transport) (DS.top_driver_as_buffered d)
    after 'buffered 'buffered_len (HT.step_sent before.CS.cs_wire_log.CL.raw_sent action))
    as (I.after_write_sent (not transport) (DS.top_driver_as_buffered d)
      after 'buffered 'buffered_len (HT.sent before.CS.cs_wire_log.CL.raw_sent [s]));
  close d #[s] #before #after #history #final_history 1 transport all_continuing;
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
  ensures outputs d before after history final_history 'buffered 'buffered_len 1 false all_continuing
{
  HT.step_sent_complete { HT.before = before; HT.after = after; HT.history = history;
    HT.final_history = final_history; HT.action = action };
  I.from_top d;
  rewrite (I.after_write_sent true (DS.top_driver_as_buffered d)
    after 'buffered 'buffered_len after.CS.cs_wire_log.CL.raw_sent)
    as (I.after_write_sent true (DS.top_driver_as_buffered d)
      after 'buffered 'buffered_len (HT.step_sent before.CS.cs_wire_log.CL.raw_sent action));
  record d #before #after #history #final_history #action false all_continuing;
}

ghost fn resume
  (d:DS.top_driver)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace) (budget:nat)
  requires outputs d before after history final_history 'buffered 'buffered_len budget false true
  ensures DS.top_driver_exactly d after 'buffered 'buffered_len **
    pure (exists (steps:list HT.step).
      O.execution before after history final_history budget false true steps)
{
  unfold (outputs d before after history final_history 'buffered 'buffered_len budget false true);
  with steps. _;
  I.forget_sent (DS.top_driver_as_buffered d) true;
  I.top_write d true;
  I.resume_top d true;
  FStar.Classical.exists_intro
    (fun (events:list HT.step) -> O.execution before after history final_history budget false true events) steps;
}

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
{
  let left = ID.indefinite_description_ghost (list HT.step)
    (fun steps -> O.execution before middle history midway left_budget false true steps);
  unfold (outputs d middle after midway final_history 'buffered 'buffered_len right_budget transport all_continuing);
  with right. _;
  HT.append before middle after history midway final_history left right;
  HT.sent_complete before middle history midway left;
  HT.sent_append before.CS.cs_wire_log.CL.raw_sent left right;
  rewrite (I.after_write_sent (not transport) (DS.top_driver_as_buffered d)
    after 'buffered 'buffered_len (HT.sent middle.CS.cs_wire_log.CL.raw_sent right))
    as (I.after_write_sent (not transport) (DS.top_driver_as_buffered d)
      after 'buffered 'buffered_len (HT.sent before.CS.cs_wire_log.CL.raw_sent (L.append left right)));
  close d #(L.append left right) #before #after #history #final_history budget transport all_continuing;
}

ghost fn widen
  (d:DS.top_driver)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (small large:nat) (transport old_continuing new_continuing:bool)
  requires outputs d before after history final_history 'buffered 'buffered_len small transport old_continuing **
    pure (small <= large /\ (new_continuing ==> old_continuing))
  ensures outputs d before after history final_history 'buffered 'buffered_len large transport new_continuing
{
  unfold (outputs d before after history final_history 'buffered 'buffered_len small transport old_continuing);
  with steps. _;
  close d #steps #before #after #history #final_history large transport new_continuing;
}

ghost fn snapshot_indexed (d:DS.buffered_driver) (complete:bool)
  requires I.settled_indexed complete d 'st 'buffered 'buffered_len 'model 'received 'committed 'sent
  ensures I.settled_indexed complete d 'st 'buffered 'buffered_len 'model 'received 'committed 'sent **
    MR.snapshot d.DS.buffered_driver_tcp_history (DS.wire_history 'received 'sent)
{
  if complete {
    rewrite (I.settled_indexed complete d 'st 'buffered 'buffered_len 'model 'received 'committed 'sent)
      as (I.settled_indexed true d 'st 'buffered 'buffered_len 'model 'received 'committed 'sent);
    unfold (I.settled_indexed true d 'st 'buffered 'buffered_len 'model 'received 'committed 'sent);
    unfold (DS.buffered_driver_indexed d 'st 'buffered 'buffered_len 'model 'received 'committed 'sent);
    MR.take_snapshot d.DS.buffered_driver_tcp_history (DS.wire_history 'received 'sent);
    fold (DS.buffered_driver_indexed d 'st 'buffered 'buffered_len 'model 'received 'committed 'sent);
    fold (I.settled_indexed true d 'st 'buffered 'buffered_len 'model 'received 'committed 'sent);
    rewrite (I.settled_indexed true d 'st 'buffered 'buffered_len 'model 'received 'committed 'sent)
      as (I.settled_indexed complete d 'st 'buffered 'buffered_len 'model 'received 'committed 'sent)
  } else {
    rewrite (I.settled_indexed complete d 'st 'buffered 'buffered_len 'model 'received 'committed 'sent)
      as (I.settled_indexed false d 'st 'buffered 'buffered_len 'model 'received 'committed 'sent);
    unfold (I.settled_indexed false d 'st 'buffered 'buffered_len 'model 'received 'committed 'sent);
    unfold (I.indexed d 'st 'buffered 'buffered_len 'model 'received 'committed 'sent);
    MR.take_snapshot d.DS.buffered_driver_tcp_history (DS.wire_history 'received 'sent);
    fold (I.indexed d 'st 'buffered 'buffered_len 'model 'received 'committed 'sent);
    fold (I.settled_indexed false d 'st 'buffered 'buffered_len 'model 'received 'committed 'sent);
    rewrite (I.settled_indexed false d 'st 'buffered 'buffered_len 'model 'received 'committed 'sent)
      as (I.settled_indexed complete d 'st 'buffered 'buffered_len 'model 'received 'committed 'sent)
  }
}

ghost fn observe
  (d:DS.top_driver)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (budget:nat) (transport all_continuing:bool)
  requires outputs d before after history final_history 'buffered 'buffered_len budget transport all_continuing
  ensures I.top_after_write (not transport) d after 'buffered 'buffered_len **
    O.outputs d.DS.top_driver_core.DS.driver_tcp_history
      before after history final_history budget transport all_continuing
{
  unfold (outputs d before after history final_history 'buffered 'buffered_len budget transport all_continuing);
  with steps. _;
  unfold (I.after_write_sent (not transport) (DS.top_driver_as_buffered d)
    after 'buffered 'buffered_len (HT.sent before.CS.cs_wire_log.CL.raw_sent steps));
  with model received committed. _;
  snapshot_indexed (DS.driver_as_buffered d.DS.top_driver_core) (not transport);
  I.package_write (DS.top_driver_as_buffered d) (not transport);
  I.top_write d (not transport);
  FStar.Classical.exists_intro
    (fun (events:list HT.step) ->
      O.execution before after history final_history budget transport all_continuing events /\
      HT.sent before.CS.cs_wire_log.CL.raw_sent steps == HT.sent before.CS.cs_wire_log.CL.raw_sent events) steps;
  fold (O.outputs d.DS.top_driver_core.DS.driver_tcp_history
    before after history final_history budget transport all_continuing);
}

ghost fn io_close
  (d:DS.top_driver) (#initial_received:B.bytes) (#steps:list HT.step)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (budget:nat) (transport all_continuing:bool)
  requires I.settled_indexed (not transport) (DS.driver_as_buffered d.DS.top_driver_core)
      after 'buffered 'buffered_len 'model (HT.received initial_received steps) 'committed
      (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) **
    pure (O.execution before after history final_history budget transport all_continuing steps /\
      HT.reads_from initial_received steps)
  ensures io_outputs d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing
{
  fold (io_journal d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing steps);
  introduce exists* (events:list HT.step).
    io_journal d initial_received before after history final_history 'buffered 'buffered_len
      budget transport all_continuing events
    with steps;
  fold (io_outputs d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing)
}

ghost fn io_from_live
  (d:DS.top_driver) (#received:B.bytes) (#st:CS.connection_state)
  requires BN.received_indexed (DS.top_driver_as_buffered d) st 'buffered 'buffered_len received
  ensures exists* model committed.
    I.settled_indexed true (DS.driver_as_buffered d.DS.top_driver_core)
      st 'buffered 'buffered_len model received committed st.CS.cs_wire_log.CL.raw_sent
{
  unfold (BN.received_indexed (DS.top_driver_as_buffered d) st 'buffered 'buffered_len received);
  with model committed sent. _;
  unfold (DS.buffered_driver_indexed (DS.driver_as_buffered d.DS.top_driver_core)
    st 'buffered 'buffered_len model received committed sent);
  Seq.lemma_eq_elim sent st.CS.cs_wire_log.CL.raw_sent;
  fold (DS.buffered_driver_indexed (DS.driver_as_buffered d.DS.top_driver_core)
    st 'buffered 'buffered_len model received committed sent);
  fold (I.settled_indexed true (DS.driver_as_buffered d.DS.top_driver_core)
    st 'buffered 'buffered_len model received committed sent);
  rewrite (I.settled_indexed true (DS.driver_as_buffered d.DS.top_driver_core)
    st 'buffered 'buffered_len model received committed sent)
    as (I.settled_indexed true (DS.driver_as_buffered d.DS.top_driver_core)
      st 'buffered 'buffered_len model received committed st.CS.cs_wire_log.CL.raw_sent)
}

ghost fn io_empty
  (d:DS.top_driver) (#initial_received:B.bytes) (#st:CS.connection_state) (#history:RT.trace)
  (budget:nat) (all_continuing:bool)
  requires BN.received_indexed (DS.top_driver_as_buffered d) st 'buffered 'buffered_len initial_received
  ensures io_outputs d initial_received st st history history 'buffered 'buffered_len budget false all_continuing
{
  io_from_live d #initial_received #st;
  with model committed. _;
  io_close d #initial_received #[] #st #st #history #history budget false all_continuing
}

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
{
  let s = { HT.before = before; HT.after = after; HT.history = history;
    HT.final_history = final_history; HT.action = action };
  HT.single s;
  HT.reads_single initial_received s;
  rewrite (I.settled_indexed (not transport) (DS.driver_as_buffered d.DS.top_driver_core)
    after 'buffered 'buffered_len 'model (HT.step_received initial_received action) 'committed
    (HT.step_sent before.CS.cs_wire_log.CL.raw_sent action))
    as (I.settled_indexed (not transport) (DS.driver_as_buffered d.DS.top_driver_core)
      after 'buffered 'buffered_len 'model (HT.received initial_received [s]) 'committed
      (HT.sent before.CS.cs_wire_log.CL.raw_sent [s]));
  fold (io_journal d initial_received before after history final_history 'buffered 'buffered_len
    1 transport all_continuing [s]);
  rewrite (io_journal d initial_received before after history final_history 'buffered 'buffered_len
    1 transport all_continuing [s])
    as (io_journal d initial_received before after history final_history 'buffered 'buffered_len
      1 transport all_continuing
      [{HT.before=before; HT.after=after; HT.history=history; HT.final_history=final_history; HT.action=action}])
}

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
{
  HT.step_sent_complete { HT.before = before; HT.after = after; HT.history = history;
    HT.final_history = final_history; HT.action = action };
  io_from_live d #(HT.step_received initial_received action) #after;
  with model committed. _;
  rewrite (I.settled_indexed true (DS.driver_as_buffered d.DS.top_driver_core)
    after 'buffered 'buffered_len model (HT.step_received initial_received action) committed
    after.CS.cs_wire_log.CL.raw_sent)
    as (I.settled_indexed true (DS.driver_as_buffered d.DS.top_driver_core)
      after 'buffered 'buffered_len model (HT.step_received initial_received action) committed
      (HT.step_sent before.CS.cs_wire_log.CL.raw_sent action));
  io_record_named d #initial_received #before #after #history #final_history #action false all_continuing
}

ghost fn io_resume_named
  (d:DS.top_driver) (#initial_received:B.bytes) (#steps:list HT.step)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace) (budget:nat)
  requires io_journal d initial_received before after history final_history 'buffered 'buffered_len budget false true steps
  ensures BN.received_indexed (DS.top_driver_as_buffered d) after 'buffered 'buffered_len
      (HT.received initial_received steps) **
    pure (O.execution before after history final_history budget false true steps /\
      HT.reads_from initial_received steps)
{
  unfold (io_journal d initial_received before after history final_history 'buffered 'buffered_len budget false true steps);
  with model committed. _;
  unfold (I.settled_indexed true (DS.driver_as_buffered d.DS.top_driver_core)
    after 'buffered 'buffered_len model (HT.received initial_received steps) committed
    (HT.sent before.CS.cs_wire_log.CL.raw_sent steps));
  fold (BN.received_indexed (DS.top_driver_as_buffered d) after 'buffered 'buffered_len
    (HT.received initial_received steps))
}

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
    budget transport all_continuing (L.append left right)
{
  unfold (io_journal d (HT.received initial_received left) middle after midway final_history
    'buffered 'buffered_len right_budget transport all_continuing right);
  with model committed. _;
  HT.append before middle after history midway final_history left right;
  HT.sent_complete before middle history midway left;
  HT.sent_append before.CS.cs_wire_log.CL.raw_sent left right;
  HT.reads_append initial_received left right;
  rewrite (I.settled_indexed (not transport) (DS.driver_as_buffered d.DS.top_driver_core)
    after 'buffered 'buffered_len model (HT.received (HT.received initial_received left) right) committed
    (HT.sent middle.CS.cs_wire_log.CL.raw_sent right))
    as (I.settled_indexed (not transport) (DS.driver_as_buffered d.DS.top_driver_core)
      after 'buffered 'buffered_len model (HT.received initial_received (L.append left right)) committed
      (HT.sent before.CS.cs_wire_log.CL.raw_sent (L.append left right)));
  fold (io_journal d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing (L.append left right))
}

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
{
  unfold (io_outputs d initial_received before after history final_history 'buffered 'buffered_len
    small transport old_continuing);
  with steps. _;
  unfold (io_journal d initial_received before after history final_history 'buffered 'buffered_len
    small transport old_continuing steps);
  with model committed. _;
  io_close d #initial_received #steps #before #after #history #final_history large transport new_continuing
}

ghost fn io_forget
  (d:DS.top_driver) (#initial_received:B.bytes)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (budget:nat) (transport all_continuing:bool)
  requires io_outputs d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing
  ensures outputs d before after history final_history 'buffered 'buffered_len budget transport all_continuing
{
  unfold (io_outputs d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing);
  with steps. _;
  unfold (io_journal d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing steps);
  with model committed. _;
  I.package_write_sent (DS.top_driver_as_buffered d) (not transport);
  close d #steps #before #after #history #final_history budget transport all_continuing
}

ghost fn io_name
  (d:DS.top_driver) (#initial_received:B.bytes)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (budget:nat) (transport all_continuing:bool)
  requires io_outputs d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing
  returns result:Ghost.erased (list HT.step)
  ensures io_journal d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing (Ghost.reveal result) **
    pure (O.execution before after history final_history budget transport all_continuing (Ghost.reveal result) /\
      HT.reads_from initial_received (Ghost.reveal result))
{
  unfold (io_outputs d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing);
  with steps. _;
  unfold (io_journal d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing steps);
  with model committed. _;
  fold (io_journal d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing steps);
  Ghost.hide steps
}

ghost fn io_hide
  (d:DS.top_driver) (#initial_received:B.bytes) (#steps:list HT.step)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace)
  (budget:nat) (transport all_continuing:bool)
  requires io_journal d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing steps
  ensures io_outputs d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing
{
  introduce exists* (events:list HT.step).
    io_journal d initial_received before after history final_history 'buffered 'buffered_len
      budget transport all_continuing events
    with steps;
  fold (io_outputs d initial_received before after history final_history 'buffered 'buffered_len
    budget transport all_continuing)
}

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
{
  io_record_named d #initial_received #before #after #history #final_history #action transport all_continuing;
  io_hide d #initial_received
    #[{HT.before=before; HT.after=after; HT.history=history; HT.final_history=final_history; HT.action=action}]
    #before #after #history #final_history 1 transport all_continuing
}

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
{
  io_record_live_named d #initial_received #before #after #history #final_history #action all_continuing;
  io_hide d #initial_received
    #[{HT.before=before; HT.after=after; HT.history=history; HT.final_history=final_history; HT.action=action}]
    #before #after #history #final_history 1 false all_continuing
}

ghost fn io_resume
  (d:DS.top_driver) (#initial_received:B.bytes)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#history:RT.trace) (#final_history:RT.trace) (budget:nat)
  requires io_outputs d initial_received before after history final_history 'buffered 'buffered_len budget false true
  returns result:Ghost.erased (list HT.step)
  ensures BN.received_indexed (DS.top_driver_as_buffered d) after 'buffered 'buffered_len
      (HT.received initial_received (Ghost.reveal result)) **
    pure (O.execution before after history final_history budget false true (Ghost.reveal result) /\
      HT.reads_from initial_received (Ghost.reveal result))
{
  unfold (io_outputs d initial_received before after history final_history 'buffered 'buffered_len budget false true);
  with steps. _;
  io_resume_named d #initial_received #steps #before #after #history #final_history budget;
  Ghost.hide steps
}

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
{
  unfold (io_outputs d (HT.received initial_received left) middle after midway final_history
    'buffered 'buffered_len right_budget transport all_continuing);
  with right. _;
  io_join_named d #initial_received #left #right #before #middle #after #history #midway #final_history
    left_budget right_budget budget transport all_continuing;
  io_hide d #initial_received #(L.append left right) #before #after #history #final_history
    budget transport all_continuing
}
