module TLS13.Impl.Server.HandshakeTrace.Current

#lang-pulse

open Pulse.Lib.Pervasives

module B = TLS13.Bytes
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module DS = TLS13.Impl.Server.Driver.State
module I = TLS13.Impl.Server.Driver.Interrupted
module HT = TLS13.Impl.Server.HandshakeTrace
module O = TLS13.Impl.Server.HandshakeTrace.Output
module RT = TLS13.Crypto.RandomTrace
module L = FStar.List.Tot
module ID = FStar.IndefiniteDescription
module Seq = FStar.Seq

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

ghost fn close
  (d:DS.buffered_driver) (#steps:list HT.step)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#draws:RT.trace)
  (budget:nat) (transport all_continuing:bool)
  requires I.after_write_sent (not transport) d after 'certificate_chain identity
      'buffered 'buffered_len (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) **
    pure (O.execution before after identity secret budget transport all_continuing draws steps)
  ensures outputs d before after 'certificate_chain identity secret 'buffered 'buffered_len
    budget transport all_continuing draws
{
  introduce exists* (events:list HT.step).
    I.after_write_sent (not transport) d after 'certificate_chain identity
      'buffered 'buffered_len (HT.sent before.CS.cs_wire_log.CL.raw_sent events) **
    pure (O.execution before after identity secret budget transport all_continuing draws events)
    with steps;
  fold (outputs d before after 'certificate_chain identity secret 'buffered 'buffered_len
    budget transport all_continuing draws);
}

ghost fn empty
  (d:DS.buffered_driver) (#st:CS.connection_state) (#identity:B.bytes) (#secret:B.bytes)
  (budget:nat) (all_continuing:bool)
  requires DS.buffered_driver_exactly d st 'certificate_chain identity 'buffered 'buffered_len
  ensures outputs d st st 'certificate_chain identity secret 'buffered 'buffered_len
    budget false all_continuing []
{
  I.from_live d;
  rewrite (I.after_write_sent true d st 'certificate_chain identity
    'buffered 'buffered_len st.CS.cs_wire_log.CL.raw_sent)
    as (I.after_write_sent true d st 'certificate_chain identity
      'buffered 'buffered_len (HT.sent st.CS.cs_wire_log.CL.raw_sent []));
  close d #[] #st #st #identity #secret #[] budget false all_continuing;
}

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
{
  HT.single identity secret s;
  rewrite (I.after_write_sent (not transport) d s.HT.after 'certificate_chain identity
    'buffered 'buffered_len (HT.step_sent s.HT.before.CS.cs_wire_log.CL.raw_sent s.HT.action))
    as (I.after_write_sent (not transport) d s.HT.after 'certificate_chain identity
      'buffered 'buffered_len (HT.sent s.HT.before.CS.cs_wire_log.CL.raw_sent [s]));
  close d #[s] #s.HT.before #s.HT.after #identity #secret #(HT.step_draws s.HT.action)
    1 transport all_continuing;
}

ghost fn record_live
  (d:DS.buffered_driver) (#s:HT.step) (#identity:B.bytes) (#secret:B.bytes)
  (all_continuing:bool)
  requires DS.buffered_driver_exactly d s.HT.after 'certificate_chain identity 'buffered 'buffered_len **
    pure (HT.valid identity secret s /\ HT.write_complete s.HT.action /\
      (all_continuing ==> HT.continuing s.HT.action))
  ensures outputs d s.HT.before s.HT.after 'certificate_chain identity secret 'buffered 'buffered_len
    1 false all_continuing (HT.step_draws s.HT.action)
{
  HT.step_sent_complete identity secret s;
  I.from_live d;
  rewrite (I.after_write_sent true d s.HT.after 'certificate_chain identity
    'buffered 'buffered_len s.HT.after.CS.cs_wire_log.CL.raw_sent)
    as (I.after_write_sent true d s.HT.after 'certificate_chain identity
      'buffered 'buffered_len (HT.step_sent s.HT.before.CS.cs_wire_log.CL.raw_sent s.HT.action));
  record d #s #identity #secret false all_continuing;
}

ghost fn resume
  (d:DS.buffered_driver) (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#draws:RT.trace) (budget:nat)
  requires outputs d before after 'certificate_chain identity secret 'buffered 'buffered_len
    budget false true draws
  ensures DS.buffered_driver_exactly d after 'certificate_chain identity 'buffered 'buffered_len **
    pure (exists (steps:list HT.step).
      O.execution before after identity secret budget false true draws steps)
{
  unfold (outputs d before after 'certificate_chain identity secret 'buffered 'buffered_len
    budget false true draws);
  with steps. _;
  I.forget_sent d true;
  I.resume d true;
  FStar.Classical.exists_intro
    (fun (events:list HT.step) -> O.execution before after identity secret budget false true draws events) steps;
}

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
{
  let left = ID.indefinite_description_ghost (list HT.step)
    (fun steps -> O.execution before middle identity secret left_budget false true first steps);
  unfold (outputs d middle after 'certificate_chain identity secret 'buffered 'buffered_len
    right_budget transport all_continuing rest);
  with right. _;
  HT.append identity secret before middle after left right;
  HT.sent_complete identity secret before middle left;
  HT.sent_append before.CS.cs_wire_log.CL.raw_sent left right;
  rewrite (I.after_write_sent (not transport) d after 'certificate_chain identity
    'buffered 'buffered_len (HT.sent middle.CS.cs_wire_log.CL.raw_sent right))
    as (I.after_write_sent (not transport) d after 'certificate_chain identity
      'buffered 'buffered_len (HT.sent before.CS.cs_wire_log.CL.raw_sent (L.append left right)));
  close d #(L.append left right) #before #after #identity #secret #(L.append first rest)
    budget transport all_continuing;
}

ghost fn widen
  (d:DS.buffered_driver) (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#draws:RT.trace)
  (small large:nat) (transport old_continuing new_continuing:bool)
  requires outputs d before after 'certificate_chain identity secret 'buffered 'buffered_len
      small transport old_continuing draws **
    pure (small <= large /\ (new_continuing ==> old_continuing))
  ensures outputs d before after 'certificate_chain identity secret 'buffered 'buffered_len
    large transport new_continuing draws
{
  unfold (outputs d before after 'certificate_chain identity secret 'buffered 'buffered_len
    small transport old_continuing draws);
  with steps. _;
  close d #steps #before #after #identity #secret #draws large transport new_continuing;
}

ghost fn observe
  (d:DS.buffered_driver) (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#draws:RT.trace)
  (budget:nat) (transport all_continuing:bool)
  requires outputs d before after 'certificate_chain identity secret 'buffered 'buffered_len
    budget transport all_continuing draws
  ensures I.after_write (not transport) d after 'certificate_chain identity 'buffered 'buffered_len **
    O.outputs d.DS.buffered_driver_tcp_history before after identity secret
      budget transport all_continuing draws
{
  unfold (outputs d before after 'certificate_chain identity secret 'buffered 'buffered_len
    budget transport all_continuing draws);
  with steps. _;
  I.observe_sent d (not transport);
  FStar.Classical.exists_intro
    (fun (events:list HT.step) ->
      O.execution before after identity secret budget transport all_continuing draws events /\
      HT.sent before.CS.cs_wire_log.CL.raw_sent steps == HT.sent before.CS.cs_wire_log.CL.raw_sent events) steps;
  fold (O.outputs d.DS.buffered_driver_tcp_history before after identity secret
    budget transport all_continuing draws);
}

ghost fn io_close
  (d:DS.buffered_driver) (#initial_received:B.bytes) (#steps:list HT.step)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#draws:RT.trace)
  (budget:nat) (transport all_continuing:bool)
  requires I.settled_indexed (not transport) d after 'certificate_chain identity
      'buffered 'buffered_len 'model (HT.received initial_received steps) 'committed
      (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) **
    pure (O.execution before after identity secret budget transport all_continuing draws steps /\
      HT.reads_from initial_received steps)
  ensures io_outputs d initial_received before after 'certificate_chain identity secret
    'buffered 'buffered_len budget transport all_continuing draws
{
  introduce exists* (events:list HT.step).
    (exists* model committed.
      I.settled_indexed (not transport) d after 'certificate_chain identity
        'buffered 'buffered_len model (HT.received initial_received events) committed
        (HT.sent before.CS.cs_wire_log.CL.raw_sent events) **
      pure (O.execution before after identity secret budget transport all_continuing draws events /\
        HT.reads_from initial_received events))
    with steps;
  fold (io_outputs d initial_received before after 'certificate_chain identity secret
    'buffered 'buffered_len budget transport all_continuing draws)
}

ghost fn io_from_live
  (d:DS.buffered_driver) (#received:B.bytes) (#st:CS.connection_state) (#identity:B.bytes)
  requires BN.received_indexed d st 'certificate_chain identity 'buffered 'buffered_len received
  ensures exists* model committed.
    I.settled_indexed true d st 'certificate_chain identity 'buffered 'buffered_len
      model received committed st.CS.cs_wire_log.CL.raw_sent
{
  unfold (BN.received_indexed d st 'certificate_chain identity 'buffered 'buffered_len received);
  with model committed sent. _;
  unfold (DS.buffered_driver_indexed d st 'certificate_chain identity
    'buffered 'buffered_len model received committed sent);
  Seq.lemma_eq_elim sent st.CS.cs_wire_log.CL.raw_sent;
  fold (DS.buffered_driver_indexed d st 'certificate_chain identity
    'buffered 'buffered_len model received committed sent);
  fold (I.settled_indexed true d st 'certificate_chain identity
    'buffered 'buffered_len model received committed sent);
  rewrite (I.settled_indexed true d st 'certificate_chain identity
    'buffered 'buffered_len model received committed sent)
    as (I.settled_indexed true d st 'certificate_chain identity
      'buffered 'buffered_len model received committed st.CS.cs_wire_log.CL.raw_sent)
}

ghost fn io_empty
  (d:DS.buffered_driver) (#initial_received:B.bytes)
  (#st:CS.connection_state) (#identity:B.bytes) (#secret:B.bytes)
  (budget:nat) (all_continuing:bool)
  requires BN.received_indexed d st 'certificate_chain identity 'buffered 'buffered_len initial_received
  ensures io_outputs d initial_received st st 'certificate_chain identity secret
    'buffered 'buffered_len budget false all_continuing []
{
  io_from_live d #initial_received #st #identity;
  with model committed. _;
  io_close d #initial_received #[] #st #st #identity #secret #[] budget false all_continuing
}

ghost fn io_record
  (d:DS.buffered_driver) (#initial_received:B.bytes)
  (#s:HT.step) (#identity:B.bytes) (#secret:B.bytes)
  (transport all_continuing:bool)
  requires I.settled_indexed (not transport) d s.HT.after 'certificate_chain identity
      'buffered 'buffered_len 'model (HT.step_received initial_received s.HT.action) 'committed
      (HT.step_sent s.HT.before.CS.cs_wire_log.CL.raw_sent s.HT.action) **
    pure (HT.valid identity secret s /\ HT.step_reads_from initial_received s.HT.action /\
      (transport <==> not (HT.write_complete s.HT.action)) /\
      (all_continuing ==> HT.continuing s.HT.action /\ HT.write_complete s.HT.action))
  ensures io_outputs d initial_received s.HT.before s.HT.after 'certificate_chain identity secret
    'buffered 'buffered_len 1 transport all_continuing (HT.step_draws s.HT.action)
{
  HT.single identity secret s;
  HT.reads_single initial_received s;
  rewrite (I.settled_indexed (not transport) d s.HT.after 'certificate_chain identity
    'buffered 'buffered_len 'model (HT.step_received initial_received s.HT.action) 'committed
    (HT.step_sent s.HT.before.CS.cs_wire_log.CL.raw_sent s.HT.action))
    as (I.settled_indexed (not transport) d s.HT.after 'certificate_chain identity
      'buffered 'buffered_len 'model (HT.received initial_received [s]) 'committed
      (HT.sent s.HT.before.CS.cs_wire_log.CL.raw_sent [s]));
  io_close d #initial_received #[s] #s.HT.before #s.HT.after #identity #secret
    #(HT.step_draws s.HT.action) 1 transport all_continuing
}

ghost fn io_record_live
  (d:DS.buffered_driver) (#initial_received:B.bytes)
  (#s:HT.step) (#identity:B.bytes) (#secret:B.bytes)
  (all_continuing:bool)
  requires BN.received_indexed d s.HT.after 'certificate_chain identity 'buffered 'buffered_len
      (HT.step_received initial_received s.HT.action) **
    pure (HT.valid identity secret s /\ HT.step_reads_from initial_received s.HT.action /\
      HT.write_complete s.HT.action /\ (all_continuing ==> HT.continuing s.HT.action))
  ensures io_outputs d initial_received s.HT.before s.HT.after 'certificate_chain identity secret
    'buffered 'buffered_len 1 false all_continuing (HT.step_draws s.HT.action)
{
  HT.step_sent_complete identity secret s;
  io_from_live d #(HT.step_received initial_received s.HT.action) #s.HT.after #identity;
  with model committed. _;
  rewrite (I.settled_indexed true d s.HT.after 'certificate_chain identity
    'buffered 'buffered_len model (HT.step_received initial_received s.HT.action) committed
    s.HT.after.CS.cs_wire_log.CL.raw_sent)
    as (I.settled_indexed true d s.HT.after 'certificate_chain identity
      'buffered 'buffered_len model (HT.step_received initial_received s.HT.action) committed
      (HT.step_sent s.HT.before.CS.cs_wire_log.CL.raw_sent s.HT.action));
  io_record d #initial_received #s #identity #secret false all_continuing
}

ghost fn io_resume
  (d:DS.buffered_driver) (#initial_received:B.bytes)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#draws:RT.trace) (budget:nat)
  requires io_outputs d initial_received before after 'certificate_chain identity secret
    'buffered 'buffered_len budget false true draws
  returns result:Ghost.erased (list HT.step)
  ensures BN.received_indexed d after 'certificate_chain identity 'buffered 'buffered_len
      (HT.received initial_received (Ghost.reveal result)) **
    pure (O.execution before after identity secret budget false true draws (Ghost.reveal result) /\
      HT.reads_from initial_received (Ghost.reveal result))
{
  unfold (io_outputs d initial_received before after 'certificate_chain identity secret
    'buffered 'buffered_len budget false true draws);
  with steps model committed. _;
  unfold (I.settled_indexed true d after 'certificate_chain identity
    'buffered 'buffered_len model (HT.received initial_received steps) committed
    (HT.sent before.CS.cs_wire_log.CL.raw_sent steps));
  fold (BN.received_indexed d after 'certificate_chain identity 'buffered 'buffered_len
    (HT.received initial_received steps));
  Ghost.hide steps
}

ghost fn io_join
  (d:DS.buffered_driver) (#initial_received:B.bytes) (#left:list HT.step)
  (#before:CS.connection_state) (#middle:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#first:RT.trace) (#rest:RT.trace)
  (left_budget right_budget budget:nat) (transport all_continuing:bool)
  requires io_outputs d (HT.received initial_received left) middle after
      'certificate_chain identity secret 'buffered 'buffered_len
      right_budget transport all_continuing rest **
    pure (O.execution before middle identity secret left_budget false true first left /\
      HT.reads_from initial_received left /\ left_budget + right_budget <= budget)
  ensures io_outputs d initial_received before after 'certificate_chain identity secret
    'buffered 'buffered_len budget transport all_continuing (L.append first rest)
{
  unfold (io_outputs d (HT.received initial_received left) middle after
    'certificate_chain identity secret 'buffered 'buffered_len
    right_budget transport all_continuing rest);
  with right model committed. _;
  HT.append identity secret before middle after left right;
  HT.sent_complete identity secret before middle left;
  HT.sent_append before.CS.cs_wire_log.CL.raw_sent left right;
  HT.reads_append initial_received left right;
  rewrite (I.settled_indexed (not transport) d after 'certificate_chain identity
    'buffered 'buffered_len model (HT.received (HT.received initial_received left) right) committed
    (HT.sent middle.CS.cs_wire_log.CL.raw_sent right))
    as (I.settled_indexed (not transport) d after 'certificate_chain identity
      'buffered 'buffered_len model (HT.received initial_received (L.append left right)) committed
      (HT.sent before.CS.cs_wire_log.CL.raw_sent (L.append left right)));
  io_close d #initial_received #(L.append left right) #before #after #identity #secret
    #(L.append first rest) budget transport all_continuing
}

ghost fn io_widen
  (d:DS.buffered_driver) (#initial_received:B.bytes)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#draws:RT.trace)
  (small large:nat) (transport old_continuing new_continuing:bool)
  requires io_outputs d initial_received before after 'certificate_chain identity secret
      'buffered 'buffered_len small transport old_continuing draws **
    pure (small <= large /\ (new_continuing ==> old_continuing))
  ensures io_outputs d initial_received before after 'certificate_chain identity secret
    'buffered 'buffered_len large transport new_continuing draws
{
  unfold (io_outputs d initial_received before after 'certificate_chain identity secret
    'buffered 'buffered_len small transport old_continuing draws);
  with steps model committed. _;
  io_close d #initial_received #steps #before #after #identity #secret #draws
    large transport new_continuing
}

ghost fn io_forget
  (d:DS.buffered_driver) (#initial_received:B.bytes)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#draws:RT.trace)
  (budget:nat) (transport all_continuing:bool)
  requires io_outputs d initial_received before after 'certificate_chain identity secret
    'buffered 'buffered_len budget transport all_continuing draws
  ensures outputs d before after 'certificate_chain identity secret 'buffered 'buffered_len
    budget transport all_continuing draws
{
  unfold (io_outputs d initial_received before after 'certificate_chain identity secret
    'buffered 'buffered_len budget transport all_continuing draws);
  with steps model committed. _;
  I.package_write_sent d (not transport);
  close d #steps #before #after #identity #secret #draws budget transport all_continuing
}

ghost fn journal_empty
  (d:DS.buffered_driver) (#initial_received:B.bytes)
  (#st:CS.connection_state) (#identity:B.bytes) (#secret:B.bytes)
  (budget:nat) (all_continuing:bool)
  requires BN.received_indexed d st 'certificate_chain identity 'buffered 'buffered_len initial_received
  ensures journal d initial_received st st 'certificate_chain identity secret
    'buffered 'buffered_len budget false all_continuing [] []
{
  io_from_live d #initial_received #st #identity;
  fold (journal d initial_received st st 'certificate_chain identity secret
    'buffered 'buffered_len budget false all_continuing [] [])
}

ghost fn journal_record
  (d:DS.buffered_driver) (#initial_received:B.bytes)
  (#s:HT.step) (#identity:B.bytes) (#secret:B.bytes)
  (transport all_continuing:bool)
  requires I.settled_indexed (not transport) d s.HT.after 'certificate_chain identity
      'buffered 'buffered_len 'model (HT.step_received initial_received s.HT.action) 'committed
      (HT.step_sent s.HT.before.CS.cs_wire_log.CL.raw_sent s.HT.action) **
    pure (HT.valid identity secret s /\ HT.step_reads_from initial_received s.HT.action /\
      (transport <==> not (HT.write_complete s.HT.action)) /\
      (all_continuing ==> HT.continuing s.HT.action /\ HT.write_complete s.HT.action))
  ensures journal d initial_received s.HT.before s.HT.after 'certificate_chain identity secret
    'buffered 'buffered_len 1 transport all_continuing (HT.step_draws s.HT.action) [s]
{
  HT.single identity secret s;
  HT.reads_single initial_received s;
  rewrite (I.settled_indexed (not transport) d s.HT.after 'certificate_chain identity
    'buffered 'buffered_len 'model (HT.step_received initial_received s.HT.action) 'committed
    (HT.step_sent s.HT.before.CS.cs_wire_log.CL.raw_sent s.HT.action))
    as (I.settled_indexed (not transport) d s.HT.after 'certificate_chain identity
      'buffered 'buffered_len 'model (HT.received initial_received [s]) 'committed
      (HT.sent s.HT.before.CS.cs_wire_log.CL.raw_sent [s]));
  fold (journal d initial_received s.HT.before s.HT.after 'certificate_chain identity secret
    'buffered 'buffered_len 1 transport all_continuing (HT.step_draws s.HT.action) [s])
}

ghost fn journal_record_live
  (d:DS.buffered_driver) (#initial_received:B.bytes)
  (#s:HT.step) (#identity:B.bytes) (#secret:B.bytes)
  (all_continuing:bool)
  requires BN.received_indexed d s.HT.after 'certificate_chain identity 'buffered 'buffered_len
      (HT.step_received initial_received s.HT.action) **
    pure (HT.valid identity secret s /\ HT.step_reads_from initial_received s.HT.action /\
      HT.write_complete s.HT.action /\ (all_continuing ==> HT.continuing s.HT.action))
  ensures journal d initial_received s.HT.before s.HT.after 'certificate_chain identity secret
    'buffered 'buffered_len 1 false all_continuing (HT.step_draws s.HT.action) [s]
{
  HT.step_sent_complete identity secret s;
  io_from_live d #(HT.step_received initial_received s.HT.action) #s.HT.after #identity;
  with model committed. _;
  rewrite (I.settled_indexed true d s.HT.after 'certificate_chain identity
    'buffered 'buffered_len model (HT.step_received initial_received s.HT.action) committed
    s.HT.after.CS.cs_wire_log.CL.raw_sent)
    as (I.settled_indexed true d s.HT.after 'certificate_chain identity
      'buffered 'buffered_len model (HT.step_received initial_received s.HT.action) committed
      (HT.step_sent s.HT.before.CS.cs_wire_log.CL.raw_sent s.HT.action));
  journal_record d #initial_received #s #identity #secret false all_continuing
}

ghost fn journal_resume
  (d:DS.buffered_driver) (#initial_received:B.bytes) (#steps:list HT.step)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#draws:RT.trace) (budget:nat)
  requires journal d initial_received before after 'certificate_chain identity secret
    'buffered 'buffered_len budget false true draws steps
  ensures BN.received_indexed d after 'certificate_chain identity 'buffered 'buffered_len
      (HT.received initial_received steps) **
    pure (O.execution before after identity secret budget false true draws steps /\
      HT.reads_from initial_received steps)
{
  unfold (journal d initial_received before after 'certificate_chain identity secret
    'buffered 'buffered_len budget false true draws steps);
  with model committed. _;
  unfold (I.settled_indexed true d after 'certificate_chain identity
    'buffered 'buffered_len model (HT.received initial_received steps) committed
    (HT.sent before.CS.cs_wire_log.CL.raw_sent steps));
  fold (BN.received_indexed d after 'certificate_chain identity 'buffered 'buffered_len
    (HT.received initial_received steps))
}

ghost fn journal_join
  (d:DS.buffered_driver) (#initial_received:B.bytes) (#left:list HT.step) (#right:list HT.step)
  (#before:CS.connection_state) (#middle:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#first:RT.trace) (#rest:RT.trace)
  (left_budget right_budget budget:nat) (transport all_continuing:bool)
  requires journal d (HT.received initial_received left) middle after
      'certificate_chain identity secret 'buffered 'buffered_len
      right_budget transport all_continuing rest right **
    pure (O.execution before middle identity secret left_budget false true first left /\
      HT.reads_from initial_received left /\ left_budget + right_budget <= budget)
  ensures journal d initial_received before after 'certificate_chain identity secret
    'buffered 'buffered_len budget transport all_continuing (L.append first rest) (L.append left right)
{
  unfold (journal d (HT.received initial_received left) middle after
    'certificate_chain identity secret 'buffered 'buffered_len
    right_budget transport all_continuing rest right);
  with model committed. _;
  HT.append identity secret before middle after left right;
  HT.sent_complete identity secret before middle left;
  HT.sent_append before.CS.cs_wire_log.CL.raw_sent left right;
  HT.reads_append initial_received left right;
  rewrite (I.settled_indexed (not transport) d after 'certificate_chain identity
    'buffered 'buffered_len model (HT.received (HT.received initial_received left) right) committed
    (HT.sent middle.CS.cs_wire_log.CL.raw_sent right))
    as (I.settled_indexed (not transport) d after 'certificate_chain identity
      'buffered 'buffered_len model (HT.received initial_received (L.append left right)) committed
      (HT.sent before.CS.cs_wire_log.CL.raw_sent (L.append left right)));
  fold (journal d initial_received before after 'certificate_chain identity secret
    'buffered 'buffered_len budget transport all_continuing (L.append first rest) (L.append left right))
}

ghost fn journal_widen
  (d:DS.buffered_driver) (#initial_received:B.bytes) (#steps:list HT.step)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#draws:RT.trace)
  (small large:nat) (transport old_continuing new_continuing:bool)
  requires journal d initial_received before after 'certificate_chain identity secret
      'buffered 'buffered_len small transport old_continuing draws steps **
    pure (small <= large /\ (new_continuing ==> old_continuing))
  ensures journal d initial_received before after 'certificate_chain identity secret
    'buffered 'buffered_len large transport new_continuing draws steps
{
  unfold (journal d initial_received before after 'certificate_chain identity secret
    'buffered 'buffered_len small transport old_continuing draws steps);
  fold (journal d initial_received before after 'certificate_chain identity secret
    'buffered 'buffered_len large transport new_continuing draws steps)
}

ghost fn journal_forget
  (d:DS.buffered_driver) (#initial_received:B.bytes) (#steps:list HT.step)
  (#before:CS.connection_state) (#after:CS.connection_state)
  (#identity:B.bytes) (#secret:B.bytes) (#draws:RT.trace)
  (budget:nat) (transport all_continuing:bool)
  requires journal d initial_received before after 'certificate_chain identity secret
    'buffered 'buffered_len budget transport all_continuing draws steps
  ensures io_outputs d initial_received before after 'certificate_chain identity secret
    'buffered 'buffered_len budget transport all_continuing draws
{
  unfold (journal d initial_received before after 'certificate_chain identity secret
    'buffered 'buffered_len budget transport all_continuing draws steps);
  with model committed. _;
  io_close d #initial_received #steps #before #after #identity #secret #draws budget transport all_continuing
}
