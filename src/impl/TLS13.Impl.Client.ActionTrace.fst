module TLS13.Impl.Client.ActionTrace

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module CL = TLS13.ConnectionLog
module CPI = Common.ProtocolImplementation
module SZ = FStar.SizeT
module Seq = FStar.Seq
module ID = FStar.IndefiniteDescription

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

let from_payload before after result payload network application =
  if result.DS.ready_local_processed then
    FStar.Classical.exists_intro
      (fun payload -> CT.local_event_end_to_end_correct before after result.DS.ready_local_resp
        result.DS.ready_local_action.CT.next_local_kind payload network application)
      payload
  else ()

let sent_complete before after result network application =
  if result.DS.ready_local_processed then (
    let payload = ID.indefinite_description_ghost B.bytes
      (fun payload -> CT.local_event_end_to_end_correct before after result.DS.ready_local_resp
        result.DS.ready_local_action.CT.next_local_kind payload network application) in
    DS.lemma_local_event_wire_lengths before after result.DS.ready_local_resp
      result.DS.ready_local_action.CT.next_local_kind payload network application;
    Seq.lemma_eq_elim after.CS.cs_wire_log.CL.raw_sent
      (B.append before.CS.cs_wire_log.CL.raw_sent
        (CPI.output_prefix network result.DS.ready_local_written)))
  else ()
