module TLS13.Impl.Client.ActionTrace

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module HL = TLS13.Impl.Handle.Local
module SP = TLS13.Impl.Client.StartPreservation
module RT = TLS13.Crypto.RandomTrace
module CL = TLS13.ConnectionLog
module CPI = Common.ProtocolImplementation
module SZ = FStar.SizeT

let write_complete (result:DS.ready_local_action_result) : bool =
  not result.DS.ready_local_processed ||
  SZ.eq result.DS.ready_local_written result.DS.ready_local_resp.CT.network_out_len

let internal_processed (result:DS.ready_local_action_result) : prop =
  (result.DS.ready_local_action.CT.next_local_ready /\
   result.DS.ready_local_action.CT.next_local_kind <> CT.LocalValidateCertificate /\
   result.DS.ready_local_action.CT.next_local_kind <> CT.LocalVerifyCertificateSignature) ==>
  result.DS.ready_local_processed

let sent (before:CS.connection_state) (network:B.bytes)
  (result:DS.ready_local_action_result) : B.bytes =
  if result.DS.ready_local_processed
  then B.append before.CS.cs_wire_log.CL.raw_sent (CPI.output_prefix network result.DS.ready_local_written)
  else before.CS.cs_wire_log.CL.raw_sent

noextract
let trace (history:RT.trace) (before after:CS.connection_state)
  (result:DS.ready_local_action_result) (final_history:RT.trace) : prop =
  if result.DS.ready_local_processed then
    HL.local_event_trace history before after
      result.DS.ready_local_action.CT.next_local_kind result.DS.ready_local_resp final_history /\
    (result.DS.ready_local_action.CT.next_local_kind <> CT.LocalStartHandshake ==>
     SP.same_start before after)
  else
    final_history == history /\ after == before

let functional (before after:CS.connection_state)
  (result:DS.ready_local_action_result) (network application:B.bytes) : prop =
  (result.DS.ready_local_processed ==> result.DS.ready_local_action.CT.next_local_ready) /\
  SZ.v result.DS.ready_local_written <= SZ.v result.DS.ready_local_resp.CT.network_out_len /\
  (if result.DS.ready_local_processed then
    HL.local_execution_result before after result.DS.ready_local_action.CT.next_local_kind
      result.DS.ready_local_resp (B.length network) /\
    exists (payload:B.bytes).
      CT.local_event_end_to_end_correct before after result.DS.ready_local_resp
        result.DS.ready_local_action.CT.next_local_kind payload network application
   else after == before /\ result.DS.ready_local_written == 0sz)

val from_payload (before after:CS.connection_state)
  (result:DS.ready_local_action_result) (payload network application:B.bytes)
  : Lemma
      (requires SZ.v result.DS.ready_local_written <= SZ.v result.DS.ready_local_resp.CT.network_out_len /\
        (result.DS.ready_local_processed ==>
          result.DS.ready_local_action.CT.next_local_ready /\
          HL.local_execution_result before after result.DS.ready_local_action.CT.next_local_kind
            result.DS.ready_local_resp (B.length network) /\
          CT.local_event_end_to_end_correct before after result.DS.ready_local_resp
            result.DS.ready_local_action.CT.next_local_kind payload network application) /\
        (not result.DS.ready_local_processed ==> after == before /\ result.DS.ready_local_written == 0sz))
      (ensures functional before after result network application)

val sent_complete (before after:CS.connection_state)
  (result:DS.ready_local_action_result) (network application:B.bytes)
  : Lemma
      (requires functional before after result network application /\ write_complete result)
      (ensures sent before network result == after.CS.cs_wire_log.CL.raw_sent)
