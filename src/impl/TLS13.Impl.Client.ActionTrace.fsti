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
module Crypto = TLS13.Crypto.Spec
module T = TLS13.Types
module Sem = TLS13.Wire.Semantics
module X = TLS13.X509.Spec

let write_complete (result:DS.ready_local_action_result) : bool =
  not result.DS.ready_local_processed ||
  SZ.eq result.DS.ready_local_written result.DS.ready_local_resp.CT.network_out_len

let internal_processed (result:DS.ready_local_action_result) : prop =
  (result.DS.ready_local_action.CT.next_local_ready /\
   result.DS.ready_local_action.CT.next_local_kind <> CT.LocalValidateCertificate /\
   result.DS.ready_local_action.CT.next_local_kind <> CT.LocalVerifyCertificateSignature) ==>
  result.DS.ready_local_processed

let internal_only (result:DS.ready_local_action_result) : prop =
  result.DS.ready_local_processed ==>
    result.DS.ready_local_action.CT.next_local_kind <> CT.LocalValidateCertificate /\
    result.DS.ready_local_action.CT.next_local_kind <> CT.LocalVerifyCertificateSignature

[@@"opaque_to_smt"]
let signature_checked (before:CS.connection_state) (result:DS.ready_local_action_result) : prop =
  (result.DS.ready_local_action.CT.next_local_ready /\
   result.DS.ready_local_action.CT.next_local_kind == CT.LocalVerifyCertificateSignature) ==>
    (match before.CS.cs_model.CS.model_handshake.CS.hs_validated_peer,
       before.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify,
       before.CS.cs_model.CS.model_handshake.CS.hs_buffers.CS.hb_certificate_verify_input with
     | Some peer, Some cv, Some input ->
       (Sem.certificateVerify_scheme cv == T.Ecdsa_secp256r1_sha256 /\
        Crypto.credential_signature_scheme peer.X.leaf_public_key == T.Ecdsa_secp256r1_sha256) ==>
         result.DS.ready_local_processed ==
           Crypto.verify_signature T.Ecdsa_secp256r1_sha256 peer.X.leaf_public_key input
             (Sem.certificateVerify_signature_bytes cv)
     | _ -> True)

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
