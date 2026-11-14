module TLS13.Impl.Client.Driver.NetworkOutput

module B = TLS13.Bytes
module CP = TLS13.Impl.Client.CanonicalProtocol
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module ID = FStar.IndefiniteDescription
module M = TLS13.Messages
module Seq = FStar.Seq
module SZ = FStar.SizeT

#set-options "--z3rlimit 10"

let lemma_empty
  (st0 st1:CS.connection_state)
  (buffer_resp:CT.client_buffer_response)
  (input old_network_out network_out old_app_out app_out:B.bytes)
  : Lemma
      (requires CT.coalesced_network_bytes_end_to_end_correct
        st0 st1 buffer_resp input old_network_out network_out old_app_out app_out)
      (ensures buffer_resp.CT.response.CT.network_out_len == 0sz)
  =
  if CT.network_bytes_end_to_end_correct
    st0 st1 buffer_resp input old_network_out network_out old_app_out app_out
  then (
    let resp = buffer_resp.CT.response in
    if CT.response_stuttered st0 st1 resp old_network_out network_out old_app_out app_out
    then ()
    else (
      if resp.CT.status == CT.DecodeError
      then (
        assert (CT.decode_error_response st0 st1 resp network_out app_out);
        assert (Seq.equal B.empty (CT.response_network_out resp network_out))
      )
      else if buffer_resp.CT.consumed_len == 0sz
      then (
        if resp.CT.status <> CT.IllegalTransition
        then CT.lemma_raw_record_parse_success_nonempty
          (CT.network_consumed_prefix input buffer_resp.CT.consumed_len);
        assert (CT.unexpected_message_response st0 st1 resp network_out app_out);
        assert (Seq.equal B.empty (CT.response_network_out resp network_out))
      )
      else (
        let msg = ID.indefinite_description_ghost M.tls_message
          (fun msg -> CT.decoded_message_event_projection st0 st1 resp msg
            (CT.network_consumed_prefix input buffer_resp.CT.consumed_len)
            network_out app_out) in
        assert (CT.legal_received_tls_response st0 st1 resp msg
          (CT.network_consumed_prefix input buffer_resp.CT.consumed_len)
          network_out app_out \/
          CT.unexpected_message_response st0 st1 resp network_out app_out);
        assert (Seq.equal B.empty (CT.response_network_out resp network_out))
      );
      CP.lemma_client_response_network_out_len_zero resp network_out
    )
  )
  else CP.lemma_client_coalesced_head_wire_logs st0 st1 buffer_resp input
    old_network_out network_out old_app_out app_out
