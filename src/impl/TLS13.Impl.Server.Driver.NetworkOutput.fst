module TLS13.Impl.Server.Driver.NetworkOutput

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module ID = FStar.IndefiniteDescription
module M = TLS13.Messages
module Seq = FStar.Seq
module ST = TLS13.Impl.Server.Types
module SZ = FStar.SizeT
module T = TLS13.Types

#set-options "--z3rlimit 10"

let lemma_zero_output (resp:ST.server_response) (network_out:B.bytes)
  : Lemma
      (requires resp.ST.network_out_len == 0sz)
      (ensures ST.response_network_out resp network_out == B.empty)
  =
  Seq.lemma_eq_intro (ST.response_network_out resp network_out) B.empty;
  Seq.lemma_eq_elim (ST.response_network_out resp network_out) B.empty

let lemma_empty
  (st0 st1:CS.connection_state)
  (buffer_resp:ST.server_buffer_response)
  (input network_out app_out:B.bytes)
  : Lemma
      (requires ST.server_network_consumed_input_projection
        st0 st1 buffer_resp input network_out app_out)
      (ensures buffer_resp.ST.response.ST.network_out_len == 0sz)
  =
  let resp = buffer_resp.ST.response in
  let consumed = ST.server_network_consumed_prefix buffer_resp input in
  if resp.ST.status == ST.StepOk
  then (
    let msg = ID.indefinite_description_ghost M.tls_message
      (fun msg -> ST.server_decoded_message_event_projection
        st0 st1 resp msg consumed network_out app_out) in
    assert (ST.legal_network_response st0 st1 resp msg consumed network_out app_out \/
      ST.unexpected_message_response st0 st1 resp network_out app_out);
    assert (resp.ST.network_out_len == 0sz)
  )
  else if resp.ST.status == ST.ConnectionFailed
  then (
    let alert = ID.indefinite_description_ghost T.alert_description
      (fun alert -> ST.legal_network_response
        st0 st1 resp (M.TlsAlert alert) consumed network_out app_out) in
    assert (resp.ST.network_out_len == 0sz)
  )
