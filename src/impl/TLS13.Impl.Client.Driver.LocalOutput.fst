module TLS13.Impl.Client.Driver.LocalOutput

module B = TLS13.Bytes
module CP = TLS13.Impl.Client.CanonicalProtocol
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module ID = FStar.IndefiniteDescription
module Seq = FStar.Seq
module SZ = FStar.SizeT

#set-options "--z3rlimit 10"

let does_not_send (kind:CT.local_event_kind) : bool =
  match kind with
  | CT.LocalSendApplicationData
  | CT.LocalSendClientHello
  | CT.LocalSendClientFinished
  | CT.LocalSendCloseNotify
  | CT.LocalSendKeyUpdate
  | CT.LocalSendKeyUpdateRequested -> false
  | _ -> true

let lemma_empty
  (st0 st1:CS.connection_state)
  (resp:CT.client_response)
  (kind:CT.local_event_kind)
  (payload network_out app_out:B.bytes)
  : Lemma
      (requires
        does_not_send kind /\
        CT.local_event_end_to_end_correct st0 st1 resp kind payload network_out app_out)
      (ensures resp.CT.network_out_len == 0sz)
  =
  if CT.unexpected_message_response st0 st1 resp network_out app_out
  then ()
  else if CT.bad_finished_response st0 st1 resp network_out app_out
  then ()
  else (
    assert (exists ev raw_sent raw_received.
      CT.legal_local_response st0 st1 resp kind payload
        ev raw_sent raw_received network_out app_out);
    let ev = ID.indefinite_description_ghost CS.conn_event
      (fun ev -> exists raw_sent raw_received.
        CT.legal_local_response st0 st1 resp kind payload
          ev raw_sent raw_received network_out app_out) in
    let raw_sent = ID.indefinite_description_ghost B.bytes
      (fun raw_sent -> exists raw_received.
        CT.legal_local_response st0 st1 resp kind payload
          ev raw_sent raw_received network_out app_out) in
    let raw_received = ID.indefinite_description_ghost B.bytes
      (fun raw_received ->
          CT.legal_local_response st0 st1 resp kind payload
            ev raw_sent raw_received network_out app_out) in
    assert (CT.local_event_kind_matches st0 kind payload ev);
    assert (CS.event_raw_delta_legal st0.CS.cs_model ev raw_sent raw_received);
    (match ev with
     | CS.ConnNetworkEvent _ -> assert False
     | _ -> assert (Seq.equal raw_sent B.empty));
    Seq.lemma_eq_elim raw_sent B.empty;
    assert (Seq.equal B.empty (CT.response_network_out resp network_out))
  );
  CP.lemma_client_response_network_out_len_zero resp network_out

let lemma_zero_write_complete (resp:CT.client_response) (written:SZ.t)
  : Lemma
      (requires
        resp.CT.network_out_len == 0sz /\
        SZ.v written <= SZ.v resp.CT.network_out_len)
      (ensures SZ.eq written resp.CT.network_out_len)
  = ()
