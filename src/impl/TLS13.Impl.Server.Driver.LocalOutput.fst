module TLS13.Impl.Server.Driver.LocalOutput

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module ID = FStar.IndefiniteDescription
module Seq = FStar.Seq
module ST = TLS13.Impl.Server.Types
module SZ = FStar.SizeT

#set-options "--z3rlimit 10"

let does_not_send (kind:ST.local_event_kind) : bool =
  match kind with
  | ST.LocalSendServerHello
  | ST.LocalSendEncryptedExtensions
  | ST.LocalSendCertificate
  | ST.LocalSendCertificateVerify
  | ST.LocalSendServerFinished
  | ST.LocalSendApplicationData
  | ST.LocalSendCloseNotify
  | ST.LocalSendKeyUpdate
  | ST.LocalSendKeyUpdateRequested -> false
  | _ -> true

let lemma_empty
  (st0 st1:CS.connection_state)
  (resp:ST.server_response)
  (kind:ST.local_event_kind)
  (payload network_out app_out:B.bytes)
  : Lemma
      (requires
        does_not_send kind /\
        ST.server_local_event_end_to_end_correct st0 st1 resp kind payload network_out app_out)
      (ensures resp.ST.network_out_len == 0sz)
  =
  if resp.ST.network_out_len <> 0sz then (
    let ev = ID.indefinite_description_ghost CS.conn_event
      (fun ev -> exists raw_sent raw_received.
        ST.legal_local_response st0 st1 resp kind payload
          ev raw_sent raw_received network_out app_out) in
    let raw_sent = ID.indefinite_description_ghost B.bytes
      (fun raw_sent -> exists raw_received.
        ST.legal_local_response st0 st1 resp kind payload
          ev raw_sent raw_received network_out app_out) in
    let raw_received = ID.indefinite_description_ghost B.bytes
      (fun raw_received ->
        ST.legal_local_response st0 st1 resp kind payload
          ev raw_sent raw_received network_out app_out) in
    assert (ST.local_event_kind_matches kind payload ev);
    assert (CS.event_raw_delta_legal st0.CS.cs_model ev raw_sent raw_received);
    (match ev with
     | CS.ConnNetworkEvent _ -> assert False
     | _ -> assert (Seq.equal raw_sent B.empty));
    Seq.lemma_eq_elim raw_sent B.empty;
    assert (SZ.v resp.ST.network_out_len == B.length raw_sent)
  )

let lemma_zero_write_complete (resp:ST.server_response) (written:SZ.t)
  : Lemma
      (requires
        resp.ST.network_out_len == 0sz /\
        SZ.v written <= SZ.v resp.ST.network_out_len)
      (ensures SZ.eq written resp.ST.network_out_len)
  = ()

let lemma_failed_empty
  (st0 st1:CS.connection_state) (resp:ST.server_response)
  (kind:ST.local_event_kind) (payload network_out app_out:B.bytes)
  : Lemma
      (requires ST.server_local_event_end_to_end_correct
        st0 st1 resp kind payload network_out app_out)
      (ensures resp.ST.status <> ST.StepOk ==> resp.ST.network_out_len == 0sz)
  =
  if resp.ST.status <> ST.StepOk then
    assert (ST.unexpected_message_response st0 st1 resp network_out app_out)
