module TLS13.Impl.Server.SignaturePreservation

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module CM = TLS13.Impl.ConnectionState.Model
module ST = TLS13.Impl.Server.Types
module M = TLS13.Messages
module ID = FStar.IndefiniteDescription
module T = TLS13.Types

#set-options "--z3rlimit 10 --fuel 3 --ifuel 1"

let started before = ()

let model_step before after event =
  match event with
  | CS.ConnLocalEvent local ->
    (match local with
     | CS.LocalSignCertificateVerify _ -> assert False
     | CS.LocalVerifyCertificateSignature _ -> assert False
     | _ -> ())
  | CS.ConnNetworkEvent msg ->
    (match msg.CL.message_value with
     | M.TlsHandshake hs ->
       (match hs with
        | M.CertificateVerify _ ->
          (match msg.CL.message_direction with
           | CL.Received -> assert False
           | CL.Sent -> ())
        | _ -> ())
     | _ -> ())
  | CS.ConnProtectedHandshake _ -> assert False

let response before after resp event sent received network_out app_out =
  model_step before.CS.cs_model after.CS.cs_model event

let local before after resp kind payload network_out app_out =
  if ST.unexpected_message_response before after resp network_out app_out then
    response before after resp
      (CS.ConnLocalEvent (CS.LocalFail CM.tls_unexpected_message_error))
      B.empty B.empty network_out app_out
  else
    let event = ID.indefinite_description_ghost CS.conn_event
      (fun event -> exists sent received.
        ST.legal_local_response before after resp kind payload
          event sent received network_out app_out) in
    let sent = ID.indefinite_description_ghost B.bytes
      (fun sent -> exists received.
        ST.legal_local_response before after resp kind payload
          event sent received network_out app_out) in
    let received = ID.indefinite_description_ghost B.bytes
      (fun received ->
        ST.legal_local_response before after resp kind payload
          event sent received network_out app_out) in
    response before after resp event sent received network_out app_out

let network before after resp input network_out app_out =
  match resp.ST.response.ST.status with
  | ST.NeedMoreInput -> assert (before == after)
  | ST.IllegalTransition -> assert (before == after)
  | ST.OutputBufferTooSmall -> assert False
  | ST.DecodeError ->
    response before after resp.ST.response
      (CS.ConnLocalEvent (CS.LocalFail CM.tls_decode_error))
      B.empty B.empty network_out app_out
  | ST.ConnectionFailed ->
    let alert = ID.indefinite_description_ghost T.alert_description
      (fun alert -> exists raw.
        ST.legal_network_response before after resp.ST.response
          (M.TlsAlert alert) raw network_out app_out) in
    let raw = ID.indefinite_description_ghost B.bytes
      (fun raw ->
        ST.legal_network_response before after resp.ST.response
          (M.TlsAlert alert) raw network_out app_out) in
    response before after resp.ST.response
      (ST.received_message_event (M.TlsAlert alert)) B.empty raw network_out app_out
  | ST.StepOk ->
    let raw = ST.server_network_consumed_prefix resp input in
    let msg = ID.indefinite_description_ghost M.tls_message
      (fun msg -> ST.server_decoded_message_event_projection
        before after resp.ST.response msg raw network_out app_out) in
    if ST.legal_network_response before after resp.ST.response msg raw network_out app_out then
      response before after resp.ST.response
        (ST.received_message_event msg) B.empty raw network_out app_out
    else (
      assert (ST.unexpected_message_response before after resp.ST.response network_out app_out);
      assert False)
