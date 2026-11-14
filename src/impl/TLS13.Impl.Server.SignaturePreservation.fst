module TLS13.Impl.Server.SignaturePreservation

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module CM = TLS13.Impl.ConnectionState.Model
module ST = TLS13.Impl.Server.Types
module M = TLS13.Messages
module ID = FStar.IndefiniteDescription

#set-options "--z3rlimit 10 --fuel 3 --ifuel 1"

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
