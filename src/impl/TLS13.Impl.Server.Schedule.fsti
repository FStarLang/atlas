module TLS13.Impl.Server.Schedule

#lang-pulse

open Pulse.Lib.Pervasives

module CS = TLS13.Spec.StateMachine
module CR = TLS13.Impl.ConnectionState.Repr
module ST = TLS13.Impl.Server.Types
module Q = TLS13.Impl.ConnectionState.Queries

type server = CR.connection_state

let connection_exactly (s:server) (st:CS.connection_state) : slprop =
  CR.connection_exactly s st

let flight_available (st:CS.connection_state) : prop =
  Q.server_extensions_gate st \/ Q.server_certificate_gate st \/ Q.server_signing_gate st \/
  Q.server_verify_gate st \/ Q.server_finished_gate st

let installation_kind (st:CS.connection_state) : option ST.local_event_kind =
  let keys = st.cs_model.model_handshake.hs_keys in
  match st.cs_model.model_control with
  | CS.ControlHandshaking CS.HsServerHelloSent ->
    (match keys.ks_handshake_secret, keys.ks_server_handshake_traffic, keys.ks_client_handshake_traffic with
     | Some _, None, _ -> Some ST.LocalInstallServerHandshakeTrafficKeys
     | Some _, Some _, None -> Some ST.LocalInstallClientHandshakeTrafficKeys
     | _, _, _ -> None)
  | CS.ControlHandshaking CS.HsServerFinishedSent ->
    (match keys.ks_master_secret, keys.ks_server_application_traffic with
     | Some _, None -> Some ST.LocalInstallServerApplicationTrafficKeys
     | _, _ -> None)
  | CS.ControlHandshaking CS.HsClientFinishedReceived ->
    (match keys.ks_master_secret, keys.ks_client_application_traffic with
     | Some _, None -> Some ST.LocalInstallClientApplicationTrafficKeys
     | _, _ -> None)
  | _ -> None

let installation_available (st:CS.connection_state) : prop =
  Some? (installation_kind st)

let local_available (st:CS.connection_state) : prop =
  flight_available st \/ installation_available st

let flight_gate (st:CS.connection_state) (kind:ST.local_event_kind) : prop =
  (match installation_kind st with | None -> True | Some selected -> kind == selected) /\
  (match kind with
  | ST.LocalSendEncryptedExtensions -> Q.server_extensions_gate st
  | ST.LocalSendCertificate -> Q.server_certificate_gate st
  | ST.LocalSignCertificateVerify -> Q.server_signing_gate st
  | ST.LocalSendCertificateVerify -> Q.server_verify_gate st
  | ST.LocalSendServerFinished -> Q.server_finished_gate st
  | _ -> True)

let flight_decision (st:CS.connection_state) (action:ST.next_local_action) : prop =
  (local_available st ==> action.next_local_ready) /\
  (action.next_local_ready ==> flight_gate st action.next_local_kind)

fn next_local_action
  (s:server)
  requires connection_exactly s 'st0 **
           pure (ST.server_state_correct 'st0)
  returns action:ST.next_local_action
  ensures connection_exactly s 'st0 **
          pure (ST.server_state_correct 'st0 /\
                flight_decision 'st0 action /\
                ST.next_local_action_sound 'st0 action)
