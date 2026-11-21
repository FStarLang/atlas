module TLS13.Impl.Client.HandshakeSideInput

module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module CM = TLS13.Impl.ConnectionState.Model
module B = TLS13.Bytes
module M = TLS13.Messages
module T = TLS13.Types

let active (s:CS.connection_state) =
  CS.ControlNew? s.cs_model.model_control || CS.ControlHandshaking? s.cs_model.model_control

let status (control:CS.connection_control_state) (msg:M.tls_message) : CT.client_status =
  match msg with
  | M.TlsChangeCipherSpec -> if CS.ControlHandshaking? control then CT.StepOk else CT.IllegalTransition
  | M.TlsAlert a -> if a = T.Close_notify then CT.IllegalTransition else CT.ConnectionFailed
  | _ -> CT.IllegalTransition

let after (s:CS.connection_state) (msg:M.tls_message) (raw:B.bytes) : GTot CS.connection_state =
  match status s.cs_model.model_control msg,msg with
  | CT.StepOk,M.TlsChangeCipherSpec -> CM.received_change_cipher_spec_state s raw
  | CT.ConnectionFailed,M.TlsAlert a -> CM.received_alert_failure_state s a raw
  | _,_ -> CM.local_fail_state s CM.tls_unexpected_message_error

let result (s t:CS.connection_state) (r:CT.client_response) (msg:M.tls_message) (raw:B.bytes) : prop =
  active s ==> r.network_out_len == 0sz /\ r.app_out_len == 0sz /\
    r.status == status s.cs_model.model_control msg /\ t == after s msg raw
