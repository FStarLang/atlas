module Atlas.KeySchedule.ActiveDirect

module I = Atlas.KeySchedule.ClientInput
module G = Atlas.KeySchedule.ActiveFragment
module CS = TLS13.Spec.StateMachine
module M = TLS13.Messages
module T = TLS13.Types
module CT = TLS13.Impl.Client.Types
module CM = TLS13.Impl.ConnectionState.Model
module Side = TLS13.Impl.Client.HandshakeSideInput
module Bounds = TLS13.Impl.ConnectionState.Bounds
module D = TLS13.Impl.Handle.Dispatch
module B = TLS13.Bytes

let hello (st:CS.connection_state) (n:nat) : bool =
  let m = st.cs_model in
  m.model_config.config_role = CS.ClientEndpoint &&
  m.model_control = CS.ControlHandshaking CS.HsClientHelloSent &&
  None? m.model_handshake.hs_server_hello && n <= Bounds.max_server_hello_len &&
  B.length m.model_handshake.hs_transcript <= Bounds.max_transcript_len - Bounds.max_server_hello_len &&
  (match m.model_handshake.hs_start with
   | Some s -> (match s.start_cipher_suites with
     | T.TLS_CHACHA20_POLY1305_SHA256::T.TLS_AES_128_GCM_SHA256::_ -> true | _ -> false)
   | None -> false)

let status (meta:I.metadata) (accept:G.ready) (sh:nat -> bool) (parsed:option M.tls_message) (n:nat) =
  match parsed with
  | None -> CT.DecodeError
  | Some (M.TlsHandshake m) ->
    (match m with
     | M.HelloRetryRequest ->
       if meta.client && meta.control = CS.ControlHandshaking CS.HsClientHelloSent
       then CT.ConnectionFailed else CT.IllegalTransition
     | M.ClientHello _ -> CT.IllegalTransition
     | M.ServerHello _ -> if sh n then CT.StepOk else CT.IllegalTransition
     | _ -> if accept m n then CT.StepOk else CT.IllegalTransition)
  | Some m -> Side.status meta.control m

let consumed (s:CT.client_status) (count:nat) =
  if s = CT.DecodeError || s = CT.IllegalTransition then 0 else count

let next (st:CS.connection_state) (s:CT.client_status) (parsed:option M.tls_message) (raw:B.bytes)
  : GTot CS.connection_state =
  match parsed with
  | None -> CM.local_fail_state st CM.tls_decode_error
  | Some (M.TlsHandshake m) ->
    if s = CT.IllegalTransition then CM.local_fail_state st CM.tls_unexpected_message_error else
    (match m with
     | M.ClientHello _ -> CM.local_fail_state st CM.tls_unexpected_message_error
     | M.HelloRetryRequest -> CM.received_hello_retry_request_rejected_state st raw
     | M.ServerHello v -> CM.received_server_hello_state st v raw
     | M.EncryptedExtensions v -> CM.received_encrypted_extensions_state st v raw
     | M.Certificate v -> CM.received_certificate_state st v raw
     | M.CertificateVerify v -> CM.received_certificate_verify_state st v raw
     | M.Finished v -> CM.received_server_finished_state st v raw)
  | Some m -> Side.after st m raw

let exact (before after:CS.connection_state) (r:CT.client_response) (parsed:option M.tls_message)
  (n:nat) (raw:B.bytes) (accept:G.ready)
  : Lemma (requires Side.active before /\ G.agrees before accept /\
      D.message_execution before after r parsed n raw)
    (ensures (let s = status (I.structural before) accept (hello before) parsed n in
      r.status == s /\ r.network_out_len == 0sz /\ r.app_out_len == 0sz /\ after == next before s parsed raw)) =
  match parsed with
  | Some (M.TlsHandshake (M.ServerHello _)) ->
    (match before.cs_model.model_handshake.hs_start with
     | Some v -> (match v.start_cipher_suites with
       | T.TLS_CHACHA20_POLY1305_SHA256::T.TLS_AES_128_GCM_SHA256::_ -> () | _ -> ())
     | None -> ())
  | Some (M.TlsHandshake m) -> (match m with
    | M.ClientHello _ | M.HelloRetryRequest | M.EncryptedExtensions _ | M.Certificate _
    | M.CertificateVerify _ | M.Finished _ | M.ServerHello _ -> ())
  | _ -> ()
