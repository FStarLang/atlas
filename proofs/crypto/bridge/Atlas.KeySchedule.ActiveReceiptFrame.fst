module Atlas.KeySchedule.ActiveReceiptFrame

module A = Atlas.KeySchedule.ActiveReportHandle
module CS = TLS13.Spec.StateMachine
module R = TLS13.Spec.StateMachine.Reachability
module M = TLS13.Messages
module CL = TLS13.ConnectionLog
module Link = TLS13.ConnectionState.ServerHelloSelectionLink
module ST = TLS13.Impl.Server.Types
module H = TLS13.Impl.Server.HandshakeTrace
module LT = TLS13.Impl.Server.LocalTrace
module CM = TLS13.Impl.ConnectionState.Model
module B = TLS13.Bytes
module BS = Common.BufferedStream

let address (st:CS.connection_state) = A.address st.cs_model.model_handshake

private let same (x y:CS.connection_state) : Lemma
  (requires x.cs_model.model_handshake.hs_client_hello == y.cs_model.model_handshake.hs_client_hello /\
    x.cs_model.model_handshake.hs_server_hello == y.cs_model.model_handshake.hs_server_hello)
  (ensures address x == address y) =
  match x.cs_model.model_handshake.hs_client_hello,x.cs_model.model_handshake.hs_server_hello with
  | Some _,Some _ | _ -> ()

private let delta (x y:CS.connection_state) (d:CS.connection_delta)
  : Lemma (requires CS.legal_connection_delta x d y /\ R.connection_state_consistent y /\
    x.cs_model.model_config.config_role == CS.ServerEndpoint /\
    (match d.delta_event with
     | CS.ConnNetworkEvent ev -> (match ev.message_direction,ev.message_value with
       | CL.Sent,M.TlsHandshake (M.ServerHello _) ->
         x.cs_model.model_control <> CS.ControlHandshaking CS.HsClientHelloReceived | _ -> True)
     | _ -> True))
    (ensures address x == address y) =
  match d.delta_event with
  | CS.ConnProtectedHandshake _ -> false_elim ()
  | CS.ConnLocalEvent e -> (match e with | CS.LocalFail _ -> same x y | _ -> same x y)
  | CS.ConnNetworkEvent ev -> (match ev.message_direction,ev.message_value with
    | CL.Received,M.TlsHandshake (M.ClientHello _) ->
      TLS13.ConnectionState.Lemmas.lemma_step_model_preserves_config x.cs_model d.delta_event y.cs_model;
      Link.lemma_consistent_server_hello_none_pre_send y;
      assert (x.cs_model.model_handshake.hs_server_hello == y.cs_model.model_handshake.hs_server_hello)
    | CL.Sent,M.TlsHandshake (M.ServerHello _) | CL.Received,M.TlsHandshake (M.ServerHello _)
    | CL.Sent,M.TlsHandshake (M.ClientHello _) -> false_elim ()
    | _,_ -> same x y)

private let local (id sk:B.bytes) (op:LT.step{LT.valid id sk op})
  : Lemma (requires op.before.cs_model.model_control <> CS.ControlHandshaking CS.HsClientHelloReceived)
    (ensures address op.before == address op.after) =
  if op.response.status = ST.StepOk then
    eliminate exists e sent received. ST.legal_local_response op.before op.after op.response op.kind B.empty
      e sent received op.network op.application
    with (delta op.before op.after {CS.delta_event=e;delta_raw_sent=sent;delta_raw_received=received})
  else delta op.before op.after {CS.delta_event=CS.ConnLocalEvent (CS.LocalFail CM.tls_unexpected_message_error);
    delta_raw_sent=B.empty;delta_raw_received=B.empty}

private let read (x y:CS.connection_state) (r:ST.server_buffer_response) (input net app:B.bytes)
  : Lemma (requires ST.server_end_to_end_invariant x /\ ST.server_end_to_end_invariant y /\
      ST.server_network_consumed_input_projection x y r input net app)
    (ensures address x == address y) =
  match r.response.status with
  | ST.StepOk ->
    let raw = ST.server_network_consumed_prefix r input in
    let m = FStar.IndefiniteDescription.indefinite_description_ghost M.tls_message
      (fun m -> ST.legal_network_response x y r.response m raw net app) in
    delta x y (ST.received_message_delta m raw)
  | ST.DecodeError -> delta x y {CS.delta_event=CS.ConnLocalEvent (CS.LocalFail CM.tls_decode_error);
      delta_raw_sent=B.empty;delta_raw_received=B.empty}
  | ST.ConnectionFailed ->
    eliminate exists alert raw. y == CM.received_alert_failure_state x alert raw /\
      FStar.Seq.equal raw (ST.server_network_consumed_prefix r input) /\
      ST.legal_network_response x y r.response (M.TlsAlert alert) raw net app /\
      TLS13.Spec.StateMachine.Canonical.received_event_nonempty_decode_projection x.cs_model
        (ST.received_message_event (M.TlsAlert alert)) raw
    with (delta x y (ST.received_message_delta (M.TlsAlert alert) raw))
  | _ -> ()

let nonflight (id sk:B.bytes) (s:H.step{H.valid id sk s})
  : Lemma (requires (match s.action with | H.Flight _ _ _ -> False | _ -> True))
    (ensures address s.before == address s.after) =
  match s.action with
  | H.Local _ [op] -> local id sk op
  | H.Local _ [] | H.StoppedRefresh _ _ -> ()
  | H.Local _ (_::_::_) | H.Flight _ _ _ -> false_elim ()
  | H.StartServer -> same s.before s.after
  | H.Network _ net _ app result ->
    match result.completed_drive_outcome with
    | BS.DriveYield nr _ _ _ | BS.DriveReject nr _ _ ->
      let v = nr.buffered_network_read in
      read s.before s.after v.network_read_buffer_resp (FStar.Ghost.reveal v.network_read_prefix) net app
    | BS.DriveExhausted -> () | _ -> false_elim ()

let server (id sk:B.bytes) (s:H.step{H.valid id sk s}) : Lemma
  (Some? (address s.before) ==> address s.after == address s.before) =
  match s.action with | H.Flight _ _ _ ->
    reveal_opaque (`%TLS13.Impl.Server.Driver.BufferedHandshake.server_hello_produced)
      TLS13.Impl.Server.Driver.BufferedHandshake.server_hello_produced;
    Link.lemma_consistent_server_hello_none_pre_send s.before
  | _ -> nonflight id sk s
