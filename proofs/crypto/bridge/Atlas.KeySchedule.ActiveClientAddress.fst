module Atlas.KeySchedule.ActiveClientAddress

module CS = TLS13.Spec.StateMachine
module W = TLS13.System.WireStep
module C = TLS13.Impl.Client.Types
module H = TLS13.Impl.Client.HandshakeTrace
module DS = TLS13.Impl.Client.Driver.State
module Drain = TLS13.Impl.Client.Drain
module B = TLS13.Bytes
module M = TLS13.Messages
module BS = Common.BufferedStream
module CL = TLS13.ConnectionLog
module ID = FStar.IndefiniteDescription
module Frame = Atlas.KeySchedule.ActiveReceiptFrame

let shape (s:CS.connection_state) = W.hellos_shape s.cs_model
let preserves (x y:CS.connection_state) = shape y /\ W.hs_hellos_stable x.cs_model y.cs_model /\
  (Some? (Frame.address x) ==> Frame.address y == Frame.address x)

private let event (x y:CS.connection_state) (e:CS.conn_event)
  : Lemma (requires shape x /\ CS.step_model x.cs_model e == Some y.cs_model /\ CS.legal_event x.cs_model e)
    (ensures preserves x y) =
  W.lemma_step_model_preserves_hellos x.cs_model e y.cs_model;
  match x.cs_model.model_handshake.hs_client_hello,x.cs_model.model_handshake.hs_server_hello with
  | Some _,Some _ | _ -> ()

private let failed (x y:CS.connection_state) (r:C.client_response) (net app:B.bytes)
  : Lemma (requires shape x /\ (C.unexpected_message_response x y r net app \/ C.bad_finished_response x y r net app \/
      C.decode_error_response x y r net app)) (ensures preserves x y) =
  if C.unexpected_message_response x y r net app then event x y (CS.ConnLocalEvent (CS.LocalFail C.tls_unexpected_message_error))
  else if C.bad_finished_response x y r net app then event x y (CS.ConnLocalEvent (CS.LocalFail C.tls_bad_finished_error))
  else event x y (CS.ConnLocalEvent (CS.LocalFail C.tls_decode_error))

private let local (x y:CS.connection_state) (r:C.client_response) (k:C.local_event_kind) (p net app:B.bytes)
  : Lemma (requires shape x /\ C.local_event_end_to_end_correct x y r k p net app) (ensures preserves x y) =
  if r.status <> C.StepOk then failed x y r net app else
    eliminate exists e sent received. C.legal_local_response x y r k p e sent received net app with (event x y e)

private let rec drain (x y:CS.connection_state) (n:nat)
  : Lemma (requires shape x /\ Drain.drain_chain n x y) (ensures preserves x y) (decreases n) =
  if n > 0 && x <> y then (
    let z = ID.indefinite_description_ghost CS.connection_state (fun z -> Drain.drain_step x z /\ Drain.drain_chain (n-1) z y) in
    let _,s = Drain.drain_step_witness x z in
    event x z (CS.ConnProtectedHandshake s); drain z y (n-1))

private let drained (x y:CS.connection_state)
  : Lemma (requires shape x /\ Drain.drained x y) (ensures preserves x y) =
  eliminate exists n. Drain.drain_chain n x y with (drain x y n)

private let network (x y:CS.connection_state) (r:C.client_buffer_response) (input n0 n a0 a:B.bytes)
  : Lemma (requires shape x /\ Drain.drained_network_bytes_end_to_end_correct x y r input n0 n a0 a) (ensures preserves x y) =
  let z = Drain.drained_network_middle x y r input n0 n a0 a in
  let resp = r.response in let raw = C.network_consumed_prefix input r.consumed_len in
  (if C.network_bytes_end_to_end_correct x z r input n0 n a0 a then (
    if C.response_stuttered x z resp n0 n a0 a then ()
    else if resp.status = C.DecodeError || (resp.status = C.IllegalTransition && r.consumed_len = 0sz) then failed x z resp n a
    else if r.consumed_len = 0sz then C.lemma_raw_record_parse_success_nonempty raw
    else (
      let msg = ID.indefinite_description_ghost M.tls_message (fun msg -> C.decoded_message_event_projection x z resp msg raw n a) in
      if C.unexpected_message_response x z resp n a then failed x z resp n a
      else event x z (CS.ConnNetworkEvent {CL.message_direction=CL.Received;message_value=msg})))
   else (
     let s = ID.indefinite_description_ghost CS.protected_handshake_step (fun s -> C.protected_handshake_step_correct x z resp s raw n a) in
     event x z (CS.ConnProtectedHandshake s)));
  drained z y

let step (s:H.step{H.valid s}) : Lemma (requires shape s.before) (ensures preserves s.before s.after) =
  match s.action with
  | H.Local r n a -> if r.ready_local_processed then
      eliminate exists p. C.local_event_end_to_end_correct s.before s.after r.ready_local_resp r.ready_local_action.next_local_kind p n a
      with (local s.before s.after r.ready_local_resp r.ready_local_action.next_local_kind p n a)
  | H.Drained -> drained s.before s.after
  | H.Network n0 n a0 a op -> match op.completed_drive_outcome with
    | BS.DriveYield v _ _ _ | BS.DriveReject v _ _ ->
      let rd = v.DS.buffered_network_read in
      network s.before s.after rd.network_read_buffer_resp (FStar.Ghost.reveal rd.network_read_prefix) n0 n a0 a
    | _ -> ()
