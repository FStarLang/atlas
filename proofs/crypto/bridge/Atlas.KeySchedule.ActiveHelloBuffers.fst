module Atlas.KeySchedule.ActiveHelloBuffers

module S = TLS13.Spec.StateMachine
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module R = TLS13.Spec.StateMachine.Reachability
module CL = TLS13.ConnectionLog
module RTC = FStar.ReflexiveTransitiveClosure

let buffers (h:S.handshake_state) =
  (match h.hs_client_hello with | None -> True | Some ch -> h.hs_buffers.hb_client_hello_bytes == W.serialize_handshake (M.ClientHello ch)) /\
  (match h.hs_server_hello with | None -> True | Some sh -> h.hs_buffers.hb_server_hello_bytes == W.serialize_handshake (M.ServerHello sh))

let shape (m:S.connection_model) = buffers m.model_handshake

let handshake (m:S.connection_model{shape m}) (dir:S.direction) (hm:M.handshake_msg) (out:S.connection_model) :
  Lemma (S.step_handshake_message m dir hm == Some out ==> shape out) =
  match dir with | CL.Sent | CL.Received ->
  (match hm with | M.ClientHello _ | M.ServerHello _ | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _
    | M.Finished _ | _ -> ())

let network (m:S.connection_model{shape m}) (dir:S.direction) (msg:M.tls_message) (out:S.connection_model) :
  Lemma (S.step_tls_message m dir msg == Some out ==> shape out) =
  match msg with | M.TlsHandshake hm -> handshake m dir hm out | _ -> ()

let local (m:S.connection_model{shape m}) (ev:S.local_event) (out:S.connection_model) :
  Lemma (S.legal_local_event m ev /\ S.step_local_event m ev == Some out ==> shape out) =
  match ev with | S.LocalSelectServerParameters _ | _ -> ()

let protected_step (m:S.connection_model{shape m}) (step:S.protected_handshake_step) (out:S.connection_model) :
  Lemma (S.step_protected_handshake m step == Some out ==> shape out) =
  if step.protected_handshake_buffering then () else
  match S.step_handshake_message m CL.Received step.protected_handshake_message with
  | None -> () | Some stepped -> handshake m CL.Received step.protected_handshake_message stepped

let stable (x y:S.connection_state) :
  Lemma (requires shape x.cs_model /\ R.connection_state_single_step x y) (ensures shape y.cs_model) =
  eliminate exists (delta:S.connection_delta). S.legal_connection_delta x delta y with (
    match delta.delta_event with
    | S.ConnNetworkEvent msg -> network x.cs_model msg.CL.message_direction msg.CL.message_value y.cs_model
    | S.ConnLocalEvent ev -> local x.cs_model ev y.cs_model
    | S.ConnProtectedHandshake step -> protected_step x.cs_model step y.cs_model)

let connection (s:S.connection_state) = shape s.cs_model

let reachable (s:S.connection_state{R.connection_state_consistent s}) : Lemma (connection s) =
  let p = connection in
  introduce forall (x y:S.connection_state). p x /\ R.connection_state_single_step x y ==> p y
    with introduce _ ==> _ with stable x y;
  let h : squash (forall (x y:S.connection_state). {:pattern (p y); (R.connection_state_single_step x y)}
    p x /\ R.connection_state_single_step x y ==> p y) = () in
  RTC.stable_on_closure R.connection_state_single_step p h;
  assert (p (S.initial s.cs_model.model_config));
  assert (R.connection_state_evolves (S.initial s.cs_model.model_config) s)
