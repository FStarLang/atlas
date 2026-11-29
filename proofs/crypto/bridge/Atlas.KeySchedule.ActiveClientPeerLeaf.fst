module Atlas.KeySchedule.ActiveClientPeerLeaf

// A client's validated peer is the chain validation of the certificate it
// holds: its public key is that certificate's leaf entry. The certificate
// signature check is therefore a function of the client's public view.

open TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module Sem = TLS13.Wire.Semantics
module X = TLS13.X509.Spec
module Reach = TLS13.Spec.StateMachine.Reachability
module RTC = FStar.ReflexiveTransitiveClosure
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

let early (c:connection_control_state) : bool = match c with
  | ControlNew | ControlHandshaking HsStarted | ControlHandshaking HsClientHelloSent
  | ControlHandshaking HsServerHelloReceived | ControlHandshaking HsEncryptedExtensionsReceived -> true
  | _ -> false

let bound (m:connection_model) : prop =
  (early m.model_control ==> None? m.model_handshake.hs_validated_peer) /\
  (match m.model_handshake.hs_validated_peer with
  | None -> True
  | Some p -> (match m.model_handshake.hs_certificate with
    | None -> False
    | Some cert -> X.validate_chain m.model_config.config_server_name m.model_config.config_validation_time
        m.model_config.config_trust_store (Sem.certificate_entries cert) == Some p))

private let handshake (m after:connection_model) (d:CL.direction) (msg:M.handshake_msg)
  : Lemma (requires bound m /\ legal_handshake_message m d msg /\
      step_handshake_message m d msg == Some after) (ensures bound after) =
  match d,msg,m.model_control with
  | CL.Received,M.Certificate _,ControlHandshaking HsEncryptedExtensionsReceived -> ()
  | _ -> ()

private let local (m after:connection_model) (e:local_event)
  : Lemma (requires bound m /\ legal_local_event m e /\ step_local_event m e == Some after)
    (ensures bound after) =
  match e with
  | LocalValidateCertificate _ -> ()
  | _ -> ()

private let event (m after:connection_model) (e:conn_event)
  : Lemma (requires bound m /\ legal_event m e /\ step_model m e == Some after)
    (ensures bound after) =
  match e with
  | ConnLocalEvent l -> local m after l
  | ConnNetworkEvent msg -> (match msg.message_value with
    | M.TlsHandshake hs -> handshake m after msg.message_direction hs
    | _ -> ())
  | ConnProtectedHandshake s ->
    if s.protected_handshake_buffering then ()
    else (
      match step_handshake_message m CL.Received s.protected_handshake_message with
      | None -> ()
      | Some plain -> handshake m plain CL.Received s.protected_handshake_message)

let reachable (st:connection_state)
  : Lemma (requires Reach.connection_state_consistent st) (ensures bound st.cs_model) =
  let p (x:connection_state) = bound x.cs_model in
  let single (x y:connection_state) : Lemma
    (p x /\ Reach.connection_state_single_step x y ==> p y) =
    if Reach.connection_state_single_step x y /\ p x then (
      let d = ID.indefinite_description_ghost connection_delta (fun d -> legal_connection_delta x d y) in
      event x.cs_model y.cs_model d.delta_event) in
  FStar.Classical.forall_intro_2 single;
  RTC.stable_on_closure Reach.connection_state_single_step p ()
