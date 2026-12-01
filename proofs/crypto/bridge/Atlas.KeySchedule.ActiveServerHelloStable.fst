module Atlas.KeySchedule.ActiveServerHelloStable

// Past HsClientHelloReceived no legal step changes either hello (or the
// configuration), and the control never returns to a pre-hello stage. Pure
// state-machine fact, for either role.

open TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module Hello = Atlas.KeySchedule.ActiveClientHelloStable
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

let kept (m n:connection_model) : prop =
  Hello.late n.model_control /\ n.model_handshake.hs_server_hello == m.model_handshake.hs_server_hello /\
  n.model_handshake.hs_client_hello == m.model_handshake.hs_client_hello /\ n.model_config == m.model_config

private let handshake (m after:connection_model) (d:CL.direction) (msg:M.handshake_msg)
  : Lemma (requires Hello.late m.model_control /\ legal_handshake_message m d msg /\ step_handshake_message m d msg == Some after)
    (ensures kept m after) =
  match d,msg,m.model_control with
  | CL.Received,M.Finished _,_ ->
    (match m.model_handshake.hs_keys.ks_master_secret with | Some _ | None -> ())
  | CL.Received,M.Certificate cert,_ ->
    (match TLS13.Wire.Semantics.certificate_entries cert with | [] -> () | _::_ -> ())
  | _ -> ()

private let local (m after:connection_model) (e:local_event)
  : Lemma (requires Hello.late m.model_control /\ legal_local_event m e /\ step_local_event m e == Some after)
    (ensures kept m after) =
  match e,m.model_control with
  | LocalInstallTrafficKeys _,ControlHandshaking stage
  | LocalInstallTrafficKeysForRole _,ControlHandshaking stage -> ()
  | _ -> ()

let event (m after:connection_model) (e:conn_event)
  : Lemma (requires Hello.late m.model_control /\ legal_event m e /\ step_model m e == Some after)
    (ensures kept m after) =
  match e with
  | ConnLocalEvent l -> local m after l
  | ConnNetworkEvent msg -> (match msg.CL.message_value with
    | M.TlsHandshake hs -> handshake m after msg.CL.message_direction hs
    | _ -> ())
  | ConnProtectedHandshake s ->
    if s.protected_handshake_buffering then ()
    else (match step_handshake_message m CL.Received s.protected_handshake_message with
      | None -> ()
      | Some plain -> handshake m plain CL.Received s.protected_handshake_message)

let delta (x y:connection_state) (d:connection_delta)
  : Lemma (requires Hello.late x.cs_model.model_control /\ legal_connection_delta x d y) (ensures kept x.cs_model y.cs_model) =
  event x.cs_model y.cs_model d.delta_event
