module Atlas.KeySchedule.ActiveClientWriterStable

// From the installation of its handshake traffic keys until it sends its own
// Finished, a client's record writer stays at the handshake epoch with keys
// present and sequence number 0, and it has not installed its application
// write secret before verifying the server Finished (RFC 8446 §7.1: the client
// application traffic secret is derived only from the transcript through the
// server Finished). Both facts hold for every legal state-machine event, so
// ActiveClientStepLift carries them across every admitted client quantum,
// whatever bytes the attacker delivers.

open TLS13.Spec.StateMachine
module R = TLS13.Record.Spec
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module Lift = Atlas.KeySchedule.ActiveClientStepLift
module N = Atlas.KeySchedule.ActiveHandshake
module Session = Atlas.KeySchedule.ActiveClientSession
module Reach = TLS13.Spec.StateMachine.Reachability
module RTC = FStar.ReflexiveTransitiveClosure
module ID = FStar.IndefiniteDescription
module P = Atlas.KeySchedule.ClientInstallationPrefix
module Keys = Atlas.KeySchedule.ActivePairSetupInstall
module PS = Atlas.KeySchedule.ActivePairClientSetup
module B = TLS13.Bytes

let writer (m:connection_model) : prop =
  let w = m.model_record.record_write in
  w.R.epoch == R.Handshake /\ Some? w.R.key /\ Some? w.R.static_iv /\ w.R.seq == 0

let good (m:connection_model) : prop =
  m.model_config.config_role == ClientEndpoint /\
  (match m.model_control with
   | ControlHandshaking HsServerHelloReceived
   | ControlHandshaking HsEncryptedExtensionsReceived
   | ControlHandshaking HsCertificateReceived
   | ControlHandshaking HsCertificateValidated
   | ControlHandshaking HsCertificateVerifyReceived
   | ControlHandshaking HsCertificateVerifyVerified
   | ControlHandshaking HsServerFinishedReceived ->
     writer m /\ m.model_handshake.hs_keys.ks_client_application_traffic == None
   | ControlHandshaking HsServerFinishedVerified -> writer m
   | ControlApplicationData | ControlClosing | ControlClosed | ControlFailed _ -> True
   | _ -> False)

#push-options "--fuel 2 --ifuel 2 --z3rlimit 40"
private let local (m a:connection_model) (l:local_event)
  : Lemma (requires good m /\ legal_local_event m l /\ step_local_event m l == Some a) (ensures good a) =
  match l with
  | LocalInstallTrafficKeys i -> (match i.install_epoch,i.install_direction with | _ -> ())
  | LocalInstallTrafficKeysForRole r -> (match r.install_payload.install_epoch,r.install_payload.install_direction with | _ -> ())
  | _ -> ()

private let handshake (m a:connection_model) (d:CL.direction) (msg:M.handshake_msg)
  : Lemma (requires good m /\ legal_handshake_message m d msg /\ step_handshake_message m d msg == Some a) (ensures good a) =
  match d,msg with
  | CL.Received,M.Finished _ -> (match m.model_handshake.hs_keys.ks_master_secret with | Some _ | None -> ())
  | CL.Received,M.Certificate cert -> (match TLS13.Wire.Semantics.certificate_entries cert with | [] -> () | _::_ -> ())
  | _ -> ()

let event (m a:connection_model) (e:conn_event)
  : Lemma (requires good m /\ legal_event m e /\ step_model m e == Some a) (ensures good a) =
  match e with
  | ConnLocalEvent l -> local m a l
  | ConnNetworkEvent msg -> (match msg.CL.message_value with
    | M.TlsHandshake hs -> handshake m a msg.CL.message_direction hs
    | _ -> ())
  | ConnProtectedHandshake s ->
    if s.protected_handshake_buffering then ()
    else (match step_handshake_message m CL.Received s.protected_handshake_message with
      | None -> ()
      | Some plain -> handshake m plain CL.Received s.protected_handshake_message)
#pop-options

let stable () : Lemma (Lift.stable good) =
  introduce forall (m a:connection_model) (e:conn_event). good m /\ legal_event m e /\ step_model m e == Some a ==> good a
  with introduce _ ==> _ with event m a e

let action (st:connection_state) (#n #cap:nat) (q:N.quantum connection_state N.Client n cap)
  : Lemma (requires Session.action st q /\ good st.cs_model) (ensures good q.local'.cs_model) =
  stable (); Lift.action good st q

// Reachability (stage-gated, see TLS13.ConnectionState.HandshakeSeqZero): an
// application client install is legal only at HsServerFinishedVerified, so no
// reachable state on the chain before it holds a client application secret.
let early (c:connection_control_state) : bool =
  match c with
  | ControlNew | ControlHandshaking HsNotStarted | ControlHandshaking HsStarted
  | ControlHandshaking HsClientHelloSent | ControlHandshaking HsServerHelloReceived
  | ControlHandshaking HsEncryptedExtensionsReceived | ControlHandshaking HsCertificateReceived
  | ControlHandshaking HsCertificateValidated | ControlHandshaking HsCertificateVerifyReceived
  | ControlHandshaking HsCertificateVerifyVerified | ControlHandshaking HsServerFinishedReceived -> true
  | _ -> false

let unapplied (st:connection_state) : prop =
  early st.cs_model.model_control ==> st.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None

#push-options "--fuel 2 --ifuel 4 --z3rlimit 80"
private let unapplied_step (st0 st1:connection_state)
  : Lemma (requires unapplied st0 /\ Reach.connection_state_single_step st0 st1) (ensures unapplied st1) =
  let d = ID.indefinite_description_ghost connection_delta (fun d -> legal_connection_delta st0 d st1) in
  assert (legal_connection_delta st0 d st1)
#pop-options

let unapplied_reachable (st:connection_state)
  : Lemma (requires Reach.connection_state_consistent st) (ensures unapplied st) =
  introduce forall (x y:connection_state). unapplied x /\ Reach.connection_state_single_step x y ==> unapplied y
  with introduce _ ==> _ with unapplied_step x y;
  RTC.stable_on_closure Reach.connection_state_single_step unapplied ();
  assert (unapplied (initial st.cs_model.model_config));
  assert (Reach.connection_state_evolves (initial st.cs_model.model_config) st)

// The installed reader of the key-schedule prefix starts in [good].
let entry (cfg:connection_config) (raw:B.bytes) (origin:connection_state{P.pending origin})
  (rd:Atlas.KeySchedule.ActivePairReaderState.result) (ep:Atlas.KeySchedule.ActiveBufferedEndpoint.local) (out:N.status)
  : Lemma (requires Keys.next cfg raw origin (PS.Installed rd) ep out) (ensures good ep.conn.cs_model) =
  P.state_frame origin 2; P.phase_control origin 2;
  unapplied_reachable ep.conn
