module Atlas.KeySchedule.ActiveClientHelloStable

// Once a client has sent its ClientHello and received a ServerHello, no later
// legal step of the connection state machine changes either hello, the
// startup offer, or (once derived) the DH shared secret. The handshake-key
// address of ActiveReportHandle and the traffic material of
// ActiveTargetMaterial are functions of these fields only, so the key a client
// uses for every later protected read and for its Finished check is fixed by
// its ServerHello transcript. Pure state-machine fact: no scheduler or
// attacker assumption.

open TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module Reach = TLS13.Spec.StateMachine.Reachability
module RTC = FStar.ReflexiveTransitiveClosure
module ID = FStar.IndefiniteDescription
module C = TLS13.Impl.Client.Types
module H = TLS13.Impl.Client.HandshakeTrace
module DS = TLS13.Impl.Client.Driver.State
module Drain = TLS13.Impl.Client.Drain
module B = TLS13.Bytes
module BS = Common.BufferedStream

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

let late (c:connection_control_state) =
  match c with
  | ControlNew | ControlHandshaking HsNotStarted | ControlHandshaking HsStarted
  | ControlHandshaking HsClientHelloSent | ControlHandshaking HsAwaitingClientHello
  | ControlHandshaking HsClientHelloReceived -> false
  | _ -> true

let fixed (m n:connection_model) : prop =
  let h = m.model_handshake in let g = n.model_handshake in
  g.hs_client_hello == h.hs_client_hello /\ g.hs_server_hello == h.hs_server_hello /\
  g.hs_start == h.hs_start /\ n.model_config == m.model_config /\
  (Some? h.hs_keys.ks_shared_secret ==> g.hs_keys.ks_shared_secret == h.hs_keys.ks_shared_secret)

let entered (m:connection_model) : prop =
  m.model_config.config_role == ClientEndpoint /\ late m.model_control

private let handshake (m after:connection_model) (d:CL.direction) (msg:M.handshake_msg)
  : Lemma (requires entered m /\ legal_handshake_message m d msg /\ step_handshake_message m d msg == Some after)
    (ensures fixed m after) =
  match d,msg,m.model_control with
  | CL.Received,M.Finished _,_ ->
    (match m.model_handshake.hs_keys.ks_master_secret with | Some _ | None -> ())
  | CL.Received,M.Certificate cert,_ ->
    (match TLS13.Wire.Semantics.certificate_entries cert with | [] -> () | _::_ -> ())
  | _ -> ()

private let local (m after:connection_model) (e:local_event)
  : Lemma (requires entered m /\ legal_local_event m e /\ step_local_event m e == Some after)
    (ensures fixed m after) =
  match e,m.model_control with
  | LocalInstallTrafficKeys _,ControlHandshaking stage
  | LocalInstallTrafficKeysForRole _,ControlHandshaking stage -> ()
  | _ -> ()

let event (m after:connection_model) (e:conn_event)
  : Lemma (requires entered m /\ legal_event m e /\ step_model m e == Some after)
    (ensures fixed m after) =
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

let step_entered (m after:connection_model) (e:conn_event)
  : Lemma (requires entered m /\ legal_event m e /\ step_model m e == Some after)
    (ensures entered after) =
  event m after e;
  match e with
  | ConnLocalEvent l -> ()
  | ConnNetworkEvent msg -> ()
  | ConnProtectedHandshake s -> ()

// From any client state that has received its ServerHello, every reachable
// successor keeps the hellos, offer, configuration and derived secret.
let evolves (st0 st1:connection_state)
  : Lemma (requires entered st0.cs_model /\ Reach.connection_state_evolves st0 st1)
    (ensures entered st1.cs_model /\ fixed st0.cs_model st1.cs_model) =
  let p (x:connection_state) = entered x.cs_model /\ fixed st0.cs_model x.cs_model in
  let single (x y:connection_state) : Lemma
    (p x /\ Reach.connection_state_single_step x y ==> p y) =
    if Reach.connection_state_single_step x y && p x then (
      let d = ID.indefinite_description_ghost connection_delta (fun d -> legal_connection_delta x d y) in
      event x.cs_model y.cs_model d.delta_event;
      step_entered x.cs_model y.cs_model d.delta_event) in
  FStar.Classical.forall_intro_2 single;
  RTC.stable_on_closure Reach.connection_state_single_step p ()

// Lift to every validated client step (local action, drain or network drive),
// following the event decomposition of ActiveClientAddress.step.

let keeps (x y:connection_state) : prop =
  entered x.cs_model ==> entered y.cs_model /\ fixed x.cs_model y.cs_model

private let ev (x y:connection_state) (e:conn_event)
  : Lemma (requires step_model x.cs_model e == Some y.cs_model /\ legal_event x.cs_model e) (ensures keeps x y) =
  if entered x.cs_model then step_entered x.cs_model y.cs_model e

private let failed (x y:connection_state) (r:C.client_response) (net app:B.bytes)
  : Lemma (requires C.unexpected_message_response x y r net app \/ C.bad_finished_response x y r net app \/
      C.decode_error_response x y r net app) (ensures keeps x y) =
  if C.unexpected_message_response x y r net app then ev x y (ConnLocalEvent (LocalFail C.tls_unexpected_message_error))
  else if C.bad_finished_response x y r net app then ev x y (ConnLocalEvent (LocalFail C.tls_bad_finished_error))
  else ev x y (ConnLocalEvent (LocalFail C.tls_decode_error))

private let local_action (x y:connection_state) (r:C.client_response) (k:C.local_event_kind) (p net app:B.bytes)
  : Lemma (requires C.local_event_end_to_end_correct x y r k p net app) (ensures keeps x y) =
  if r.status <> C.StepOk then failed x y r net app else
    eliminate exists e sent received. C.legal_local_response x y r k p e sent received net app with (ev x y e)

private let rec drain (x y:connection_state) (n:nat)
  : Lemma (requires Drain.drain_chain n x y) (ensures keeps x y) (decreases n) =
  if n > 0 && x <> y then (
    let z = ID.indefinite_description_ghost connection_state (fun z -> Drain.drain_step x z /\ Drain.drain_chain (n-1) z y) in
    let _,s = Drain.drain_step_witness x z in
    ev x z (ConnProtectedHandshake s); drain z y (n-1))

private let drained (x y:connection_state)
  : Lemma (requires Drain.drained x y) (ensures keeps x y) =
  eliminate exists n. Drain.drain_chain n x y with (drain x y n)

private let network (x y:connection_state) (r:C.client_buffer_response) (input n0 n a0 a:B.bytes)
  : Lemma (requires Drain.drained_network_bytes_end_to_end_correct x y r input n0 n a0 a) (ensures keeps x y) =
  let z = Drain.drained_network_middle x y r input n0 n a0 a in
  let resp = r.response in let raw = C.network_consumed_prefix input r.consumed_len in
  (if C.network_bytes_end_to_end_correct x z r input n0 n a0 a then (
    if C.response_stuttered x z resp n0 n a0 a then ()
    else if resp.status = C.DecodeError || (resp.status = C.IllegalTransition && r.consumed_len = 0sz) then failed x z resp n a
    else if r.consumed_len = 0sz then C.lemma_raw_record_parse_success_nonempty raw
    else (
      let msg = ID.indefinite_description_ghost M.tls_message (fun msg -> C.decoded_message_event_projection x z resp msg raw n a) in
      if C.unexpected_message_response x z resp n a then failed x z resp n a
      else ev x z (ConnNetworkEvent {CL.message_direction=CL.Received;message_value=msg})))
   else (
     let s = ID.indefinite_description_ghost protected_handshake_step (fun s -> C.protected_handshake_step_correct x z resp s raw n a) in
     ev x z (ConnProtectedHandshake s)));
  drained z y

let step (s:H.step{H.valid s}) : Lemma (keeps s.before s.after) =
  match s.action with
  | H.Local r n a -> if r.ready_local_processed then
      eliminate exists p. C.local_event_end_to_end_correct s.before s.after r.ready_local_resp r.ready_local_action.next_local_kind p n a
      with (local_action s.before s.after r.ready_local_resp r.ready_local_action.next_local_kind p n a)
  | H.Drained -> drained s.before s.after
  | H.Network n0 n a0 a op -> match op.completed_drive_outcome with
    | BS.DriveYield v _ _ _ | BS.DriveReject v _ _ ->
      let rd = v.DS.buffered_network_read in
      network s.before s.after rd.network_read_buffer_resp (FStar.Ghost.reveal rd.network_read_prefix) n0 n a0 a
    | _ -> ()

module Session = Atlas.KeySchedule.ActiveClientSession
module N = Atlas.KeySchedule.ActiveHandshake
module Addr = Atlas.KeySchedule.ActiveReportHandle

// Every quantum admitted by the client contract (the kernel's Check.spec).
let action (st:connection_state) (#n #cap:nat) (q:N.quantum connection_state N.Client n cap)
  : Lemma (requires Session.action st q) (ensures keeps st q.local') =
  if q.local' == st then () else
  eliminate exists (s:H.step). H.valid s /\ Atlas.KeySchedule.ActiveClientJournal.exact s.before /\
    Atlas.KeySchedule.ActiveClientJournal.exact s.after /\ s.before == st /\ s.after == q.local' /\
    Atlas.KeySchedule.ActiveClientQuantum.new_milestones s == q.milestones
  with step s

let fixed_trans (a b c:connection_model)
  : Lemma (requires fixed a b /\ fixed b c) (ensures fixed a c) = ()

// The ServerHello address (hence, by ActiveTargetMaterial.traffic, the
// server handshake traffic secret) never moves once fixed.
let address (m n:connection_model)
  : Lemma (requires fixed m n) (ensures Addr.address n.model_handshake == Addr.address m.model_handshake) =
  Addr.hello_address n m
