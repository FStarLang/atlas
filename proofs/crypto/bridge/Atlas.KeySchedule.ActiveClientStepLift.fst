module Atlas.KeySchedule.ActiveClientStepLift

// Any predicate on connection models that every legal state-machine event
// preserves is kept by every quantum the client contract admits (local
// action, protected drain or network drive), following the event
// decomposition of ActiveClientHelloStable.  Pure state-machine fact.

open TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module ID = FStar.IndefiniteDescription
module C = TLS13.Impl.Client.Types
module H = TLS13.Impl.Client.HandshakeTrace
module DS = TLS13.Impl.Client.Driver.State
module Drain = TLS13.Impl.Client.Drain
module B = TLS13.Bytes
module BS = Common.BufferedStream

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

let stable (inv:connection_model -> prop) : prop =
  forall (m a:connection_model) (e:conn_event). inv m /\ legal_event m e /\ step_model m e == Some a ==> inv a

// Lift to every validated client step (local action, drain or network drive),
// following the event decomposition of ActiveClientHelloStable.step.

let keeps (inv:connection_model -> prop) (x y:connection_state) : prop = inv x.cs_model ==> inv y.cs_model

let invariant = inv:(connection_model -> prop){stable inv}

private let ev (inv:invariant) (x y:connection_state) (e:conn_event)
  : Lemma (requires step_model x.cs_model e == Some y.cs_model /\ legal_event x.cs_model e) (ensures keeps inv x y) = ()

private let failed (inv:invariant) (x y:connection_state) (r:C.client_response) (net app:B.bytes)
  : Lemma (requires C.unexpected_message_response x y r net app \/ C.bad_finished_response x y r net app \/
      C.decode_error_response x y r net app) (ensures keeps inv x y) =
  if C.unexpected_message_response x y r net app then ev inv x y (ConnLocalEvent (LocalFail C.tls_unexpected_message_error))
  else if C.bad_finished_response x y r net app then ev inv x y (ConnLocalEvent (LocalFail C.tls_bad_finished_error))
  else ev inv x y (ConnLocalEvent (LocalFail C.tls_decode_error))

private let local_action (inv:invariant) (x y:connection_state) (r:C.client_response) (k:C.local_event_kind) (p net app:B.bytes)
  : Lemma (requires C.local_event_end_to_end_correct x y r k p net app) (ensures keeps inv x y) =
  if r.status <> C.StepOk then failed inv x y r net app else
    eliminate exists e sent received. C.legal_local_response x y r k p e sent received net app with (ev inv x y e)

private let rec drain (inv:invariant) (x y:connection_state) (n:nat)
  : Lemma (requires Drain.drain_chain n x y) (ensures keeps inv x y) (decreases n) =
  if n > 0 && x <> y then (
    let z = ID.indefinite_description_ghost connection_state (fun z -> Drain.drain_step x z /\ Drain.drain_chain (n-1) z y) in
    let _,s = Drain.drain_step_witness x z in
    ev inv x z (ConnProtectedHandshake s); drain inv z y (n-1))

private let drained (inv:invariant) (x y:connection_state)
  : Lemma (requires Drain.drained x y) (ensures keeps inv x y) =
  eliminate exists n. Drain.drain_chain n x y with (drain inv x y n)

private let network (inv:invariant) (x y:connection_state) (r:C.client_buffer_response) (input n0 n a0 a:B.bytes)
  : Lemma (requires Drain.drained_network_bytes_end_to_end_correct x y r input n0 n a0 a) (ensures keeps inv x y) =
  let z = Drain.drained_network_middle x y r input n0 n a0 a in
  let resp = r.response in let raw = C.network_consumed_prefix input r.consumed_len in
  (if C.network_bytes_end_to_end_correct x z r input n0 n a0 a then (
    if C.response_stuttered x z resp n0 n a0 a then ()
    else if resp.status = C.DecodeError || (resp.status = C.IllegalTransition && r.consumed_len = 0sz) then failed inv x z resp n a
    else if r.consumed_len = 0sz then C.lemma_raw_record_parse_success_nonempty raw
    else (
      let msg = ID.indefinite_description_ghost M.tls_message (fun msg -> C.decoded_message_event_projection x z resp msg raw n a) in
      if C.unexpected_message_response x z resp n a then failed inv x z resp n a
      else ev inv x z (ConnNetworkEvent {CL.message_direction=CL.Received;message_value=msg})))
   else (
     let s = ID.indefinite_description_ghost protected_handshake_step (fun s -> C.protected_handshake_step_correct x z resp s raw n a) in
     ev inv x z (ConnProtectedHandshake s)));
  drained inv z y

let step (inv:invariant) (s:H.step{H.valid s}) : Lemma (keeps inv s.before s.after) =
  match s.action with
  | H.Local r n a -> if r.ready_local_processed then
      eliminate exists p. C.local_event_end_to_end_correct s.before s.after r.ready_local_resp r.ready_local_action.next_local_kind p n a
      with (local_action inv s.before s.after r.ready_local_resp r.ready_local_action.next_local_kind p n a)
  | H.Drained -> drained inv s.before s.after
  | H.Network n0 n a0 a op -> match op.completed_drive_outcome with
    | BS.DriveYield v _ _ _ | BS.DriveReject v _ _ ->
      let rd = v.DS.buffered_network_read in
      network inv s.before s.after rd.network_read_buffer_resp (FStar.Ghost.reveal rd.network_read_prefix) n0 n a0 a
    | _ -> ()

module Session = Atlas.KeySchedule.ActiveClientSession
module N = Atlas.KeySchedule.ActiveHandshake

// Every quantum admitted by the client contract (the kernel's Check.spec).
let action (inv:invariant) (st:connection_state) (#n #cap:nat) (q:N.quantum connection_state N.Client n cap)
  : Lemma (requires Session.action st q) (ensures keeps inv st q.local') =
  if q.local' == st then () else
  eliminate exists (s:H.step). H.valid s /\ Atlas.KeySchedule.ActiveClientJournal.exact s.before /\
    Atlas.KeySchedule.ActiveClientJournal.exact s.after /\ s.before == st /\ s.after == q.local' /\
    Atlas.KeySchedule.ActiveClientQuantum.new_milestones s == q.milestones
  with step inv s

