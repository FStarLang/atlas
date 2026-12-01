module Atlas.KeySchedule.ActiveServerApartStable

// A server session whose ClientHello and ServerHello are not both X25519
// (a P-256 or hybrid handshake) never produces an X25519 server Finished
// milestone, and every continuing step keeps it so. Pure state-machine fact
// about validated server steps: no scheduler, attacker or cryptographic
// assumption. These are the sessions the Core simulates with the real kernel.

module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module B = TLS13.Bytes
module M = TLS13.Messages
module C = TLS13.Crypto.Spec
module CM = TLS13.Impl.ConnectionState.Model
module Hello = Atlas.KeySchedule.ActiveClientHelloStable
module Kept = Atlas.KeySchedule.ActiveServerHelloStable
module ST = TLS13.Impl.Server.Types
module SN = TLS13.Impl.Server.Network
module LT = TLS13.Impl.Server.LocalTrace
module HT = TLS13.Impl.Server.HandshakeTrace
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module DW = TLS13.Impl.Parser.DecoderWF
module BS = Common.BufferedStream
module SM = Atlas.KeySchedule.ActiveServerMilestone
module J = Atlas.KeySchedule.ActiveServerJournal
module N = Atlas.KeySchedule.ActiveHandshake
module Sg = Atlas.KeySchedule.Signing
module Cut = Atlas.KeySchedule.ActiveCut
module SerH = TLS13.Impl.Server.Send
module PH = TLS13.Impl.Serializer.Handshake
module ID = FStar.IndefiniteDescription
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

let paired (h:CS.handshake_state) : bool =
  match h.CS.hs_client_hello,h.CS.hs_server_hello with
  | Some ch,Some sh -> Some? (CS.client_hello_key_share ch) &&
    (match CS.server_hello_kex sh with Some (| g,_ |) -> g = C.KexX25519 | None -> false)
  | _ -> false

let early (st:CS.connection_state) : bool =
  let m = st.CS.cs_model in
  m.CS.model_control = CS.ControlHandshaking CS.HsClientHelloReceived && None? m.CS.model_handshake.CS.hs_server_hello &&
  (match m.CS.model_handshake.CS.hs_client_hello with
   | Some ch -> BH.uses_hybrid_flight st || None? (CS.client_hello_key_share ch) ||
     CM.client_hello_kex_group_for ch <> C.KexX25519 || None? (CS.client_hello_kex ch C.KexX25519)
   | None -> false)

let apart (st:CS.connection_state) : bool =
  st.CS.cs_model.CS.model_config.CS.config_role = CS.ServerEndpoint &&
  (if Hello.late st.CS.cs_model.CS.model_control then not (paired st.CS.cs_model.CS.model_handshake) else early st)

let rec quiet (ms:list (N.milestone N.Server)) : bool =
  match ms with [] -> true | N.ProducedServerFinished _::_ -> false | _::tl -> quiet tl

let rec quiet_emits (v:N.agreement) (ms:list (N.milestone N.Server))
  : Lemma (requires quiet ms) (ensures not (Cut.emits v ms)) =
  match ms with [] -> () | _::tl -> quiet_emits v tl

let late_kept (x y:CS.connection_state) : prop =
  Kept.kept x.CS.cs_model y.CS.cs_model

private let late_apart (x y:CS.connection_state)
  : Lemma (requires apart x /\ Hello.late x.CS.cs_model.CS.model_control /\ late_kept x y) (ensures apart y) = ()

// A local server step is a single legal connection delta.
private let local_delta (x y:CS.connection_state) (r:ST.server_response) (k:ST.local_event_kind) (p net app:B.bytes)
  : Lemma (requires ST.legal_handled_local_response x y r k p net app) (ensures exists d. CS.legal_connection_delta x d y) =
  eliminate (exists ev rs rr. ST.legal_local_response x y r k p ev rs rr net app) \/ ST.unexpected_message_response x y r net app
  with (eliminate exists ev rs rr. ST.legal_local_response x y r k p ev rs rr net app
    with (assert (CS.legal_connection_delta x {CS.delta_event=ev;delta_raw_sent=rs;delta_raw_received=rr} y)))
  and ()

private let late_delta (x y:CS.connection_state)
  : Lemma (requires Hello.late x.CS.cs_model.CS.model_control /\ (exists d. CS.legal_connection_delta x d y))
    (ensures late_kept x y) =
  eliminate exists d. CS.legal_connection_delta x d y with Kept.delta x y d

private let produced (c:N.credential{J.profile c}) (f:Sg.functions{Sg.realizes c.N.identity c.N.scalar f})
  (s:LT.step{LT.valid c.N.identity c.N.scalar s})
  : Lemma (requires not (paired s.LT.before.CS.cs_model.CS.model_handshake)) (ensures SM.produced c f s == []) =
  match J.receipt_of c f s with
  | Some (J.Production _ fin) ->
    let h = s.LT.before.CS.cs_model.CS.model_handshake in
    (match h.CS.hs_client_hello,h.CS.hs_server_hello with
     | Some ch,Some sh -> (match CS.server_hello_kex sh with Some (| g,_ |) -> () | None -> ())
     | _ -> ())
  | _ -> ()

private let rec local (c:N.credential{J.profile c}) (f:Sg.functions{Sg.realizes c.N.identity c.N.scalar f})
  (x y:CS.connection_state) (steps:list LT.step{LT.follows c.N.identity c.N.scalar x y steps})
  : Lemma (requires apart x /\ Hello.late x.CS.cs_model.CS.model_control)
    (ensures SM.local c f x y steps == [] /\ late_kept x y) (decreases steps) =
  match steps with
  | [] -> ()
  | s::tl ->
    produced c f s;
    local_delta x s.LT.after s.LT.response s.LT.kind B.empty s.LT.network s.LT.application;
    late_delta x s.LT.after; late_apart x s.LT.after;
    local c f s.LT.after y tl

// A network drive that reads a message is a single legal delta whose event is
// that received message.
private let read_delta (x y:CS.connection_state) (r:ST.server_buffer_response) (input:B.bytes)
  : Lemma (requires SN.decoded_input_result x y r input /\ r.ST.response.ST.status == ST.StepOk)
    (ensures exists (msg:M.tls_message) raw. CS.legal_connection_delta x (ST.received_message_delta msg raw) y) =
  reveal_opaque (`%SN.decoded_input_result) (SN.decoded_input_result x y r input);
  match DW.buffered_message x.CS.cs_model.CS.model_record.CS.record_read input with
  | Some (consumed,msg) -> ()
  | None -> ()

private let received (x y:CS.connection_state) (msg:M.tls_message) (raw:B.bytes)
  : Lemma (requires early x /\ CS.legal_connection_delta x (ST.received_message_delta msg raw) y)
    (ensures (let m = x.CS.cs_model in let n = y.CS.cs_model in
      n.CS.model_handshake.CS.hs_client_hello == m.CS.model_handshake.CS.hs_client_hello /\
      n.CS.model_handshake.CS.hs_server_hello == m.CS.model_handshake.CS.hs_server_hello /\
      n.CS.model_config == m.CS.model_config /\
      (n.CS.model_control == m.CS.model_control \/ Hello.late n.CS.model_control))) =
  match msg with
  | M.TlsHandshake hs -> ()
  | _ -> ()

private let early_apart (x y:CS.connection_state)
  : Lemma (requires apart x /\ early x /\
      (let m = x.CS.cs_model in let n = y.CS.cs_model in
       n.CS.model_handshake.CS.hs_client_hello == m.CS.model_handshake.CS.hs_client_hello /\
       n.CS.model_handshake.CS.hs_server_hello == m.CS.model_handshake.CS.hs_server_hello /\
       n.CS.model_config == m.CS.model_config /\
       (n.CS.model_control == m.CS.model_control \/ Hello.late n.CS.model_control)))
    (ensures apart y) = ()

private let network (x y:CS.connection_state) (r:ST.server_buffer_response) (input:B.bytes)
  : Lemma (requires apart x /\ SN.decoded_input_result x y r input /\ r.ST.response.ST.status == ST.StepOk)
    (ensures apart y) =
  read_delta x y r input;
  if Hello.late x.CS.cs_model.CS.model_control then (late_delta x y; late_apart x y)
  else eliminate exists (msg:M.tls_message) raw. CS.legal_connection_delta x (ST.received_message_delta msg raw) y with (received x y msg raw; early_apart x y)

// The first flight from an apart ClientHello: hybrid sends a ServerHello with
// no classical share; a classical flight from a ClientHello whose selected
// group is not X25519 sends a ServerHello in that group.
private let hybrid (x y:CS.connection_state) (payload:B.bytes) (result:BH.server_flight_result)
  : Lemma (requires apart x /\ early x /\ BH.hybrid_flight_correct x y payload result /\ result == BH.ServerFlightOk)
    (ensures apart y) =
  let rnd = CL.raw_slice payload 0 32 in let seed = CL.raw_slice payload 64 128 in
  match x.CS.cs_model.CS.model_handshake.CS.hs_client_hello with
  | Some ch -> (match CS.client_hello_hybrid_key_share ch with
    | Some peer ->
      let g = C.KexX25519MLKEM768 in
      (match TLS13.Crypto.Kex.Spec.kex_server_shared g seed peer with
       | Some ss -> (match TLS13.Crypto.Kex.Spec.kex_server_share g seed peer with
         | Some share ->
           let sel = BH.hybrid_selection_of x rnd seed share in
           let derived = CM.derived_shared_secret_state (CM.selected_server_parameters_state x sel) ss in
           PH.lemma_poc_canonical_sh_hybrid rnd share (CM.stored_client_hello_session_id derived) (CM.server_selected_suite derived)
         | None -> ())
       | None -> ())
    | None -> ())
  | None -> ()

private let classical (x y:CS.connection_state) (payload:B.bytes)
  : Lemma (requires apart x /\ early x /\ not (BH.uses_hybrid_flight x) /\ BH.classical_server_hello_produced x y payload)
    (ensures apart y) =
  eliminate exists (selected derived:CS.connection_state) (response:ST.server_response).
    BH.selection_from_payload_correct x selected payload /\ response.ST.status == ST.StepOk /\
    BH.derive_shared_secret_from_payload_correct selected derived response payload /\
    BH.server_hello_from_payload_correct derived y payload with (
    assert (selected.CS.cs_model.CS.model_handshake.CS.hs_client_hello == x.CS.cs_model.CS.model_handshake.CS.hs_client_hello);
    assert (derived.CS.cs_model.CS.model_handshake.CS.hs_client_hello == x.CS.cs_model.CS.model_handshake.CS.hs_client_hello))

let continuing_apart (#c:N.credential{J.profile c}) (s:HT.step{HT.valid c.N.identity c.N.scalar s}) : prop =
  HT.continuing s.HT.action ==> apart s.HT.after

let step (c:N.credential{J.profile c}) (f:Sg.functions{Sg.realizes c.N.identity c.N.scalar f})
  (s:HT.step{HT.valid c.N.identity c.N.scalar s})
  : Lemma (requires apart s.HT.before)
    (ensures quiet (SM.milestones c f s) /\ continuing_apart #c s) =
  match s.HT.action with
  | HT.StartServer -> ()
  | HT.Local _ steps -> local c f s.HT.before s.HT.after steps
  | HT.Flight status material _ ->
    if status = BH.ServerFlightOk then (
      if BH.uses_hybrid_flight s.HT.before then hybrid s.HT.before s.HT.after material status
      else classical s.HT.before s.HT.after material)
  | HT.StoppedRefresh _ _ -> ()
  | HT.Network _ _ _ _ result -> (match result.BN.completed_drive_outcome with
    | BS.DriveYield v _ _ _ ->
      let rd = v.BN.buffered_network_read in
      network s.HT.before s.HT.after rd.BN.network_read_buffer_resp (BN.result_input v)
    | _ -> ())
