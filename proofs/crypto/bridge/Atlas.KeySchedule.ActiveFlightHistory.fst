module Atlas.KeySchedule.ActiveFlightHistory

module CS = TLS13.Spec.StateMachine
module R = TLS13.Spec.StateMachine.Reachability
module H = TLS13.Impl.Server.HandshakeTrace
module ST = TLS13.Impl.Server.Types
module LT = TLS13.Impl.Server.LocalTrace
module BS = Common.BufferedStream
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module SH = TLS13.Wire.Generated.ServerHello
module B = TLS13.Bytes
module L = FStar.List.Tot

let holds (st:CS.connection_state) (sh:SH.serverHello) =
  st.cs_model.model_config.config_role == CS.ServerEndpoint /\
  st.cs_model.model_handshake.hs_server_hello == Some sh

private let delta (x y:CS.connection_state) (d:CS.connection_delta) (sh:SH.serverHello)
  : Lemma (requires R.connection_state_consistent x /\ CS.legal_connection_delta x d y /\ holds x sh)
    (ensures holds y sh) =
  TLS13.ConnectionState.ServerHelloSelectionLink.lemma_consistent_server_hello_none_pre_send x;
  TLS13.ConnectionState.Lemmas.lemma_step_model_preserves_config x.cs_model d.delta_event y.cs_model;
  match d.delta_event with
  | CS.ConnProtectedHandshake _ -> false_elim ()
  | CS.ConnLocalEvent e -> (match e with | CS.LocalFail _ -> () | _ -> ())
  | CS.ConnNetworkEvent e ->
    (match e.message_direction,e.message_value with
     | CL.Received,M.TlsHandshake (M.ServerHello _) -> false_elim ()
     | CL.Sent,M.TlsHandshake (M.ServerHello _) -> false_elim ()
     | _,_ -> ())

private let local (id sk:B.bytes) (s:LT.step{LT.valid id sk s}) (sh:SH.serverHello)
  : Lemma (requires holds s.before sh /\ s.response.status == ST.StepOk) (ensures holds s.after sh) =
  eliminate exists e sent received. ST.legal_local_response s.before s.after s.response s.kind B.empty
    e sent received s.network s.application
  with (delta s.before s.after {CS.delta_event=e;delta_raw_sent=sent;delta_raw_received=received} sh)

private let network (x y:CS.connection_state) (r:ST.server_buffer_response)
  (input net app:B.bytes) (sh:SH.serverHello)
  : Lemma (requires holds x sh /\ R.connection_state_consistent x /\ r.response.status == ST.StepOk /\
      ST.server_network_consumed_input_projection x y r input net app)
    (ensures holds y sh) =
  let raw = ST.server_network_consumed_prefix r input in
  let msg = FStar.IndefiniteDescription.indefinite_description_ghost M.tls_message
    (fun m -> ST.legal_network_response x y r.response m raw net app) in
  delta x y {CS.delta_event=ST.received_message_event msg;delta_raw_sent=B.empty;delta_raw_received=raw} sh

let frame (id sk:B.bytes) (s:H.step{H.valid id sk s}) (sh:SH.serverHello)
  : Lemma (requires H.continuing s.action /\ holds s.before sh) (ensures holds s.after sh) =
  match s.action with
  | H.Local _ [op] -> local id sk op sh
  | H.Local _ [] | H.StartServer -> ()
  | H.Local _ (_::_::_) | H.StoppedRefresh _ _ -> false_elim ()
  | H.Flight _ _ _ ->
    reveal_opaque (`%TLS13.Impl.Server.Driver.BufferedHandshake.server_hello_produced)
      TLS13.Impl.Server.Driver.BufferedHandshake.server_hello_produced;
    TLS13.ConnectionState.ServerHelloSelectionLink.lemma_consistent_server_hello_none_pre_send s.before
  | H.Network _ net _ app result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield nr _ _ _ ->
       let read = nr.buffered_network_read in
       network s.before s.after read.network_read_buffer_resp (FStar.Ghost.reveal read.network_read_prefix) net app sh
     | _ -> false_elim ())

// The target is a state *before* a later action, so every intervening
// action must be continuing. Nothing is required after that target.
let rec before_step (id sk:B.bytes) (x y:CS.connection_state) (pre:list H.step) (target:H.step)
  (post:list H.step) (earlier:H.step) (sh:SH.serverHello)
  : Lemma (requires (
      let all = L.append pre (target::post) in H.follows id sk x y all /\ H.ordered all /\
      (holds x sh \/ (L.memP earlier pre /\ holds earlier.after sh))))
    (ensures holds target.before sh) (decreases pre) =
  match pre with
  | [] -> ()
  | h::tl ->
    FStar.List.Tot.Properties.append_length tl (target::post);
    if holds x sh then frame id sk h sh;
    before_step id sk h.after y tl target post earlier sh

module Origin = Atlas.KeySchedule.ActiveSigningOrigin
module J = Atlas.KeySchedule.ActiveServerJournal
module N = Atlas.KeySchedule.ActiveHandshake
module S = Atlas.KeySchedule.Signing
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module CM = TLS13.Impl.ConnectionState.Model
module Server = Atlas.KeySchedule.ServerHelloProduction
module Tr = Atlas.KeySchedule.Transcript
module C = TLS13.Crypto.Spec
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers

let witness (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (ss:list H.step) (start:CS.handshake_start) (sh:SH.serverHello) (a:N.signing_attempt)
  (pre:list H.step) (step:H.step) (post:list H.step) (earlier:H.step)
  (material:B.bytes_of_len 128) (output:BH.flight_output) (ds:TLS13.Crypto.RandomTrace.trace) : prop =
  ss == L.append pre (step::post) /\ L.memP earlier pre /\
  H.valid c.identity c.scalar step /\ H.valid c.identity c.scalar earlier /\
  L.memP (J.Attempt a.transcript a.result ds) (J.quantum c f step) /\
  earlier.action == H.Flight BH.ServerFlightOk material output /\
  Server.profile earlier.before /\
  (match earlier.after.cs_model.model_handshake.hs_server_selection with
   | Some sel -> sel.server_key_share_private == Some (CL.raw_slice material 32 64) | None -> False) /\
  earlier.before.cs_model.model_handshake.hs_client_hello == Some (CM.client_hello_of_start start) /\
  earlier.after.cs_model.model_handshake.hs_client_hello == Some (CM.client_hello_of_start start) /\
  earlier.after.cs_model.model_handshake.hs_server_hello == Some sh /\
  sh == Server.message earlier.before material /\ holds step.before sh /\
  Server.derived earlier.before earlier.after material /\
  CS.server_hello_kex sh == Some (| C.KexX25519,C.x25519_public_from_private (CL.raw_slice material 32 64) |)

let signed_flight (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (cfg:CS.connection_config) (y:CS.connection_state)
  (ss:list H.step{H.follows c.identity c.scalar (CS.initial cfg) y ss /\ H.ordered ss})
  (start:CS.handshake_start{start.start_client_hybrid_private == None}) (sh:SH.serverHello)
  (a:N.signing_attempt{Tr.hellos a.transcript == Some (CM.client_hello_of_start start,sh)})
  : Lemma (requires L.memP a (J.signing_attempts (J.journal c f (CS.initial cfg) y ss)))
    (ensures Tr.server_mode sh == Some (TLS.Check.WithoutPSK TLS.Types.SHA256) /\
      (exists pre step post earlier material output ds.
        witness c f ss start sh a pre step post earlier material output ds)) =
  Origin.from_initial c f cfg y ss a;
  eliminate exists pre (step:H.step) post (earlier:H.step) sel ds.
    ss == L.append pre (step::post) /\ L.memP earlier pre /\
    H.valid c.identity c.scalar earlier /\ Origin.flight earlier sel /\
    H.valid c.identity c.scalar step /\ Origin.selection step.H.before == Some sel /\
    sel.CS.server_selected_credential == c.identity /\
    L.memP (J.Attempt a.transcript a.result ds) (J.quantum c f step) /\
    Corr.transcript_checkpoint_bytes Id.TH_before_CV step.H.before.CS.cs_model.CS.model_handshake == Some a.transcript
  with (
    Origin.signer c f step a.transcript a.result ds;
    match earlier.action with
    | H.Flight BH.ServerFlightOk material output ->
      Origin.matched start sh a.transcript step.before sel c.identity c.scalar earlier material output;
      Server.state earlier.before earlier.after material BH.ServerFlightOk;
      before_step c.identity c.scalar (CS.initial cfg) y pre step post earlier (Server.message earlier.before material);
      assert (sh == Server.message earlier.before material);
      Server.classical earlier.before earlier.after material BH.ServerFlightOk;
      CM.lemma_server_selected_suite_supported earlier.before;
      Atlas.KeySchedule.ServerHello.constructed (CL.raw_slice material 0 32)
        (C.x25519_public_from_private (CL.raw_slice material 32 64))
        (CM.stored_client_hello_session_id earlier.before) (CM.server_selected_suite earlier.before);
      introduce exists p x q v m o d. witness c f ss start sh a p x q v m o d
      with pre step post earlier material output ds and ()
    | _ -> false_elim ())
