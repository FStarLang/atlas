module Atlas.KeySchedule.ActiveSigningOrigin

module J = Atlas.KeySchedule.ActiveServerJournal
module N = Atlas.KeySchedule.ActiveHandshake
module S = Atlas.KeySchedule.Signing
module H = TLS13.Impl.Server.HandshakeTrace
module LT = TLS13.Impl.Server.LocalTrace
module ST = TLS13.Impl.Server.Types
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module RT = TLS13.Crypto.RandomTrace
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Lem = TLS13.ConnectionState.Lemmas

let selection (st:CS.connection_state) = st.cs_model.model_handshake.hs_server_selection

let flight (step:H.step) (sel:CS.server_handshake_selection) : prop =
  match step.action with
  | H.Flight BH.ServerFlightOk material _ ->
    BH.server_hello_produced step.before step.after material BH.ServerFlightOk /\
    selection step.before <> Some sel /\ selection step.after == Some sel /\
    BH.selected_material_from_payload step.after material /\
    H.step_draws step.action == [{RT.width=128; value=Some material}]
  | _ -> False

private let changed (id sk:B.bytes) (step:H.step{H.valid id sk step})
  (sel:CS.server_handshake_selection)
  : Lemma (requires H.continuing step.action /\ selection step.before <> Some sel /\
      selection step.after == Some sel) (ensures flight step sel) =
  match step.action with
  | H.StartServer | H.Local _ _ | H.Network _ _ _ _ _ | H.StoppedRefresh _ _ -> false_elim ()
  | H.Flight _ _ _ -> ()

let signer (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (step:H.step{H.valid c.identity c.scalar step}) (t:B.bytes) (out:option B.bytes) (ds:RT.trace)
  : Lemma (requires L.memP (J.Attempt t out ds) (J.quantum c f step))
    (ensures
      t == step.before.cs_model.model_handshake.hs_transcript /\
      TLS13.Spec.StateMachine.Reachability.connection_state_consistent step.before /\
      step.before.cs_model.model_config.config_role == CS.ServerEndpoint /\
      step.before.cs_model.model_control == CS.ControlHandshaking CS.HsServerEncryptedFlightSent /\
      Some? step.before.cs_model.model_handshake.hs_certificate /\
      step.before.cs_model.model_handshake.hs_certificate_verify == None /\
      Corr.transcript_checkpoint_bytes Id.TH_before_CV step.before.cs_model.model_handshake == Some t /\
      (exists sel. selection step.before == Some sel /\ sel.CS.server_selected_credential == c.identity) /\
      (exists (s:LT.step). LT.valid c.identity c.scalar s /\ s.LT.before == step.before /\ s.LT.after == step.after /\
        s.LT.kind == ST.LocalSignCertificateVerify /\ J.receipt_of c f s == Some (J.Attempt t out ds))) =
  match step.action with
  | H.Local _ [s] ->
    (match J.receipt_of c f s with
     | Some (J.Attempt _ _ _) ->
       (match s.kind with
        | ST.LocalSignCertificateVerify ->
          eliminate exists chain. ST.server_local_event_input_ready_with_credentials s.before s.kind B.empty chain c.identity
          with (Lem.lemma_signing_server_checkpoint s.before;
                match selection s.before with | None -> false_elim () | Some _ -> ())
        | _ -> false_elim ());
       introduce exists (op:LT.step). LT.valid c.identity c.scalar op /\ op.LT.before == step.before /\ op.LT.after == step.after /\
         op.LT.kind == ST.LocalSignCertificateVerify /\ J.receipt_of c f op == Some (J.Attempt t out ds)
       with s and ()
     | _ -> false_elim ())
  | H.Local _ (_::_::_) | H.Local _ [] -> false_elim ()
  | _ -> false_elim ()

let rec origin (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (before after:CS.connection_state) (ss:list H.step{H.follows c.identity c.scalar before after ss /\ H.ordered ss})
  (t:B.bytes) (out:option B.bytes) (ds:RT.trace)
  : Lemma (requires L.memP (J.Attempt t out ds) (J.journal c f before after ss))
    (ensures exists pre step post sel.
      ss == L.append pre (step::post) /\ H.valid c.identity c.scalar step /\
      L.memP (J.Attempt t out ds) (J.quantum c f step) /\ selection step.H.before == Some sel /\
      (selection before == Some sel \/
        (exists earlier. L.memP earlier pre /\ H.valid c.identity c.scalar earlier /\ flight earlier sel)))
    (decreases ss) =
  match ss with
  | [] -> false_elim ()
  | s::tl ->
    let e = J.Attempt t out ds in
    LP.append_memP (J.quantum c f s) (J.journal c f s.after after tl) e;
    if L.memP e (J.quantum c f s) then (
      signer c f s t out ds;
      introduce exists pre step post sel.
        ss == L.append pre (step::post) /\ H.valid c.identity c.scalar step /\
        L.memP e (J.quantum c f step) /\ selection step.H.before == Some sel /\
        (selection before == Some sel \/
          (exists earlier. L.memP earlier pre /\ H.valid c.identity c.scalar earlier /\ flight earlier sel))
      with [] s tl (Some?.v (selection s.before)) and ())
    else (
      origin c f s.after after tl t out ds;
      eliminate exists pre step post sel.
        tl == L.append pre (step::post) /\ H.valid c.identity c.scalar step /\
        L.memP e (J.quantum c f step) /\ selection step.H.before == Some sel /\
        (selection s.after == Some sel \/
          (exists earlier. L.memP earlier pre /\ H.valid c.identity c.scalar earlier /\ flight earlier sel))
      with (
        LP.append_length pre (step::post);
        if selection s.after = Some sel && selection before <> Some sel then changed c.identity c.scalar s sel;
        introduce exists p x q k.
          ss == L.append p (x::q) /\ H.valid c.identity c.scalar x /\
          L.memP e (J.quantum c f x) /\ selection x.H.before == Some k /\
          (selection before == Some k \/
            (exists earlier. L.memP earlier p /\ H.valid c.identity c.scalar earlier /\ flight earlier k))
        with (s::pre) step post sel and ()))

let from_initial (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (cfg:CS.connection_config) (after:CS.connection_state)
  (ss:list H.step{H.follows c.identity c.scalar (CS.initial cfg) after ss /\ H.ordered ss})
  (a:N.signing_attempt)
  : Lemma (requires L.memP a (J.signing_attempts (J.journal c f (CS.initial cfg) after ss)))
    (ensures exists pre step post earlier sel ds.
      ss == L.append pre (step::post) /\ L.memP earlier pre /\
      H.valid c.identity c.scalar earlier /\ flight earlier sel /\
      H.valid c.identity c.scalar step /\ selection step.H.before == Some sel /\
      sel.CS.server_selected_credential == c.identity /\
      L.memP (J.Attempt a.transcript a.result ds) (J.quantum c f step) /\
      Corr.transcript_checkpoint_bytes Id.TH_before_CV step.H.before.CS.cs_model.CS.model_handshake == Some a.transcript) =
  let before = CS.initial cfg in
  let rs = J.journal c f before after ss in
  J.attempts_exact a rs;
  eliminate exists ds. L.memP (J.Attempt a.transcript a.result ds) rs
  with (
    origin c f before after ss a.transcript a.result ds;
    eliminate exists pre step post sel.
      ss == L.append pre (step::post) /\ H.valid c.identity c.scalar step /\
      L.memP (J.Attempt a.transcript a.result ds) (J.quantum c f step) /\ selection step.H.before == Some sel /\
      (selection before == Some sel \/
        (exists earlier. L.memP earlier pre /\ H.valid c.identity c.scalar earlier /\ flight earlier sel))
    with (
      signer c f step a.transcript a.result ds;
      eliminate exists earlier. L.memP earlier pre /\ H.valid c.identity c.scalar earlier /\ flight earlier sel
      with (
        introduce exists p x q y k draws.
          ss == L.append p (x::q) /\ L.memP y p /\
          H.valid c.identity c.scalar y /\ flight y k /\
          H.valid c.identity c.scalar x /\ selection x.H.before == Some k /\
          k.CS.server_selected_credential == c.identity /\
          L.memP (J.Attempt a.transcript a.result draws) (J.quantum c f x) /\
          Corr.transcript_checkpoint_bytes Id.TH_before_CV x.H.before.CS.cs_model.CS.model_handshake == Some a.transcript
        with pre step post earlier sel ds and ())))

module Offer = Atlas.KeySchedule.ActiveServerOffer
module CM = TLS13.Impl.ConnectionState.Model
module Tr = Atlas.KeySchedule.Transcript
module C = TLS13.Crypto.Spec
module CL = TLS13.ConnectionLog
module Server = Atlas.KeySchedule.ServerHelloProduction

// Exclude a hybrid flight using the signer's selected offer, not an
// assumption about what bytes the attacker delivered to the earlier server.
let matched (start:CS.handshake_start{start.start_client_hybrid_private == None})
  (sh:TLS13.Wire.Generated.ServerHello.serverHello) (t:B.bytes{Tr.hellos t == Some (CM.client_hello_of_start start,sh)})
  (st:CS.connection_state) (sel:CS.server_handshake_selection)
  (id sk:B.bytes) (earlier:H.step{H.valid id sk earlier /\ flight earlier sel})
  (material:B.bytes_of_len 128) (output:BH.flight_output)
  : Lemma (requires TLS13.Spec.StateMachine.Reachability.connection_state_consistent st /\
      st.cs_model.model_config.config_role == CS.ServerEndpoint /\ selection st == Some sel /\
      Corr.transcript_checkpoint_bytes Id.TH_before_CV st.cs_model.model_handshake == Some t /\
      earlier.action == H.Flight BH.ServerFlightOk material output)
    (ensures earlier.before.cs_model.model_handshake.hs_client_hello == Some (CM.client_hello_of_start start) /\
      Server.profile earlier.before /\ Server.derived earlier.before earlier.after material /\
      sel.server_key_share_private == Some (CL.raw_slice material 32 64) /\
      st.cs_model.model_handshake.hs_server_hello == Some sh /\
      CS.server_hello_kex sh == Some (| C.KexX25519, C.x25519_public_from_private (CL.raw_slice material 32 64) |)) =
  Offer.reachable st;
  Offer.checkpoint st sel t;
  Atlas.KeySchedule.ClientHelloProduction.classical start;
  assert (sel.server_selected_client_hello == CM.client_hello_of_start start);
  assert (~(CS.server_selects_hybrid sel));
  reveal_opaque (`%BH.server_hello_produced) BH.server_hello_produced;
  assert (BH.classical_server_hello_produced earlier.before earlier.after material);
  eliminate exists (s d:CS.connection_state) (r:ST.server_response).
    BH.selection_from_payload_correct earlier.before s material /\ r.status == ST.StepOk /\
    BH.derive_shared_secret_from_payload_correct s d r material /\
    BH.server_hello_from_payload_correct d earlier.after material
  with (
    assert (selection d == selection earlier.after);
    assert (selection s == selection d);
    assert (earlier.before.cs_model.model_handshake.hs_client_hello == Some sel.server_selected_client_hello));
  Server.state earlier.before earlier.after material BH.ServerFlightOk;
  match CS.server_hello_kex sh with
  | Some (| C.KexX25519,k |) -> FStar.Seq.lemma_eq_elim k sel.server_key_share_public
  | _ -> false_elim ()
