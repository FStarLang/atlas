module Atlas.KeySchedule.ActiveOfferHistory

open TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module CH = TLS13.Wire.Generated.ClientHello
module R = TLS13.Spec.StateMachine.Reachability
module Lem = TLS13.ConnectionState.Lemmas
module J = Atlas.KeySchedule.ActiveClientJournal
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module ID = FStar.IndefiniteDescription
module RTC = FStar.ReflexiveTransitiveClosure

let canonical (ch:CH.clientHello) =
  exists (start:handshake_start). CM.valid_start start /\ start.start_client_hybrid_private == None /\
    ch == CM.client_hello_of_start start

let generated (e:conn_event) : prop =
  match e with
  | ConnNetworkEvent n -> (match n.message_direction,n.message_value with
    | CL.Sent,M.TlsHandshake (M.ClientHello ch) -> canonical ch
    | _,_ -> True)
  | _ -> True

let history (es:list conn_event) = forall e. L.memP e es ==> generated e

let append (es tl:list conn_event) : Lemma (history (L.append es tl) <==> history es /\ history tl) =
  FStar.Classical.forall_intro (fun e -> LP.append_memP es tl e)

let shape (s:connection_state) =
  history s.cs_event_log /\ s.cs_model.model_config.config_role == ClientEndpoint ==>
    (match s.cs_model.model_handshake.hs_client_hello with | None -> True | Some ch -> canonical ch)

private let delta (x y:connection_state) (d:connection_delta)
  : Lemma (requires shape x /\ legal_connection_delta x d y) (ensures shape y) =
  append x.cs_event_log [d.delta_event];
  Lem.lemma_step_model_preserves_config x.cs_model d.delta_event y.cs_model;
  if history y.cs_event_log /\ y.cs_model.model_config.config_role == ClientEndpoint then (
    assert (generated d.delta_event);
    match d.delta_event with
    | ConnNetworkEvent n -> (match n.message_direction,n.message_value with
      | CL.Sent,M.TlsHandshake (M.ClientHello _) -> ()
      | CL.Received,M.TlsHandshake (M.ClientHello _) -> false_elim ()
      | _,_ -> assert (y.cs_model.model_handshake.hs_client_hello == x.cs_model.model_handshake.hs_client_hello))
    | ConnLocalEvent e -> (match e with | LocalStartHandshake _ | LocalFail _ | _ -> ())
    | ConnProtectedHandshake s -> if s.protected_handshake_buffering then () else
      (match s.protected_handshake_message with
       | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ | M.Finished _ -> ()
       | _ -> false_elim ()))

let reachable (st:connection_state)
  : Lemma (requires R.connection_state_consistent st) (ensures shape st) =
  let one (x y:connection_state) : Lemma (shape x /\ R.connection_state_single_step x y ==> shape y) =
    if shape x /\ R.connection_state_single_step x y then (
      let d = ID.indefinite_description_ghost connection_delta (fun d -> legal_connection_delta x d y) in
      delta x y d) in
  FStar.Classical.forall_intro_2 one;
  RTC.stable_on_closure R.connection_state_single_step shape ()

let first (st:connection_state) (i:nat) (m:connection_model)
  : Ghost handshake_start
    (requires J.exact st /\ J.journal st == Some (st.cs_model,Some (i,m)) /\ history st.cs_event_log)
    (ensures fun start -> CM.valid_start start /\ start.start_client_hybrid_private == None /\
      m.model_handshake.hs_client_hello == Some (CM.client_hello_of_start start)) =
  let past = ID.indefinite_description_ghost connection_state (fun past ->
    R.connection_state_consistent past /\ past.cs_model == m /\
      (exists tl. st.cs_event_log == L.append past.cs_event_log tl)) in
  let tl = ID.indefinite_description_ghost (list conn_event) (fun tl -> st.cs_event_log == L.append past.cs_event_log tl) in
  append past.cs_event_log tl;
  reachable past;
  Lem.lemma_accepted_client_checkpoint past;
  ID.indefinite_description_ghost handshake_start (fun start ->
    CM.valid_start start /\ start.start_client_hybrid_private == None /\
    m.model_handshake.hs_client_hello == Some (CM.client_hello_of_start start))
