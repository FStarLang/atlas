module Atlas.KeySchedule.ActiveAcceptedStart

friend TLS13.Spec.WireFormatLemmas

module CS = TLS13.Spec.StateMachine
module J = Atlas.KeySchedule.ActiveClientJournal
module M = TLS13.Messages
module CL = TLS13.ConnectionLog
module SP = TLS13.Impl.Client.StartPreservation
module R = TLS13.Spec.StateMachine.Reachability
module WF = TLS13.Spec.WireFormatLemmas
module ID = FStar.IndefiniteDescription
module RTC = FStar.ReflexiveTransitiveClosure
module Sem = TLS13.Wire.Semantics

let reachable (st:CS.connection_state) : Lemma (requires R.connection_state_consistent st) (ensures linked st.cs_model) =
  let pred (s:CS.connection_state) = linked s.cs_model /\
    (s.cs_model.model_control == CS.ControlNew ==> s.cs_model.model_handshake.hs_client_hello == None) in
  let one (x y:CS.connection_state) : Lemma (pred x /\ R.connection_state_single_step x y ==> pred y) =
    if pred x /\ R.connection_state_single_step x y then (
      let d = ID.indefinite_description_ghost CS.connection_delta (fun d -> CS.legal_connection_delta x d y) in
      WF.lemma_step_model_handshake_fields x.cs_model d.delta_event y.cs_model d.delta_raw_sent d.delta_raw_received;
      (match d.delta_event with
       | CS.ConnLocalEvent (CS.LocalStartHandshake _) -> ()
       | _ -> SP.model_step x.cs_model y.cs_model d.delta_event);
      if y.cs_model.model_control == CS.ControlNew then (
        match d.delta_event with
        | CS.ConnLocalEvent e -> (match e with | CS.LocalStartHandshake _ | _ -> ())
        | CS.ConnNetworkEvent e -> (match e.message_value with
          | M.TlsHandshake hs -> (match hs with | M.ClientHello _ | _ -> ())
          | _ -> ())
        | CS.ConnProtectedHandshake _ -> ())) in
  FStar.Classical.forall_intro_2 one;
  RTC.stable_on_closure R.connection_state_single_step pred ()

private let later (x y:CS.connection_model) (e:CS.conn_event)
  : Lemma (requires CS.step_model x e == Some y /\ x.model_control <> CS.ControlNew)
    (ensures y.model_control <> CS.ControlNew /\ y.model_handshake.hs_start == x.model_handshake.hs_start) =
  match e with
  | CS.ConnLocalEvent (CS.LocalStartHandshake _) -> false_elim ()
  | _ ->
    SP.model_step x y e;
    match e with
    | CS.ConnLocalEvent loc -> (match loc with | CS.LocalFail _ | _ -> ())
    | CS.ConnNetworkEvent n -> (match n.message_value with
      | M.TlsHandshake hs -> (match hs with | M.ClientHello _ | _ -> ())
      | _ -> ())
    | CS.ConnProtectedHandshake _ -> ()

private let agrees (m:CS.connection_model) (seen:option J.receipt) =
  match seen with | None -> True | Some (_,v) -> m.model_control <> CS.ControlNew /\
    v.CS.model_handshake.hs_start == m.model_handshake.hs_start

private let rec scan (x:CS.connection_model) (n:nat) (seen:option J.receipt{agrees x seen}) (es:list CS.conn_event)
  : Lemma (match J.scan x n seen es with | None -> True | Some (y,r) -> agrees y r) (decreases es) =
  match es with | [] -> () | e::rest ->
    match CS.step_model x e with | None -> () | Some next ->
      (match seen with | None -> () | Some _ -> later x next e);
      scan next (n+1) (J.mark seen (n+1) next) rest

let receipt (st:CS.connection_state) (i:nat) (m:CS.connection_model)
  : Lemma (requires J.exact st /\ J.journal st == Some (st.cs_model,Some (i,m)))
    (ensures linked m /\ m.model_handshake.hs_start == st.cs_model.model_handshake.hs_start) =
  assert (J.witness st (i,m));
  let past = ID.indefinite_description_ghost CS.connection_state (fun past -> R.connection_state_consistent past /\ past.cs_model == m) in
  reachable past;
  scan (CS.initial_model st.cs_model.model_config) 0 None st.cs_event_log
