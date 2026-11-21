module Atlas.KeySchedule.ActiveClientJournal

open TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module CSL = TLS13.ConnectionState.Lemmas
module RTC = FStar.ReflexiveTransitiveClosure
module ID = FStar.IndefiniteDescription
module L = FStar.List.Tot

// Model events, not physical reads: a single network action can both buffer
// and drain. Keep the first accepting prefix even if a later action fails.
type receipt = nat & connection_model

let mark (seen:option receipt) (index:nat) (m:connection_model) : option receipt =
  if None? seen && m.model_config.config_role = ClientEndpoint &&
      m.model_control = ControlHandshaking HsServerFinishedVerified
  then Some (index,m) else seen

let rec scan (m:connection_model) (index:nat) (seen:option receipt) (es:list conn_event)
  : GTot (option (connection_model & option receipt)) (decreases es) =
  match es with
  | [] -> Some (m,seen)
  | e::tl -> match step_model m e with
    | None -> None
    | Some next -> scan next (index+1) (mark seen (index+1) next) tl

private let rec snoc (m:connection_model) (n:nat) (seen:option receipt)
  (es:list conn_event) (e:conn_event)
  : Lemma (scan m n seen (L.append es [e]) ==
      (match scan m n seen es with
       | None -> None | Some (middle,prior) ->
         scan middle (n+L.length es) prior [e])) (decreases es) =
  match es with
  | [] -> ()
  | head::tl -> (match step_model m head with
    | None -> () | Some next -> snoc next (n+1) (mark seen (n+1) next) tl e)

let journal (st:connection_state) = scan (initial_model st.cs_model.model_config) 0 None st.cs_event_log

let append_event (st next:connection_state) (e:conn_event)
  : Lemma (requires next.cs_model.model_config == st.cs_model.model_config /\
      next.cs_event_log == L.append st.cs_event_log [e] /\ step_model st.cs_model e == Some next.cs_model)
    (ensures (match journal st with
      | Some (m,prior) -> m == st.cs_model ==> journal next ==
          Some (next.cs_model,mark prior (L.length st.cs_event_log+1) next.cs_model)
      | None -> journal next == None)) =
  snoc (initial_model st.cs_model.model_config) 0 None st.cs_event_log e

let witness (st:connection_state) (r:receipt) : prop =
  let (n,m) = r in
  m.model_control == ControlHandshaking HsServerFinishedVerified /\
  m.model_config.config_role == ClientEndpoint /\ m.model_config == st.cs_model.model_config /\
  (exists past suffix. Reach.connection_state_consistent past /\ past.cs_model == m /\
    n == L.length past.cs_event_log /\ st.cs_event_log == L.append past.cs_event_log suffix)

let exact (st:connection_state) : prop =
  match journal st with
  | None -> False
  | Some (m,seen) -> m == st.cs_model /\
    (match seen with | Some r -> witness st r | None ->
      m.model_config.config_role <> ClientEndpoint \/ m.model_control <> ControlHandshaking HsServerFinishedVerified)

private let advance (st next:connection_state) (d:connection_delta)
  : Lemma (requires Reach.connection_state_consistent st /\ exact st /\ legal_connection_delta st d next)
    (ensures Reach.connection_state_consistent next /\ exact next /\
      (match journal st with | Some (_,Some r) -> journal next == Some (next.cs_model,Some r) | _ -> True)) =
  CSL.lemma_legal_connection_delta_consistent st d next;
  CSL.lemma_step_model_preserves_config st.cs_model d.delta_event next.cs_model;
  snoc (initial_model st.cs_model.model_config) 0 None st.cs_event_log d.delta_event;
  match journal st with
  | None -> false_elim ()
  | Some (_,None) ->
    FStar.List.Tot.Properties.append_length st.cs_event_log [d.delta_event];
    let n = L.length next.cs_event_log in
    assert (journal next == Some (next.cs_model,mark None n next.cs_model));
    FStar.List.Tot.Properties.append_l_nil next.cs_event_log;
    if next.cs_model.model_config.config_role = ClientEndpoint &&
      next.cs_model.model_control = ControlHandshaking HsServerFinishedVerified
    then (
      introduce exists past suffix. Reach.connection_state_consistent past /\ past.cs_model == next.cs_model /\
        n == L.length past.cs_event_log /\ next.cs_event_log == L.append past.cs_event_log suffix
      with next []
      and ();
      assert (witness next (n,next.cs_model)))
  | Some (_,Some (n,m)) ->
    let past = ID.indefinite_description_ghost connection_state (fun past ->
      Reach.connection_state_consistent past /\ past.cs_model == m /\
      n == L.length past.cs_event_log /\ (exists suffix. st.cs_event_log == L.append past.cs_event_log suffix)) in
    let suffix = ID.indefinite_description_ghost (list conn_event) (fun tl ->
      st.cs_event_log == L.append past.cs_event_log tl) in
    FStar.List.Tot.Properties.append_assoc past.cs_event_log suffix [d.delta_event];
    assert (witness next (n,m))

let reachable (st:connection_state)
  : Lemma (requires Reach.connection_state_consistent st) (ensures exact st) =
  let p (x:connection_state) = Reach.connection_state_consistent x /\ exact x in
  let single (x y:connection_state) : Lemma
    (p x /\ Reach.connection_state_single_step x y ==> p y) =
    if p x /\ Reach.connection_state_single_step x y then (
      let d = ID.indefinite_description_ghost connection_delta (fun d -> legal_connection_delta x d y) in
      advance x y d) in
  FStar.Classical.forall_intro_2 single;
  RTC.stable_on_closure Reach.connection_state_single_step p ()
