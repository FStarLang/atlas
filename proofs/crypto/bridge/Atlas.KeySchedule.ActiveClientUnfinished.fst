module Atlas.KeySchedule.ActiveClientUnfinished

friend TLS13.ConnectionState.Lemmas
module Lem = TLS13.ConnectionState.Lemmas
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability

let unfinished (st:CS.connection_state) =
  Lem.lemma_initial_handshake_slots_match_shape st.cs_model.model_config;
  Lem.lemma_single_step_handshake_slots_match_shape ();
  FStar.ReflexiveTransitiveClosure.stable_on_closure Reach.connection_state_single_step Lem.handshake_slots_match_shape ()
