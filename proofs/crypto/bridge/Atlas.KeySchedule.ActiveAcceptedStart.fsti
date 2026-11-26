module Atlas.KeySchedule.ActiveAcceptedStart

module CS = TLS13.Spec.StateMachine
module J = Atlas.KeySchedule.ActiveClientJournal
module R = TLS13.Spec.StateMachine.Reachability

let linked (m:CS.connection_model) =
  let hs = m.model_handshake in
  match m.model_config.config_role,hs.hs_client_hello with
  | CS.ClientEndpoint,Some ch -> Some? hs.hs_start /\ CS.client_hello_matches_start (Some?.v hs.hs_start) ch
  | _ -> True

val reachable (st:CS.connection_state) : Lemma (requires R.connection_state_consistent st) (ensures linked st.cs_model)

val receipt (st:CS.connection_state) (i:nat) (m:CS.connection_model)
  : Lemma (requires J.exact st /\ J.journal st == Some (st.cs_model,Some (i,m)))
    (ensures linked m /\ m.model_handshake.hs_start == st.cs_model.model_handshake.hs_start)
