module Atlas.KeySchedule.ActiveClientUnfinished

module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability

// A consistent client reading the server's protected flight has not yet
// produced its own Finished.
val unfinished (st:CS.connection_state) :
  Lemma (requires Reach.connection_state_consistent st /\
    st.cs_model.model_config.config_role == CS.ClientEndpoint /\
    Atlas.KeySchedule.ActivePairReaderRoom.reading st.cs_model.model_control)
    (ensures st.cs_model.model_handshake.hs_client_finished == None)
