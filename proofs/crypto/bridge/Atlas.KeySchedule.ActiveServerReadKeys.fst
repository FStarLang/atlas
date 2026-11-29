module Atlas.KeySchedule.ActiveServerReadKeys

module I = Atlas.KeySchedule.ActiveServerInstallStep
module KP = Atlas.KeySchedule.ServerKeyInstallation
module Sch = TLS13.Impl.Server.Schedule
module ST = TLS13.Impl.Server.Types
module CS = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module PI = Atlas.KeySchedule.ActivePairServerInstall

// The server's handshake read keys, together with the absence of a client
// Finished: what the post-Finished reader needs to be aligned.
[@@"opaque_to_smt"]
let reads (st:CS.connection_state) (alg:C.aead_alg) : prop =
  let h = st.cs_model.model_handshake in h.hs_client_finished == None /\ KP.application_uninstalled st /\
  (exists (kc:C.secret). h.hs_keys.ks_client_handshake_traffic == Some (CS.traffic_key_material_for_secret alg kc) /\
    st.cs_model.model_record.record_read == PI.record alg kc)

let installed (st:CS.connection_state) : Lemma
  (requires I.enabled st /\ Sch.installation_kind st == Some ST.LocalInstallClientHandshakeTrafficKeys /\
    st.cs_model.model_config.config_role == CS.ServerEndpoint /\
    st.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloSent /\
    Some? st.cs_model.model_handshake.hs_keys.ks_handshake_secret /\ KP.application_uninstalled st)
  (ensures reads (I.local_step st).after (CS.negotiated_aead_alg st.cs_model.model_handshake)) =
  Atlas.KeySchedule.ActivePairCheckpoint.fresh_server_hello st;
  I.generates st B.empty B.empty;
  let l = I.local_step st in
  assert (TLS13.Impl.Server.LocalTrace.follows B.empty B.empty st l.after [l]);
  assert (TLS13.Impl.Server.LocalTrace.valid B.empty B.empty l) by
    (FStar.Tactics.norm [delta_only [`%TLS13.Impl.Server.LocalTrace.follows]; zeta; iota]; FStar.Tactics.smt ());
  KP.frame B.empty B.empty l;
  let Some client = CS.expected_traffic_secret_for_role CS.ServerEndpoint st.cs_model.model_handshake CS.TrafficHandshake CS.TrafficRead in
  KP.handshake_read B.empty B.empty l client;
  reveal_opaque (`%reads) (reads l.after (CS.negotiated_aead_alg st.cs_model.model_handshake))

let kept (before after:CS.connection_state) (alg:C.aead_alg) : Lemma
  (requires reads before alg /\
    after.cs_model.model_record.record_read == before.cs_model.model_record.record_read /\
    after.cs_model.model_handshake.hs_keys == before.cs_model.model_handshake.hs_keys /\
    after.cs_model.model_handshake.hs_client_finished == before.cs_model.model_handshake.hs_client_finished)
  (ensures reads after alg) = reveal_opaque (`%reads) (reads before alg); reveal_opaque (`%reads) (reads after alg)

let exposed (st:CS.connection_state) (alg:C.aead_alg) : Lemma (reads st alg <==>
  (let h = st.cs_model.model_handshake in h.hs_client_finished == None /\ KP.application_uninstalled st /\
  (exists (kc:C.secret). h.hs_keys.ks_client_handshake_traffic == Some (CS.traffic_key_material_for_secret alg kc) /\
    st.cs_model.model_record.record_read == PI.record alg kc))) = reveal_opaque (`%reads) (reads st alg)
