module Atlas.KeySchedule.Reachable

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module P = TLS.Crypto
module R = Atlas.KeySchedule.Primitives
module D = Atlas.KeySchedule.Derivations
module E = Atlas.KeySchedule.Encoding
module K = TLS13.Keys

let snapshot (st:CS.connection_state) (shared:C.secret) (hello finished:B.bytes) : prop =
  st.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared /\
  Corr.transcript_checkpoint_bytes Id.TH_SH st.cs_model.model_handshake == Some hello /\
  Corr.transcript_checkpoint_bytes Id.TH_SF st.cs_model.model_handshake == Some finished

let slot_matches (alg:C.aead_alg) (secret:SSProve.Word.word 256)
  (slot:option CS.traffic_key_material) : prop =
  match slot with
  | None -> True
  | Some material ->
    material == CS.traffic_key_material_for_secret alg (E.decode secret)

let matches (st:CS.connection_state) (m:D.material) : prop =
  let keys = st.cs_model.model_handshake.hs_keys in
  let alg = CS.negotiated_aead_alg st.cs_model.model_handshake in
  keys.ks_early_secret == Some (E.decode m.early) /\
  keys.ks_handshake_secret == Some (E.decode m.handshake) /\
  keys.ks_master_secret == Some (E.decode m.master) /\
  slot_matches alg m.client_handshake keys.ks_client_handshake_traffic /\
  slot_matches alg m.server_handshake keys.ks_server_handshake_traffic /\
  slot_matches alg m.client_application keys.ks_client_application_traffic /\
  slot_matches alg m.server_application keys.ks_server_application_traffic

val base_secrets (st:CS.connection_state) (shared:C.kex_shared_secret_any)
  : Lemma
      (requires Reach.connection_state_consistent st /\
        st.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared)
      (ensures
        st.cs_model.model_handshake.hs_keys.ks_early_secret == Some (K.early_secret B.empty) /\
        st.cs_model.model_handshake.hs_keys.ks_handshake_secret ==
          Some (K.handshake_secret (K.early_secret B.empty) shared) /\
        st.cs_model.model_handshake.hs_keys.ks_master_secret ==
          Some (K.master_secret (K.handshake_secret (K.early_secret B.empty) shared)))

val server_handshake_material (st:CS.connection_state) (shared:C.kex_shared_secret_any)
  (hello:B.bytes) (traffic:CS.traffic_key_material)
  : Lemma
      (requires Reach.connection_state_consistent st /\
        st.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared /\
        Corr.transcript_checkpoint_bytes Id.TH_SH st.cs_model.model_handshake == Some hello /\
        st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic == Some traffic)
      (ensures traffic == CS.traffic_key_material_for_secret
        (CS.negotiated_aead_alg st.cs_model.model_handshake)
        (K.server_handshake_traffic_secret (K.handshake_secret (K.early_secret B.empty) shared)
          (C.sha256 hello)))


val client_handshake_material (st:CS.connection_state) (shared:C.kex_shared_secret_any)
  (hello:B.bytes) (traffic:CS.traffic_key_material)
  : Lemma
      (requires Reach.connection_state_consistent st /\
        st.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared /\
        Corr.transcript_checkpoint_bytes Id.TH_SH st.cs_model.model_handshake == Some hello /\
        st.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic == Some traffic)
      (ensures traffic == CS.traffic_key_material_for_secret
        (CS.negotiated_aead_alg st.cs_model.model_handshake)
        (K.client_handshake_traffic_secret (K.handshake_secret (K.early_secret B.empty) shared)
          (C.sha256 hello)))

val checkpoint_correspondence (limit:nat) (p:P.primitives{R.agrees limit p})
  (st:CS.connection_state) (shared:C.secret)
  (hello:B.bytes{B.length hello <= limit}) (finished:B.bytes{B.length finished <= limit})
  : Lemma
      (requires Reach.connection_state_consistent st /\
        Corr.connection_state_no_key_update_trace st /\ snapshot st shared hello finished)
      (ensures matches st
        (D.no_psk p (E.encode shared) (E.from_bytes hello) (E.from_bytes finished)))
