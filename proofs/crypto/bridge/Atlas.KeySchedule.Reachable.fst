module Atlas.KeySchedule.Reachable

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module K = TLS13.Keys
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module KM = TLS13.Spec.StateMachine.KeyMaterial
module Replay = TLS13.Spec.StateMachine.Replay
module Lem = TLS13.ConnectionState.Lemmas
module Seq = FStar.Seq
module RTC = FStar.ReflexiveTransitiveClosure
module P = TLS.Crypto
module R = Atlas.KeySchedule.Primitives
module D = Atlas.KeySchedule.Derivations
module E = Atlas.KeySchedule.Encoding

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let replay_step (before after:CS.connection_state)
  : Lemma
      (requires Replay.connection_state_raw_event_replay_consistent before /\
        Reach.connection_state_single_step before after)
      (ensures Replay.connection_state_raw_event_replay_consistent after) =
  eliminate exists delta. CS.legal_connection_delta before delta after
  with Lem.lemma_legal_connection_delta_raw_event_replay_consistent before delta after

let reachable_replay (st:CS.connection_state)
  : Lemma
      (requires Reach.connection_state_consistent st)
      (ensures Replay.connection_state_raw_event_replay_consistent st) =
  let pred = Replay.connection_state_raw_event_replay_consistent in
  Lem.lemma_initial_full_log_consistent_for_role
    st.cs_model.model_config.config_role st.cs_model.model_config;
  assert (pred (CS.initial st.cs_model.model_config));
  introduce forall (before after:CS.connection_state).
    pred before /\ Reach.connection_state_single_step before after ==> pred after
  with introduce _ ==> _ with replay_step before after;
  let stable : squash (
    forall (before after:CS.connection_state).
      {:pattern (pred after); (Reach.connection_state_single_step before after)}
      pred before /\ Reach.connection_state_single_step before after ==> pred after) = () in
  RTC.stable_on_closure Reach.connection_state_single_step pred stable

let base_secrets (st:CS.connection_state) (shared:C.kex_shared_secret_any)
  : Lemma
      (requires Reach.connection_state_consistent st /\
        st.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared)
      (ensures (
        let keys = st.cs_model.model_handshake.hs_keys in
        let early = K.early_secret B.empty in
        let handshake = K.handshake_secret early shared in
        keys.ks_early_secret == Some early /\
        keys.ks_handshake_secret == Some handshake /\
        keys.ks_master_secret == Some (K.master_secret handshake))) =
  Lem.lemma_connection_state_consistent_shared_secret_supported_profile_key_schedule_lineage st;
  let keys = st.cs_model.model_handshake.hs_keys in
  match keys.ks_early_secret, keys.ks_handshake_secret, keys.ks_master_secret with
  | Some early, Some handshake, Some master ->
    Seq.lemma_eq_elim early (K.early_secret B.empty);
    Seq.lemma_eq_elim handshake (K.handshake_secret early shared);
    Seq.lemma_eq_elim master (K.master_secret handshake)
  | _, _, _ -> ()

let checkpoint_secret (st:CS.connection_state) (epoch:CS.traffic_epoch)
  (label:CS.traffic_label) (base:C.secret) (transcript:B.bytes)
  : Lemma
      (requires
        (match epoch with
         | CS.TrafficHandshake -> st.cs_model.model_handshake.hs_keys.ks_handshake_secret
         | CS.TrafficApplication -> st.cs_model.model_handshake.hs_keys.ks_master_secret) == Some base /\
        Corr.transcript_checkpoint_bytes
          (match epoch with | CS.TrafficHandshake -> Id.TH_SH | CS.TrafficApplication -> Id.TH_SF)
          st.cs_model.model_handshake == Some transcript)
      (ensures KM.expected_traffic_secret_for_state (Id.traffic_id epoch label) st ==
        Some (KM.derive_traffic_secret_for_label epoch label base transcript)) =
  assert (KM.expected_traffic_secret_for_state (Id.traffic_id epoch label) st ==
    Some (KM.derive_traffic_secret_for_label epoch label base transcript)) by
    (FStar.Tactics.norm [delta_only [
      `%KM.expected_traffic_secret_for_state; `%Id.traffic_id;
      `%KM.traffic_secret_base_for_epoch; `%KM.transcript_bytes_for_key_checkpoint;
      `%Corr.key_checkpoint_for_epoch; `%Corr.key_derivation_checkpoint_transcript]; iota; zeta];
     FStar.Tactics.smt ())

let stored_slot (st:CS.connection_state) (epoch:CS.traffic_epoch) (label:CS.traffic_label)
  (secret:SSProve.Word.word 256)
  : Lemma
      (requires
        Some? (CS.traffic_material_for_label st.cs_model.model_handshake.hs_keys epoch label) ==>
        KM.traffic_material_matches_expected_at_count (Id.traffic_id epoch label) st 0 /\
        KM.expected_traffic_secret_for_state (Id.traffic_id epoch label) st == Some (E.decode secret))
      (ensures slot_matches (CS.negotiated_aead_alg st.cs_model.model_handshake) secret
        (CS.traffic_material_for_label st.cs_model.model_handshake.hs_keys epoch label)) =
  match CS.traffic_material_for_label st.cs_model.model_handshake.hs_keys epoch label with
  | None -> ()
  | Some material ->
    let alg = CS.negotiated_aead_alg st.cs_model.model_handshake in
    Seq.lemma_eq_elim material.traffic_secret (E.decode secret);
    Seq.lemma_eq_elim material.traffic_key (K.derive_aead_key alg (E.decode secret));
    Seq.lemma_eq_elim material.traffic_iv (K.derive_aead_iv (E.decode secret))

let server_handshake_material st shared hello traffic =
  reachable_replay st;
  base_secrets st shared;
  Lem.lemma_connection_state_consistent_first_epoch_handshake_traffic_material_slots_match_expected st;
  let base = K.handshake_secret (K.early_secret B.empty) shared in
  let secret = K.server_handshake_traffic_secret base (C.sha256 hello) in
  E.decode_encode secret;
  checkpoint_secret st CS.TrafficHandshake CS.ServerTraffic base hello;
  stored_slot st CS.TrafficHandshake CS.ServerTraffic (E.encode secret)

let client_handshake_material st shared hello traffic =
  reachable_replay st;
  base_secrets st shared;
  Lem.lemma_connection_state_consistent_first_epoch_handshake_traffic_material_slots_match_expected st;
  let base = K.handshake_secret (K.early_secret B.empty) shared in
  let secret = K.client_handshake_traffic_secret base (C.sha256 hello) in
  E.decode_encode secret;
  checkpoint_secret st CS.TrafficHandshake CS.ClientTraffic base hello;
  stored_slot st CS.TrafficHandshake CS.ClientTraffic (E.encode secret)

let checkpoint_correspondence limit p st shared hello finished =
  reachable_replay st;
  base_secrets st shared;
  Lem.lemma_connection_state_consistent_first_epoch_handshake_traffic_material_slots_match_expected st;
  Lem.lemma_connection_state_no_key_update_trace_first_epoch_application_traffic_material_slots_match_expected st;
  let m = D.no_psk p (E.encode shared) (E.from_bytes hello) (E.from_bytes finished) in
  D.decoded_correspondence limit p shared hello finished m;
  checkpoint_secret st CS.TrafficHandshake CS.ClientTraffic (E.decode m.handshake) hello;
  checkpoint_secret st CS.TrafficHandshake CS.ServerTraffic (E.decode m.handshake) hello;
  checkpoint_secret st CS.TrafficApplication CS.ClientTraffic (E.decode m.master) finished;
  checkpoint_secret st CS.TrafficApplication CS.ServerTraffic (E.decode m.master) finished;
  stored_slot st CS.TrafficHandshake CS.ClientTraffic m.client_handshake;
  stored_slot st CS.TrafficHandshake CS.ServerTraffic m.server_handshake;
  stored_slot st CS.TrafficApplication CS.ClientTraffic m.client_application;
  stored_slot st CS.TrafficApplication CS.ServerTraffic m.server_application
