module Atlas.KeySchedule.FinishedTransition

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module H = TLS13.Handshake.Spec
module K = TLS13.Keys
module Sem = TLS13.Wire.Semantics
module Seq = FStar.Seq
module D = Atlas.KeySchedule.Derivations
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finished
module Reach = Atlas.KeySchedule.Reachable
module Consistent = TLS13.Spec.StateMachine.Reachability
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module P = TLS.Crypto
module R = Atlas.KeySchedule.Primitives
module G = TLS13.Wire.Generated.Finished

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

private let verified (limit:nat) (p:P.primitives{R.agrees limit p})
  (f:F.builder{F.realizes limit f}) (before:CS.connection_state)
  (shared:C.secret) (hello:B.bytes{B.length hello <= limit})
  (traffic:CS.traffic_key_material) (fin:G.finished)
  : Lemma
      (requires Consistent.connection_state_consistent before /\
        before.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared /\
        Corr.transcript_checkpoint_bytes Id.TH_SH before.cs_model.model_handshake == Some hello /\
        before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic == Some traffic /\
        B.length before.cs_model.model_handshake.hs_transcript <= limit /\
        H.verify_finished traffic.traffic_secret
          (C.sha256 before.cs_model.model_handshake.hs_transcript) fin)
      (ensures B.append before.cs_model.model_handshake.hs_transcript
          (W.serialize_handshake (M.Finished fin)) ==
        F.result f before.cs_model.model_handshake.hs_transcript
          (F.handshake_key p (E.encode shared) (E.from_bytes hello))) =
  let hs = before.cs_model.model_handshake in
  Reach.server_handshake_material before shared hello traffic;
  let m = D.no_psk p (E.encode shared) (E.from_bytes hello) [] in
  assert (E.from_bytes B.empty == []);
  D.decoded_correspondence limit p shared hello B.empty m;
  assert (traffic.traffic_secret == E.decode (F.handshake_key p (E.encode shared) (E.from_bytes hello)));
  Seq.lemma_eq_elim (Sem.finished_verify_data fin)
    (K.finished_verify_data traffic.traffic_secret (C.sha256 hs.hs_transcript));
  F.serialized_correspondence limit f hs.hs_transcript
    (F.handshake_key p (E.encode shared) (E.from_bytes hello))
    (W.serialize_handshake (M.Finished fin))

let sent limit p f before after delta fin shared hello =
  let old = before.cs_model in
  let hs = old.model_handshake in
  assert (CS.legal_handshake_message old CL.Sent (M.Finished fin));
  assert (CS.step_handshake_message old CL.Sent (M.Finished fin) == Some after.cs_model);
  assert (after.cs_model.model_handshake.hs_server_finished == Some fin /\
    after.cs_model.model_handshake.hs_keys == hs.hs_keys /\
    after.cs_model.model_handshake.hs_transcript ==
      B.append hs.hs_transcript (W.serialize_handshake (M.Finished fin))) by
    (FStar.Tactics.norm [delta_only [
      `%CS.step_handshake_message; `%CS.with_handshake_stage;
      `%CS.append_handshake_to_transcript; `%TLS13.Transcript.append]; iota; zeta];
     FStar.Tactics.smt ());
  match hs.hs_keys.ks_server_handshake_traffic with
  | None -> ()
  | Some traffic ->
    verified limit p f before shared hello traffic fin

#push-options "--fuel 1 --ifuel 0"
let received limit p f before after delta fin shared hello =
  let old = before.cs_model in
  let hs = old.model_handshake in
  assert (CS.legal_handshake_message old CL.Received (M.Finished fin));
  assert (CS.step_handshake_message old CL.Received (M.Finished fin) == Some after.cs_model);
  Reach.base_secrets before shared;
  let master = K.master_secret (K.handshake_secret (K.early_secret B.empty) shared) in
  let full = B.append hs.hs_transcript (W.serialize_handshake (M.Finished fin)) in
  assert (after.cs_model.model_handshake.hs_server_finished == Some fin /\
    after.cs_model.model_handshake.hs_server_finished_verified /\
    after.cs_model.model_handshake.hs_transcript == full /\
    after.cs_model.model_handshake.hs_keys.ks_server_application_traffic ==
      Some (CS.traffic_key_material_for_secret (CS.negotiated_aead_alg hs)
        (K.server_application_traffic_secret master (C.sha256 full)))) by
    (FStar.Tactics.norm [delta_only [
      `%CS.step_handshake_message; `%CS.with_handshake_stage;
      `%CS.append_handshake_to_transcript; `%TLS13.Transcript.append; `%TLS13.Transcript.hash];
      iota; zeta];
     FStar.Tactics.smt ());
  match hs.hs_keys.ks_server_handshake_traffic with
  | None -> ()
  | Some traffic ->
    verified limit p f before shared hello traffic fin;
    F.material_inputs limit p f (E.encode shared) (E.from_bytes hello) hs.hs_transcript;
    let m = F.material p f (E.encode shared) (E.from_bytes hello) (E.from_bytes hs.hs_transcript) in
    D.decoded_correspondence limit p shared hello full m
#pop-options

let received_client before after delta fin =
  assert (CS.legal_handshake_message before.cs_model CL.Received (M.Finished fin));
  assert (CS.step_handshake_message before.cs_model CL.Received (M.Finished fin) == Some after.cs_model);
  assert (Some? before.cs_model.model_handshake.hs_keys.ks_master_secret);
  assert (Some? before.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic);
  ()
