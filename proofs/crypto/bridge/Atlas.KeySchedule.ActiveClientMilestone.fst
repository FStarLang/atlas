module Atlas.KeySchedule.ActiveClientMilestone

module N = Atlas.KeySchedule.ActiveHandshake
module J = Atlas.KeySchedule.ActiveClientJournal
module O = Atlas.KeySchedule.ActiveClientOrigin
module G = Atlas.KeySchedule.ActiveAgreement
module CS = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module X = TLS13.X509.Spec
module K = TLS13.Keys
module Tr = Atlas.KeySchedule.Transcript
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Sem = TLS13.Wire.Semantics
module T = TLS13.Types
module Reach = TLS13.Spec.StateMachine.Reachability
module ID = FStar.IndefiniteDescription

let app (master:C.secret) (h:CS.handshake_state) : GTot N.app_keys =
  let digest = C.sha256 h.hs_transcript in
  { N.client_app=K.client_application_traffic_secret master digest;
    server_app=K.server_application_traffic_secret master digest }

private let server_share (sh:TLS13.Wire.Generated.ServerHello.serverHello) : option C.x25519_public =
  match CS.server_hello_kex sh with
  | Some (| g,share |) -> if g = C.KexX25519 then Some share else None
  | None -> None

// Neither the intended point nor a server witness is an input. Inspect the
// actual validated leaf and keys of the accepting client, including on the
// out-of-profile branch.
let milestone (h:CS.handshake_state{Some? h.hs_keys.ks_master_secret})
  : GTot (N.milestone N.Client) =
  let keys = app (Some?.v h.hs_keys.ks_master_secret) h in
  let outside = N.VerifiedOutsideProfile keys in
  match h.hs_client_hello,h.hs_server_hello,h.hs_certificate_verify,h.hs_validated_peer,
        h.hs_keys.ks_handshake_secret,Corr.transcript_checkpoint_bytes Id.TH_SH h with
  | Some ch, Some sh, Some cv, Some peer, Some hs, Some hello ->
    (match C.certificate_raw_public_key peer.X.leaf_public_key,
           CS.client_hello_kex ch C.KexX25519, server_share sh,
           Sem.serverHello_cipher_suite sh with
     | Some (TLS13.Crypto.RawKey.RawP256 point), Some client, Some server, Some suite ->
       if TLS13.Bytes.length point = 64 && Sem.certificateVerify_scheme cv = T.Ecdsa_secp256r1_sha256 &&
          Tr.server_mode sh = Some (TLS.Check.WithoutPSK TLS.Types.SHA256)
       then N.VerifiedServerFinished {N.leaf_point=point; suite=suite; client_share=client;
         server_share=server; through_finished=h.hs_transcript; app=keys;
         client_hs=K.client_handshake_traffic_secret hs (C.sha256 hello);
         server_hs=K.server_handshake_traffic_secret hs (C.sha256 hello)}
       else outside
     | _ -> outside)
  | _ -> outside

let keys (e:N.milestone N.Client) : N.app_keys =
  match e with | N.VerifiedServerFinished v -> v.app | N.VerifiedOutsideProfile v -> v

let retains (h:CS.handshake_state{Some? h.hs_keys.ks_master_secret})
  : Lemma (keys (milestone h) == app (Some?.v h.hs_keys.ks_master_secret) h) =
  match h.hs_client_hello,h.hs_server_hello,h.hs_certificate_verify,h.hs_validated_peer,
        h.hs_keys.ks_handshake_secret,Corr.transcript_checkpoint_bytes Id.TH_SH h with
  | Some ch, Some sh, Some cv, Some peer, Some _, Some _ ->
    (match C.certificate_raw_public_key peer.X.leaf_public_key,
           CS.client_hello_kex ch C.KexX25519, server_share sh,
           Sem.serverHello_cipher_suite sh with
     | Some (TLS13.Crypto.RawKey.RawP256 _), Some _, Some _, Some _ -> ()
     | _ -> ())
  | _ -> ()

let first (st:CS.connection_state) (index:nat) (m:CS.connection_model)
  : Ghost (N.milestone N.Client)
    (requires J.exact st /\ J.journal st == Some (st.cs_model,Some (index,m)))
    (ensures fun e ->
      let h = m.model_handshake in
      Some? h.hs_keys.ks_master_secret /\ e == milestone h /\
      keys e == app (Some?.v h.hs_keys.ks_master_secret) h) =
  let past = ID.indefinite_description_ghost CS.connection_state (fun past ->
    Reach.connection_state_consistent past /\ past.cs_model == m) in
  O.reachable past;
  retains m.model_handshake;
  milestone m.model_handshake

let milestones (st:CS.connection_state{J.exact st}) : GTot (list (N.milestone N.Client)) =
  match J.journal st with
  | Some (_,Some (i,m)) -> [first st i m]
  | _ -> []

let agrees (st:CS.connection_state) (l:G.local) (fin:TLS13.Wire.Generated.Finished.finished)
  (cred:N.credential)
  : Lemma (requires (
      let m = st.cs_model in let h = m.model_handshake in
      Reach.connection_state_consistent st /\ m.model_config.config_role == CS.ClientEndpoint /\
      m.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
      Atlas.KeySchedule.ActiveClient.binds_name m.model_config cred.identity /\
      G.local_hellos l.messages /\ h.hs_client_hello == Some l.messages.ch /\
      h.hs_server_hello == Some l.messages.sh /\ h.hs_keys.ks_shared_secret == Some l.shared /\
      h.hs_transcript == G.finished l.messages fin))
    (ensures (
      let h = st.cs_model.model_handshake in
      Some? h.hs_keys.ks_master_secret /\ milestone h ==
        N.VerifiedServerFinished (G.observation cred.verification_point l fin))) =
  let m = st.cs_model in let h = m.model_handshake in
  O.reachable st;
  let _ = O.signed_prefix st cred in
  Atlas.KeySchedule.Reachable.base_secrets st l.shared;
  let peer = Some?.v h.hs_validated_peer in
  assert (O.validated m.model_config peer);
  assert (C.certificate_raw_public_key peer.X.leaf_public_key ==
          Some (TLS13.Crypto.RawKey.RawP256 cred.verification_point));
  assert (Corr.transcript_checkpoint_bytes Id.TH_SH h == Some (G.hellos l.messages))
