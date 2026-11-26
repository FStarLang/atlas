module Atlas.KeySchedule.ActiveMatchedDH

module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module Obs = Atlas.KeySchedule.ActiveCutObservation
module F = Atlas.KeySchedule.ActiveSessionFlight
module Flight = Atlas.KeySchedule.ActiveFlightHistory
module Origin = Atlas.KeySchedule.ActiveClientOrigin
module Hellos = Atlas.KeySchedule.ActiveClientHellos
module Hello = Atlas.KeySchedule.ClientHello
module Signer = Atlas.KeySchedule.ActiveSigningOrigin
module Offer = Atlas.KeySchedule.ActiveServerOffer
module CJ = Atlas.KeySchedule.ActiveClientJournal
module J = Atlas.KeySchedule.ActiveServerJournal
module S = Atlas.KeySchedule.Signing
module DH = Atlas.KeySchedule.SelectedX25519
module Server = Atlas.KeySchedule.ServerHelloProduction
module Tr = Atlas.KeySchedule.Transcript
module CS = TLS13.Spec.StateMachine
module R = TLS13.Spec.StateMachine.Reachability
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Keys = Atlas.KeySchedule.Reachable
module K = TLS13.Keys
module HS = TLS13.Handshake.Spec
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module Mil = Atlas.KeySchedule.ActiveClientMilestone
module AC = Atlas.KeySchedule.ActiveClient
module Sem = TLS13.Wire.Semantics
module Lem = TLS13.ConnectionState.Lemmas
module CH = TLS13.Wire.Generated.ClientHello
module SH = TLS13.Wire.Generated.ServerHello
module H = TLS13.Impl.Server.HandshakeTrace
module CM = TLS13.Impl.ConnectionState.Model
module CL = TLS13.ConnectionLog
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module L = FStar.List.Tot
module ID = FStar.IndefiniteDescription

let accepted_snapshot (st:CS.connection_state) (ch:CH.clientHello) (sh:SH.serverHello)
  (peer:C.x25519_public)
  : Ghost (CS.handshake_start & C.x25519_private & C.secret)
    (requires R.connection_state_consistent st /\ st.cs_model.model_config.config_role == CS.ClientEndpoint /\
      st.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
      st.cs_model.model_handshake.hs_client_hello == Some ch /\
      st.cs_model.model_handshake.hs_server_hello == Some sh /\
      CS.server_hello_kex sh == Some (| C.KexX25519,peer |))
    (ensures fun (start,seed,shared) -> DH.client_snapshot st start ch sh seed shared /\
      CS.client_hello_kex ch C.KexX25519 == Some (C.x25519_public_from_private seed) /\
      C.x25519_shared seed peer == Some shared) =
  Origin.reachable st;
  Lem.lemma_consistent_master_has_shared st;
  Lem.lemma_consistent_shared_secret_stable_client_x25519_projection st;
  assert (Corr.client_x25519_key_share_projection st);
  let h = st.cs_model.model_handshake in
  let start = Some?.v h.hs_start in
  let sk = Some?.v start.start_client_key_share_private in
  let shared = Some?.v h.hs_keys.ks_shared_secret in
  assert (C.widen_secret (C.x25519_shared sk peer) == Some shared);
  C.lemma_widen_secret (C.x25519_shared sk peer);
  DH.client st start ch sh sk peer shared;
  start,sk,shared

let same_bases (client server:CS.connection_model) =
  let a = client.model_handshake.hs_keys in let b = server.model_handshake.hs_keys in
  Some? a.ks_shared_secret /\ a.ks_shared_secret == b.ks_shared_secret /\
  Some? a.ks_handshake_secret /\ a.ks_handshake_secret == b.ks_handshake_secret /\
  Some? a.ks_master_secret /\ a.ks_master_secret == b.ks_master_secret

let verifies_from (client server:CS.connection_model) : GTot prop =
  let h = client.model_handshake in let s = server.model_handshake in
  match s.hs_keys.ks_handshake_secret, Corr.transcript_checkpoint_bytes Id.TH_SH s,
        Corr.transcript_checkpoint_bytes Id.TH_before_SF h, h.hs_server_finished with
  | Some hs, Some hellos, Some transcript, Some fin ->
    HS.verify_finished (K.server_handshake_traffic_secret hs (C.sha256 hellos)) (C.sha256 transcript) fin
  | _,_,_,_ -> False

let same_hellos (client server:CS.connection_model) =
  client.model_handshake.hs_client_hello == server.model_handshake.hs_client_hello /\
  client.model_handshake.hs_server_hello == server.model_handshake.hs_server_hello

let accepted_tag (st:CS.connection_state) (shared:C.secret) (hello:B.bytes)
  : Lemma (requires (
      let m = st.cs_model in let h = m.model_handshake in
      R.connection_state_consistent st /\ m.model_config.config_role == CS.ClientEndpoint /\
      m.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
      h.hs_keys.ks_shared_secret == Some shared /\ Corr.transcript_checkpoint_bytes Id.TH_SH h == Some hello))
    (ensures verifies_from st.cs_model st.cs_model) =
  let h = st.cs_model.model_handshake in
  Origin.reachable st;
  Lem.lemma_accepted_client_checkpoint st;
  Keys.base_secrets st shared;
  let traffic = Some?.v h.hs_keys.ks_server_handshake_traffic in
  Keys.server_handshake_material st shared hello traffic;
  let cv = Some?.v h.hs_certificate_verify in let fin = Some?.v h.hs_server_finished in
  let t = ID.indefinite_description_ghost B.bytes (fun t ->
    HS.verify_finished traffic.traffic_secret (C.sha256 (Origin.cv_transcript t cv)) fin /\
    h.hs_transcript == B.append (Origin.cv_transcript t cv) (W.serialize_handshake (M.Finished fin))) in
  let prior = Some?.v (Corr.transcript_checkpoint_bytes Id.TH_before_SF h) in
  FStar.Seq.Properties.append_slices prior (W.serialize_handshake (M.Finished fin));
  FStar.Seq.Properties.append_slices (Origin.cv_transcript t cv) (W.serialize_handshake (M.Finished fin));
  assert (prior == Origin.cv_transcript t cv)

private let matched (st:CS.connection_state) (start:CS.handshake_start) (sh:SH.serverHello)
  (earlier:H.step) (material:B.bytes_of_len 128)
  : Lemma (requires (
      let m = st.cs_model in let h = m.model_handshake in let ch = CM.client_hello_of_start start in
      R.connection_state_consistent st /\ m.model_config.config_role == CS.ClientEndpoint /\
      m.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
      h.hs_client_hello == Some ch /\ h.hs_server_hello == Some sh /\
      earlier.before.cs_model.model_handshake.hs_client_hello == Some ch /\
      earlier.after.cs_model.model_handshake.hs_client_hello == Some ch /\
      earlier.after.cs_model.model_handshake.hs_server_hello == Some sh /\
      Server.derived earlier.before earlier.after material /\
      CS.server_hello_kex sh == Some (| C.KexX25519,C.x25519_public_from_private (CL.raw_slice material 32 64) |)))
    (ensures same_bases st.cs_model earlier.after.cs_model /\ verifies_from st.cs_model earlier.after.cs_model) =
  let seed = CL.raw_slice material 32 64 in
  let ch = CM.client_hello_of_start start in
  let _,sk,shared = accepted_snapshot st ch sh (C.x25519_public_from_private seed) in
  C.lemma_x25519_shared_agreement sk seed
    (C.x25519_public_from_private sk) (C.x25519_public_from_private seed);
  Keys.base_secrets st shared;
  assert (C.x25519_shared seed (C.x25519_public_from_private sk) == Some shared);
  accepted_tag st shared (Some?.v (Corr.transcript_checkpoint_bytes Id.TH_SH st.cs_model.model_handshake))

// Compare the journaled accepting model (not the end-of-drive model) with
// the server's state immediately after its earlier ServerHello production.
let before_first (st:Atlas.KeySchedule.ActiveChronology.state CS.connection_state)
  (client server:N.sid) (r:Cut.cut CS.connection_state) (index:nat) (m:CS.connection_model)
  (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (cfg:CS.connection_config) (a:N.signing_attempt)
  (start:CS.handshake_start{CM.valid_start start /\ start.start_client_hybrid_private == None})
  : Lemma (requires Cut.first client st.past == Some r /\ CJ.exact r.after /\
      CJ.journal r.after == Some (r.after.cs_model,Some (index,m)) /\
      F.projects server c f (CS.initial cfg) st.past /\
      L.memP (server,c.verification_point,a) (Cut.ledger r.prior) /\
      m.model_handshake.hs_client_hello == Some (CM.client_hello_of_start start) /\
      Corr.transcript_checkpoint_bytes Id.TH_before_CV m.model_handshake == Some a.transcript)
    (ensures exists sh ss pre step post earlier material output ds.
      m.model_handshake.hs_server_hello == Some sh /\
      Tr.server_mode sh == Some (TLS.Check.WithoutPSK TLS.Types.SHA256) /\
      F.aligned server c f r.prior (L.rev ss) /\
      Flight.witness c f ss start sh a pre step post earlier material output ds /\
      same_bases m earlier.H.after.cs_model /\ verifies_from m earlier.H.after.cs_model) =
  let past = ID.indefinite_description_ghost CS.connection_state (fun past ->
    R.connection_state_consistent past /\ past.cs_model == m) in
  Lem.lemma_accepted_client_checkpoint past;
  let sh = Some?.v m.model_handshake.hs_server_hello in
  Cut.original client st.past r;
  eliminate exists future h. st.past == L.append future (h::r.prior) /\
    Cut.first client r.prior == None /\ Cut.here client h r.prior == Some r
  with (F.prefix_facts server c f (CS.initial cfg) future (h::r.prior);
    F.prefix_facts server c f (CS.initial cfg) [h] r.prior);
  F.continuous server c f (CS.initial cfg) r.prior;
  let history = F.assemble server c f (CS.initial cfg) r.prior in
  F.locate server c f r.prior (L.rev history) a;
  eliminate exists (s:H.step). L.memP s (L.rev history) /\ H.valid c.identity c.scalar s /\
    L.memP a (J.signing_attempts (J.quantum c f s))
  with (
    J.attempts_exact a (J.quantum c f s);
    eliminate exists ds. L.memP (J.Attempt a.transcript a.result ds) (J.quantum c f s)
    with (Signer.signer c f s a.transcript a.result ds;
      Offer.checkpoint s.before (Some?.v (Signer.selection s.before)) a.transcript));
  Hello.actual start;
  Hello.parseback (Hello.of_start start) start.start_client_key_share_public;
  Hellos.checkpoint past a.transcript (CM.client_hello_of_start start) sh;
  F.before_first st client server r c f cfg a start sh;
  eliminate exists ss pre step post earlier material output ds.
    F.aligned server c f r.prior (L.rev ss) /\
    H.follows c.identity c.scalar (CS.initial cfg) (fst (F.latest server (CS.initial cfg) r.prior)) ss /\
    H.ordered ss /\ Flight.witness c f ss start sh a pre step post earlier material output ds
  with (
    matched past start sh earlier material;
    introduce exists msg xs p s q e mat out d.
      m.model_handshake.hs_server_hello == Some msg /\
      Tr.server_mode msg == Some (TLS.Check.WithoutPSK TLS.Types.SHA256) /\
      F.aligned server c f r.prior (L.rev xs) /\
      Flight.witness c f xs start msg a p s q e mat out d /\ same_bases m e.H.after.cs_model /\
      verifies_from m e.H.after.cs_model
    with sh ss pre step post earlier material output ds and ())

// Point aliases may use different certificates. Use the client's own trusted
// binding to identify its milestone, not the signing server's DER.
let protected (st:Atlas.KeySchedule.ActiveChronology.state CS.connection_state)
  (client server:N.sid) (r:Cut.cut CS.connection_state) (index:nat) (m:CS.connection_model)
  (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (trusted:N.credential{trusted.verification_point == c.verification_point})
  (cfg:CS.connection_config) (a:N.signing_attempt)
  (start:CS.handshake_start{CM.valid_start start /\ start.start_client_hybrid_private == None})
  : Lemma (requires Cut.first client st.past == Some r /\ Obs.recorded r.after r.keys r.observed /\
      CJ.journal r.after == Some (r.after.cs_model,Some (index,m)) /\
      r.intended == Some trusted.verification_point /\ AC.binds_name m.model_config trusted.identity /\
      F.projects server c f (CS.initial cfg) st.past /\
      L.memP (server,c.verification_point,a) (Cut.ledger r.prior) /\
      m.model_handshake.hs_client_hello == Some (CM.client_hello_of_start start) /\
      Corr.transcript_checkpoint_bytes Id.TH_before_CV m.model_handshake == Some a.transcript)
    (ensures (
      let h = m.model_handshake in
      Some? h.hs_keys.ks_master_secret /\
      (exists obs sh ss pre step post earlier material output ds.
        r.observed == Some obs /\ r.keys == obs.N.app /\
        Mil.milestone h == N.VerifiedServerFinished obs /\ obs.N.leaf_point == trusted.verification_point /\
        same_hellos m earlier.H.after.cs_model /\
        Flight.witness c f ss start sh a pre step post earlier material output ds /\
        F.aligned server c f r.prior (L.rev ss) /\ same_bases m earlier.H.after.cs_model /\
        verifies_from m earlier.H.after.cs_model))) =
  before_first st client server r index m c f cfg a start;
  let past = ID.indefinite_description_ghost CS.connection_state (fun past ->
    R.connection_state_consistent past /\ past.cs_model == m) in
  let h = m.model_handshake in
  let _,cv = Origin.signed_prefix past trusted in
  Hello.actual start;
  Hello.parseback (Hello.of_start start) start.start_client_key_share_public;
  eliminate exists sh ss pre step post earlier material output ds.
    h.hs_server_hello == Some sh /\ Tr.server_mode sh == Some (TLS.Check.WithoutPSK TLS.Types.SHA256) /\
    F.aligned server c f r.prior (L.rev ss) /\
    Flight.witness c f ss start sh a pre step post earlier material output ds /\
    same_bases m earlier.H.after.cs_model /\ verifies_from m earlier.H.after.cs_model
  with (
    let peer = C.x25519_public_from_private (CL.raw_slice material 32 64) in
    let _,sk,shared = accepted_snapshot past (CM.client_hello_of_start start) sh peer in
    Hellos.reachable past;
    let suite = Some?.v (Sem.serverHello_cipher_suite sh) in
    assert_norm (Atlas.KeySchedule.ActiveLedger.legitimate []);
    let l,fin = Origin.accepted_flight past (Some?.v h.hs_start) (CM.client_hello_of_start start)
      sh sk shared peer suite trusted [] in
    Mil.agrees past l fin trusted;
    let obs = Atlas.KeySchedule.ActiveAgreement.observation trusted.verification_point l fin in
    introduce exists v msg xs p s q e mat out d.
      r.observed == Some v /\ r.keys == v.N.app /\
      Mil.milestone h == N.VerifiedServerFinished v /\ v.N.leaf_point == trusted.verification_point /\
      same_hellos m e.H.after.cs_model /\
      Flight.witness c f xs start msg a p s q e mat out d /\
      F.aligned server c f r.prior (L.rev xs) /\ same_bases m e.H.after.cs_model /\ verifies_from m e.H.after.cs_model
    with obs sh ss pre step post earlier material output ds and ())
