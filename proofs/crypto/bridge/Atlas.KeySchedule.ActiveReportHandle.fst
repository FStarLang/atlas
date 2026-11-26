module Atlas.KeySchedule.ActiveReportHandle

module I = Atlas.KeySchedule.ActiveFinishedInstall
module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module Obs = Atlas.KeySchedule.ActiveCutObservation
module Rep = Atlas.KeySchedule.ActiveFirstReport
module Failure = Atlas.KeySchedule.ActiveAuthFailure
module FC = Atlas.KeySchedule.ActiveFinishedCut
module J = Atlas.KeySchedule.ActiveClientJournal
module Mil = Atlas.KeySchedule.ActiveClientMilestone
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module CS = TLS13.Spec.StateMachine
module Cr = TLS13.Crypto.Spec
module K = TLS13.Keys
module B = TLS13.Bytes
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.Encoding
module Reach = Atlas.KeySchedule.Reachable
module R = TLS13.Spec.StateMachine.Reachability
module ID = FStar.IndefiniteDescription
module A = Atlas.KeySchedule.ActiveAuthBranches
module Flight = Atlas.KeySchedule.ActiveFlightHistory
module Session = Atlas.KeySchedule.ActiveSessionFlight
module Matched = Atlas.KeySchedule.ActiveMatchedDH
module H = TLS13.Impl.Server.HandshakeTrace
module L = FStar.List.Tot

// The address is already determined at ServerHello; neither a DH seed nor
// the Finished key is an input. The original transcript bytes remain in the
// handle even if a public share has an equivalent wire encoding.
let address (hs:CS.handshake_state) : GTot (option I.handle) =
  match hs.hs_client_hello,hs.hs_server_hello,Corr.transcript_checkpoint_bytes Id.TH_SH hs with
  | Some ch,Some sh,Some bytes -> (match CS.client_hello_kex ch Cr.KexX25519,Mil.server_share sh with
    | Some x, Some y -> Some (I.address (DH.encode x) (DH.encode y) (X.from_bytes bytes))
    | _ -> None)
  | _ -> None

let report_address (r:Cut.cut CS.connection_state) =
  match J.journal r.after with | Some (_,Some (_,m)) -> address m.CS.model_handshake | _ -> None

let hello_address (a b:CS.connection_model)
  : Lemma (requires Matched.same_hellos a b)
    (ensures address a.model_handshake == address b.model_handshake) =
  match a.model_handshake.hs_client_hello,a.model_handshake.hs_server_hello with
  | Some _,Some _ -> () | _ -> ()

private let observed (hs:CS.handshake_state{Some? hs.hs_keys.ks_master_secret}) (o:N.agreement)
  : Lemma (requires Mil.milestone hs == N.VerifiedServerFinished o)
    (ensures (let cp = Corr.transcript_checkpoint_bytes Id.TH_SH hs in
      Some? cp /\ Some? hs.hs_keys.ks_handshake_secret /\
      o.server_hs == K.server_handshake_traffic_secret (Some?.v hs.hs_keys.ks_handshake_secret) (Cr.sha256 (Some?.v cp)) /\
      address hs == Some (I.address (DH.encode o.client_share) (DH.encode o.server_share) (X.from_bytes (Some?.v cp))))) =
  match hs.hs_client_hello,hs.hs_server_hello,hs.hs_certificate_verify,hs.hs_validated_peer,
        hs.hs_keys.ks_handshake_secret,Corr.transcript_checkpoint_bytes Id.TH_SH hs with
  | Some ch,Some sh,Some cv,Some peer,Some _,Some _ ->
    (match Cr.certificate_raw_public_key peer.TLS13.X509.Spec.leaf_public_key,
      CS.client_hello_kex ch Cr.KexX25519,Mil.server_share sh,TLS13.Wire.Semantics.serverHello_cipher_suite sh with
     | Some (TLS13.Crypto.RawKey.RawP256 _),Some _,Some _,Some _ -> ()
     | _ -> ())
  | _ -> ()

let representative (r:Cut.cut CS.connection_state) (client:CS.connection_state) =
  let hs = client.cs_model.model_handshake in
  R.connection_state_consistent client /\ client.cs_model.model_config.config_role == CS.ClientEndpoint /\
  address hs == report_address r /\ Some? r.observed /\ Some? hs.hs_keys.ks_shared_secret /\
  Some? hs.hs_keys.ks_server_handshake_traffic /\
  (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret == (Some?.v r.observed).server_hs

let identifies (r:Cut.cut CS.connection_state) (msg:B.bytes) (tag:Cr.digest32)
  : Lemma (requires Obs.recorded r.after r.keys r.observed /\ Rep.justified r (Rep.Finished msg tag))
    (ensures Some? (report_address r) /\ Some? r.observed /\
      (let o = Some?.v r.observed in let key = K.finished_key o.server_hs in
       tag == Cr.hmac_sha256 key (Cr.sha256 msg) /\
       (exists xs. FC.exact r.prior xs /\ FC.fresh xs key msg)) /\ (exists st. representative r st)) =
  eliminate exists cred xs t cv key. r.intended == Some (cred.N.verification_point <: N.point) /\
    FC.exact r.prior xs /\ Failure.evidence r xs cred t cv (Failure.FreshFinished key msg tag) with (
    eliminate exists i m. Failure.model_at r t cv i m /\ Failure.explains r xs cred.verification_point m t
      (Failure.FreshFinished key msg tag) with (
      let hs = m.CS.model_handshake in
      let client = ID.indefinite_description_ghost CS.connection_state (fun st -> R.connection_state_consistent st /\ st.cs_model == m) in
      assert (Some? r.observed);
      let o = Some?.v r.observed in
      assert (Some? hs.hs_keys.ks_master_secret /\ Mil.milestone hs == N.VerifiedServerFinished o);
      observed hs o;
      TLS13.ConnectionState.Lemmas.lemma_consistent_master_has_shared client;
      let shared = Some?.v hs.hs_keys.ks_shared_secret in let cp = Some?.v (Corr.transcript_checkpoint_bytes Id.TH_SH hs) in
      Reach.base_secrets client shared;
      Reach.server_handshake_material client shared cp (Some?.v hs.hs_keys.ks_server_handshake_traffic);
      assert (key == K.finished_key o.server_hs);
      introduce exists st. representative r st with client and ();
      introduce exists es. FC.exact r.prior es /\ FC.fresh es (K.finished_key o.server_hs) msg with xs and ()))

let earlier_issuer (r:Cut.cut CS.connection_state) (p:N.point) (h:I.handle) : prop =
  exists sid (src:A.source) ss start sh a pre step post earlier material output ds.
    src.cred.verification_point == p /\ Session.aligned sid src.cred src.signer r.prior (L.rev ss) /\
    Flight.witness src.cred src.signer ss start sh a pre step post earlier material output ds /\
    address earlier.H.after.cs_model.model_handshake == Some h

private let origin (r:Cut.cut CS.connection_state) (m:CS.connection_model) (p:N.point)
  (t:B.bytes) (start:CS.handshake_start) (h:I.handle)
  : Lemma (requires A.matched r p m start t /\ address m.model_handshake == Some h)
    (ensures earlier_issuer r p h) =
  eliminate exists sid a (src:A.source) (obs:N.agreement) sh ss pre step post earlier material output ds.
    L.memP (sid,p,a) (Cut.ledger r.prior) /\ a.N.transcript == t /\ src.cred.verification_point == p /\
    r.observed == Some obs /\ r.keys == obs.N.app /\ obs.leaf_point == p /\
    Matched.same_hellos m earlier.H.after.cs_model /\
    Session.aligned sid src.cred src.signer r.prior (L.rev ss) /\
    Flight.witness src.cred src.signer ss start sh a pre step post earlier material output ds /\
    Matched.same_bases m earlier.H.after.cs_model /\ Matched.verifies_from m earlier.H.after.cs_model
  with (hello_address m earlier.after.cs_model;
    introduce exists j (s:A.source) ys v msg b u node w e mat out d.
      s.cred.verification_point == p /\ Session.aligned j s.cred s.signer r.prior (L.rev ys) /\
      Flight.witness s.cred s.signer ys v msg b u node w e mat out d /\
      address e.H.after.cs_model.model_handshake == Some h
    with sid src ss start sh a pre step post earlier material output ds and ())

let prior_flight (r:Cut.cut CS.connection_state) (msg:B.bytes) (tag:Cr.digest32)
  : Lemma (requires Obs.recorded r.after r.keys r.observed /\ Rep.justified r (Rep.Finished msg tag))
    (ensures Some? r.intended /\ Some? (report_address r) /\
      earlier_issuer r (Some?.v r.intended) (Some?.v (report_address r))) =
  identifies r msg tag;
  eliminate exists cred xs t cv key. r.intended == Some (cred.N.verification_point <: N.point) /\
    FC.exact r.prior xs /\ Failure.evidence r xs cred t cv (Failure.FreshFinished key msg tag) with (
    eliminate exists i m. Failure.model_at r t cv i m /\ Failure.explains r xs cred.verification_point m t
      (Failure.FreshFinished key msg tag) with (
      eliminate exists start. A.matched r cred.verification_point m start t
      with (origin r m cred.verification_point t start (Some?.v (report_address r)))))
