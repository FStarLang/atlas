module Atlas.KeySchedule.ActiveAuthBranches

module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module Obs = Atlas.KeySchedule.ActiveCutObservation
module Offer = Atlas.KeySchedule.ActiveOfferHistory
module Native = Atlas.KeySchedule.ActiveClientSession
module J = Atlas.KeySchedule.ActiveClientJournal
module SJ = Atlas.KeySchedule.ActiveServerJournal
module S = Atlas.KeySchedule.Signing
module A = Atlas.KeySchedule.ActivePrefix
module Client = Atlas.KeySchedule.ActiveClient
module Origin = Atlas.KeySchedule.ActiveClientOrigin
module DH = Atlas.KeySchedule.ActiveMatchedDH
module Flight = Atlas.KeySchedule.ActiveFlightHistory
module Sessions = Atlas.KeySchedule.ActiveSessionFlight
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module R = TLS13.Spec.StateMachine.Reachability
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module H = TLS13.Impl.Server.HandshakeTrace
module B = TLS13.Bytes
module L = FStar.List.Tot
module ID = FStar.IndefiniteDescription
module Sem = TLS13.Wire.Semantics
module CV = TLS13.Wire.Generated.CertificateVerify

noeq type source = {
  cred:c:N.credential{SJ.profile c};
  signer:f:S.functions{S.realizes cred.identity cred.scalar f};
  cfg:CS.connection_config
}

let unseen (xs:list Cut.stamped) (p:N.point) (t:B.bytes) =
  forall sid a. L.memP (sid,p,a) xs ==> A.input_spec a.N.transcript <> A.input_spec t

let collision (xs:list Cut.stamped) (p:N.point) (t:B.bytes) =
  exists sid (a:N.signing_attempt). L.memP (sid,p,a) xs /\ a.transcript <> t /\ C.sha256 a.transcript == C.sha256 t

let rec lookup (xs:list Cut.stamped) (p:N.point) (t:B.bytes)
  : GTot (r:option (N.sid & N.signing_attempt){
    (match r with | None -> unseen xs p t | Some (sid,a) ->
      L.memP (sid,p,a) xs /\ A.input_spec a.transcript == A.input_spec t)}) (decreases xs) =
  match xs with
  | [] -> None
  | (sid,pt,a)::tl -> if pt = p && A.input_spec a.transcript = A.input_spec t then Some (sid,a)
    else lookup tl p t

let matched (r:Cut.cut CS.connection_state) (p:N.point) (m:CS.connection_model)
  (start:CS.handshake_start) (t:B.bytes) : prop =
  exists sid a (src:source) (obs:N.agreement) sh ss pre step post earlier material output ds.
    L.memP (sid,p,a) (Cut.ledger r.prior) /\ a.N.transcript == t /\ src.cred.verification_point == p /\
    r.observed == Some obs /\ r.keys == obs.N.app /\ obs.leaf_point == p /\
    DH.same_hellos m earlier.H.after.cs_model /\
    Sessions.aligned sid src.cred src.signer r.prior (L.rev ss) /\
    Flight.witness src.cred src.signer ss start sh a pre step post earlier material output ds /\
    DH.same_bases m earlier.H.after.cs_model /\ DH.verifies_from m earlier.H.after.cs_model

let classified (r:Cut.cut CS.connection_state) (trusted:N.credential) (t:B.bytes) (cv:CV.certificateVerify) =
      let p = trusted.verification_point in let xs = Cut.ledger r.prior in
      C.verify_signature TLS13.Types.Ecdsa_secp256r1_sha256 trusted.identity
        (A.input_spec t) (Sem.certificateVerify_signature_bytes cv) /\
      (exists i (m:CS.connection_model). J.journal r.after == Some (r.after.cs_model,Some (i,m)) /\
        m.CS.model_handshake.hs_certificate_verify == Some cv /\
        Corr.transcript_checkpoint_bytes Id.TH_before_CV m.model_handshake == Some t /\
        (unseen xs p t \/ collision xs p t \/
          (exists start. m.model_handshake.hs_client_hello == Some (CM.client_hello_of_start start) /\ matched r p m start t)))

let sources (ts:list (Cut.tick CS.connection_state)) (r:Cut.cut CS.connection_state) (p:N.point) =
  forall sid a. L.memP (sid,p,a) (Cut.ledger r.prior) ==>
    (exists (src:source). src.cred.verification_point == p /\
      Sessions.projects sid src.cred src.signer (CS.initial src.cfg) ts)

let partition (st:Atlas.KeySchedule.ActiveChronology.state CS.connection_state)
  (client:N.sid) (r:Cut.cut CS.connection_state{Cut.first client st.past == Some r})
  (trusted:N.credential{r.intended == Some trusted.verification_point})
  : Ghost (B.bytes & CV.certificateVerify)
    (requires Obs.recorded r.after r.keys r.observed /\ Client.binds_name r.after.cs_model.model_config trusted.identity /\
      Offer.history r.after.cs_event_log /\ sources st.past r trusted.verification_point)
    (ensures fun (t,cv) -> classified r trusted t cv) =
  let i,m = ID.indefinite_description_ghost (nat & CS.connection_model) (fun (i,m) ->
    J.journal r.after == Some (r.after.cs_model,Some (i,m))) in
  let past = ID.indefinite_description_ghost CS.connection_state (fun past ->
    R.connection_state_consistent past /\ past.cs_model == m) in
  let start = Offer.first r.after i m in
  let t,cv = Origin.signed_prefix past trusted in
  let p = trusted.verification_point in let xs = Cut.ledger r.prior in
  (match lookup xs p t with
   | None -> ()
   | Some (sid,a) -> if a.transcript <> t then (
       A.digest_collision a.transcript t;
       introduce exists j (b:N.signing_attempt). L.memP (j,p,b) xs /\ b.transcript <> t /\ C.sha256 b.transcript == C.sha256 t
       with sid a and ())
     else (
       let src = ID.indefinite_description_ghost source (fun src -> src.cred.verification_point == p /\
         Sessions.projects sid src.cred src.signer (CS.initial src.cfg) st.past) in
       DH.protected st client sid r i m src.cred src.signer trusted src.cfg a start;
       let h = m.CS.model_handshake in
       eliminate exists (obs:N.agreement) sh ss pre step post earlier material output ds.
         r.observed == Some obs /\ r.keys == obs.N.app /\
         Atlas.KeySchedule.ActiveClientMilestone.milestone h == N.VerifiedServerFinished obs /\ obs.leaf_point == p /\
         DH.same_hellos m earlier.H.after.cs_model /\
         Flight.witness src.cred src.signer ss start sh a pre step post earlier material output ds /\
         Sessions.aligned sid src.cred src.signer r.prior (L.rev ss) /\ DH.same_bases m earlier.H.after.cs_model /\
         DH.verifies_from m earlier.H.after.cs_model
       with (introduce exists j b (s:source) (v:N.agreement) msg ys u v0 w e mat out d.
         L.memP (j,p,b) xs /\ b.N.transcript == t /\ s.cred.verification_point == p /\
         r.observed == Some v /\ r.keys == v.N.app /\ v.leaf_point == p /\
         DH.same_hellos m e.H.after.cs_model /\
         Sessions.aligned j s.cred s.signer r.prior (L.rev ys) /\
         Flight.witness s.cred s.signer ys start msg b u v0 w e mat out d /\
         DH.same_bases m e.H.after.cs_model /\ DH.verifies_from m e.H.after.cs_model
       with sid a src obs sh ss pre step post earlier material output ds and ())));
  (if matched r p m start t then
     introduce exists v. m.model_handshake.hs_client_hello == Some (CM.client_hello_of_start v) /\ matched r p m v t
     with start and ());
  introduce exists idx (v:CS.connection_model). J.journal r.after == Some (r.after.cs_model,Some (idx,v)) /\
    v.CS.model_handshake.hs_certificate_verify == Some cv /\
    Corr.transcript_checkpoint_bytes Id.TH_before_CV v.model_handshake == Some t /\
    (unseen xs p t \/ collision xs p t \/
      (exists a. v.model_handshake.hs_client_hello == Some (CM.client_hello_of_start a) /\ matched r p v a t))
  with i m and ();
  t,cv

// The strict ledger, not the theorem caller, picks a possible source.
let classify (st:Atlas.KeySchedule.ActiveChronology.state CS.connection_state)
  (k:N.kernel CS.connection_state{Native.native k /\ Atlas.KeySchedule.ActiveChronology.invariant k st})
  (client:N.sid) (r:Cut.cut CS.connection_state{Cut.first client st.past == Some r})
  (trusted:N.credential{r.intended == Some trusted.verification_point})
  : Ghost (B.bytes & CV.certificateVerify)
    (requires Client.binds_name r.after.cs_model.model_config trusted.identity /\
      not TLS13.KEX.client_offers_hybrid /\ sources st.past r trusted.verification_point)
    (ensures fun (t,cv) -> classified r trusted t cv) =
  Native.faithful k;
  Native.first k client st.past;
  Obs.first k st.past client r;
  partition st client r trusted
