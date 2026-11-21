module Atlas.KeySchedule.ActiveAuthFailure

module A = Atlas.KeySchedule.ActiveAuthBranches
module FC = Atlas.KeySchedule.ActiveFinishedCut
module F = Atlas.KeySchedule.ActiveFinishedLedger
module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module Chron = Atlas.KeySchedule.ActiveChronology
module Native = Atlas.KeySchedule.ActiveClientSession
module J = Atlas.KeySchedule.ActiveClientJournal
module AC = Atlas.KeySchedule.ActiveClient
module P = Atlas.KeySchedule.ActivePrefix
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module Cr = TLS13.Crypto.Spec
module B = TLS13.Bytes
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module CV = TLS13.Wire.Generated.CertificateVerify
module L = FStar.List.Tot
module ID = FStar.IndefiniteDescription
module Producer = Atlas.KeySchedule.ActiveFinishedProducer
module Obs = Atlas.KeySchedule.ActiveCutObservation
module CMil = Atlas.KeySchedule.ActiveClientMilestone
module R = TLS13.Spec.StateMachine.Reachability

type reason =
  | UnqueriedSignature
  | Collision : x:B.bytes -> y:B.bytes -> reason
  | FreshFinished : key:Cr.secret -> transcript:B.bytes -> tag:Cr.digest32 -> reason

let explains (r:Cut.cut CS.connection_state) (xs:list F.entry) (p:N.point) (m:CS.connection_model)
  (t:B.bytes) (why:reason) : GTot prop =
    match why with
     | UnqueriedSignature -> A.unseen (Cut.ledger r.prior) p t
     | Collision x y -> x <> y /\ Cr.sha256 x == Cr.sha256 y
     | FreshFinished key msg tag ->
       (exists start. A.matched r p m start t) /\
       FC.accepted_mac m key msg tag /\ FC.fresh xs key msg

let model_at (r:Cut.cut CS.connection_state) (t:B.bytes) (cv:CV.certificateVerify) (i:nat) (m:CS.connection_model) =
  J.journal r.after == Some (r.after.cs_model,Some (i,m)) /\ m.model_handshake.hs_certificate_verify == Some cv /\
    Corr.transcript_checkpoint_bytes Id.TH_before_CV m.model_handshake == Some t

let evidence (r:Cut.cut CS.connection_state) (xs:list F.entry) (cred:N.credential)
  (t:B.bytes) (cv:CV.certificateVerify) (why:reason) : GTot prop =
  Cr.verify_signature TLS13.Types.Ecdsa_secp256r1_sha256 cred.identity (P.input_spec t)
    (TLS13.Wire.Semantics.certificateVerify_signature_bytes cv) /\
  (exists i m. model_at r t cv i m /\ explains r xs cred.verification_point m t why)

private let fresh_reason (r:Cut.cut CS.connection_state) (xs:list F.entry) (p:N.point) (m:CS.connection_model)
  (t:B.bytes) (start:CS.handshake_start{A.matched r p m start t}) (key:Cr.secret) (msg:B.bytes) (tag:Cr.digest32)
  : Lemma (requires FC.accepted_mac m key msg tag /\ FC.fresh xs key msg)
    (ensures explains r xs p m t (FreshFinished key msg tag)) =
  introduce exists s. A.matched r p m s t with start and ()

private let finished (r:Cut.cut CS.connection_state{Cut.violation r}) (xs:list F.entry{FC.exact r.prior xs})
  (p:N.point{r.intended == Some p}) (m:CS.connection_model) (i:nat) (t:B.bytes) (start:CS.handshake_start{A.matched r p m start t})
  : Ghost reason (requires J.journal r.after == Some (r.after.cs_model,Some (i,m)) /\
      Obs.recorded r.after r.keys r.observed) (ensures fun w -> explains r xs p m t w) =
  let client = ID.indefinite_description_ghost CS.connection_state (fun client ->
    R.connection_state_consistent client /\ client.cs_model == m) in
  let key,msg,tag,v = FC.matched_failure r xs p client start t in
  match v with
  | Some e -> if e.F.transcript <> msg then Collision e.F.transcript msg else (
      let prod = Producer.find r.prior xs e in
      let obs = Some?.v r.observed in
      (match CMil.milestone m.model_handshake with
       | N.VerifiedServerFinished _ -> Producer.replay client e prod obs
       | _ -> false_elim ());
      false_elim ())
  | None ->
    assert (FC.accepted_mac client.cs_model key msg tag);
    assert (FC.fresh xs key msg);
    fresh_reason r xs p m t start key msg tag;
    FreshFinished key msg tag

let explain (st:Chron.state CS.connection_state) (k:N.kernel CS.connection_state{Native.native k /\ Chron.invariant k st})
  (client:N.sid) (r:Cut.cut CS.connection_state{Cut.first client st.past == Some r /\ Cut.violation r})
  (cred:N.credential{r.intended == Some cred.verification_point}) (xs:list F.entry{FC.exact r.prior xs})
  : Ghost (t:B.bytes & cv:CV.certificateVerify & why:reason{evidence r xs cred t cv why})
    (requires not TLS13.KEX.client_offers_hybrid /\ AC.binds_name r.after.cs_model.model_config cred.identity /\
      A.sources st.past r cred.verification_point) (ensures fun _ -> True) =
  let t,cv = A.classify st k client r cred in
  let p = cred.verification_point in let calls = Cut.ledger r.prior in
  let i,m = ID.indefinite_description_ghost (nat & CS.connection_model) (fun (i,m) ->
    J.journal r.after == Some (r.after.cs_model,Some (i,m))) in
  assert (model_at r t cv i m);
  let why : w:reason{explains r xs p m t w} =
    if A.unseen calls p t then UnqueriedSignature
    else if A.collision calls p t then
      let a = ID.indefinite_description_ghost N.signing_attempt (fun a ->
        a.transcript <> t /\ Cr.sha256 a.transcript == Cr.sha256 t /\
        (exists sid. L.memP (sid,p,a) calls)) in
      Collision a.transcript t
    else
      let start = ID.indefinite_description_ghost CS.handshake_start (fun start ->
        m.model_handshake.hs_client_hello == Some (CM.client_hello_of_start start) /\ A.matched r p m start t) in
      Native.faithful k; Obs.first k st.past client r;
      finished r xs p m i t start in
  introduce exists idx v. model_at r t cv idx v /\ explains r xs p v t why with i m and ();
  (| t,cv,why |)

let covered (st:Chron.state CS.connection_state) (r:Cut.cut CS.connection_state) =
  exists (cred:N.credential). r.intended == Some cred.verification_point /\
    AC.binds_name r.after.cs_model.model_config cred.identity /\
    A.sources st.past r cred.verification_point /\ FC.native r.prior

let accounted (st:Chron.state CS.connection_state) =
  forall sid (r:Cut.cut CS.connection_state). Cut.first sid st.past == Some r /\ Cut.violation r /\ covered st r ==>
    (exists (cred:N.credential) xs t cv why. r.intended == Some (cred.verification_point <: N.point) /\
      FC.exact r.prior xs /\ evidence r xs cred t cv why)

let sampled (limits:N.limits) (k:N.kernel CS.connection_state{Native.native k}) (a:N.strategy)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures SSProve.Distribution.supported (Chron.experiment limits k a) accounted) =
  let one (st:Chron.state CS.connection_state) : Lemma (Chron.invariant k st ==> accounted st) =
    if Chron.invariant k st then (
      let each (sid:N.sid) (r:Cut.cut CS.connection_state) : Lemma
        (Cut.first sid st.past == Some r /\ Cut.violation r /\ covered st r ==>
          (exists (cred:N.credential) xs t cv why. r.intended == Some (cred.verification_point <: N.point) /\
            FC.exact r.prior xs /\ evidence r xs cred t cv why)) =
        if Cut.first sid st.past == Some r /\ Cut.violation r /\ covered st r then (
          let cred = ID.indefinite_description_ghost N.credential (fun cred ->
            r.intended == Some cred.verification_point /\ AC.binds_name r.after.cs_model.model_config cred.identity /\
            A.sources st.past r cred.verification_point /\ FC.native r.prior) in
          let xs = FC.ledger r.prior in
          let (| t,cv,why |) = explain st k sid r cred xs in
          introduce exists (c:N.credential) es b v w. r.intended == Some (c.verification_point <: N.point) /\
            FC.exact r.prior es /\ evidence r es c b v w with cred xs t cv why and ()) in
      FStar.Classical.forall_intro_2 each) in
  FStar.Classical.forall_intro one;
  SSProve.Distribution.supported_mono (Chron.experiment limits k a) (Chron.invariant k) accounted
