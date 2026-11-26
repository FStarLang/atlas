module Atlas.KeySchedule.ActiveFirstReport

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module D = SSProve.Distribution
module P = Atlas.KeySchedule.ActiveTraceProjection
module R = Atlas.KeySchedule.ActiveRichAuthentication
module G = Atlas.KeySchedule.ActiveCutGuess
module T = Atlas.KeySchedule.ActiveChronology
module C = Atlas.KeySchedule.ActiveCut
module F = Atlas.KeySchedule.ActiveFinishedCut
module A = Atlas.KeySchedule.ActiveAuthBranches
module E = Atlas.KeySchedule.ActiveAuthFailure
module CR = Atlas.KeySchedule.ActiveCollisionReport
module J = Atlas.KeySchedule.ActiveClientJournal
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module H = TLS13.Crypto.Spec
module CP = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module CV = TLS13.Wire.Generated.CertificateVerify
module S = Atlas.KeySchedule.ActiveSigningSource

type outcome =
  | NoReport
  | Signature : p:N.point -> transcript:B.bytes -> cv:CV.certificateVerify -> outcome
  | Collision : x:CR.input -> y:CR.input -> outcome
  | Finished : transcript:B.bytes -> tag:H.digest32 -> outcome

let at_cut (h:CR.hash) (r:C.cut CS.connection_state) : GTot outcome =
  match r.intended,J.journal r.after with
  | Some p,Some (_,Some (_,m)) ->
    let hs = m.CS.model_handshake in
    (match CP.transcript_checkpoint_bytes Id.TH_before_CV hs,hs.hs_certificate_verify with
     | Some t,Some cv ->
       let sf = CP.transcript_checkpoint_bytes Id.TH_before_SF hs in
       (match CR.report h r.prior t sf with
        | Some (x,y) -> Collision x y
        | None -> match A.lookup (C.ledger r.prior) p t with
          | None -> Signature p t cv
          | Some _ -> (match sf,hs.hs_server_finished with
            | Some msg,Some tag -> Finished msg tag | _ -> NoReport))
     | _ -> NoReport)
  | _ -> NoReport

let justified (r:C.cut CS.connection_state) (o:outcome) =
  match o with
  | NoReport -> False
  | Collision x y -> x <> y /\ H.sha256 x == H.sha256 y
  | Signature p t cv -> exists cred xs. r.intended == Some p /\ p == cred.N.verification_point /\
    F.exact r.prior xs /\ E.evidence r xs cred t cv E.UnqueriedSignature
  | Finished msg tag -> exists cred xs t cv key. r.intended == Some (cred.N.verification_point <: N.point) /\
    F.exact r.prior xs /\ E.evidence r xs cred t cv (E.FreshFinished key msg tag)

private let finished (h:CR.hash) (r:C.cut CS.connection_state) (p:N.point) (i:nat) (m:CS.connection_model)
  (t:B.bytes) (cv:CV.certificateVerify) (msg:B.bytes) (tag:H.digest32)
  : Lemma (requires r.intended == Some p /\ E.model_at r t cv i m /\
      CP.transcript_checkpoint_bytes Id.TH_before_SF m.model_handshake == Some msg /\
      m.model_handshake.hs_server_finished == Some tag /\ CR.report h r.prior t (Some msg) == None /\
      Some? (A.lookup (C.ledger r.prior) p t))
    (ensures at_cut h r == Finished msg tag) =
  match A.lookup (C.ledger r.prior) p t with | None -> false_elim () | Some _ -> ()

let diagnose (h:CR.hash{CR.realizes h}) (r:C.cut CS.connection_state)
  (xs:list Atlas.KeySchedule.ActiveFinishedLedger.entry{F.exact r.prior xs})
  (cred:N.credential{r.intended == Some cred.verification_point}) (t:B.bytes) (cv:CV.certificateVerify)
  (why:E.reason{E.evidence r xs cred t cv why}) : Lemma (justified r (at_cut h r)) =
  eliminate exists i m. E.model_at r t cv i m /\ E.explains r xs cred.verification_point m t why with (
    let p:N.point = cred.verification_point in
    match CR.report h r.prior t (CP.transcript_checkpoint_bytes Id.TH_before_SF m.model_handshake) with
    | Some (_,_) -> ()
    | None -> match A.lookup (C.ledger r.prior) p t with
      | None ->
        introduce exists j v. E.model_at r t cv j v /\ E.explains r xs p v t E.UnqueriedSignature with i m and ();
        introduce exists c es. r.intended == Some p /\ p == c.N.verification_point /\ F.exact r.prior es /\
          E.evidence r es c t cv E.UnqueriedSignature with cred xs and ()
      | Some (sid,a) -> match why with
        | E.UnqueriedSignature -> false_elim ()
        | E.Collision x y -> CR.complete h r xs p m t x y; false_elim ()
        | E.FreshFinished key msg tag ->
          assert (F.accepted_mac m key msg tag);
          finished h r p i m t cv msg tag;
          introduce exists c es tr sigval k. r.intended == Some (c.N.verification_point <: N.point) /\ F.exact r.prior es /\
            E.evidence r es c tr sigval (E.FreshFinished k msg tag) with cred xs t cv key and ())

let report (#s:Type0) (p:s -> CS.connection_state) (h:CR.hash) (st:T.state s) : GTot outcome =
  match G.first_bad st.past with
  | None -> NoReport
  | Some (_,i) -> match C.first i st.past with
    | None -> NoReport
    | Some r -> at_cut h (P.cut p r)

let faithful (#s:Type0) (p:s -> CS.connection_state) (h:CR.hash) (st:T.state s) =
  let o = report p h st in
  R.first_failure p st /\ (T.bad st <==> not (NoReport? o)) /\
  (match G.first_bad st.past with | None -> o == NoReport | Some (_,i) ->
    (match C.first i st.past with | None -> False | Some r -> justified (P.cut p r) o))

let first (#s:Type0) (p:s -> CS.connection_state) (h:CR.hash{CR.realizes h})
  (st:T.state s{R.first_failure p st}) : Lemma (faithful p h st) =
  G.exact st.past;
  match G.first_bad st.past with
  | None -> ()
  | Some (_,i) -> match C.first i st.past with
    | None -> false_elim ()
    | Some r ->
      eliminate exists (cred:N.credential) xs t cv why. r.intended == Some (cred.verification_point <: N.point) /\
        F.exact (P.trace p r.prior) xs /\ E.evidence (P.cut p r) xs cred t cv why
      with (diagnose h (P.cut p r) xs cred t cv why;
        match at_cut h (P.cut p r) with | NoReport -> false_elim () | _ -> ())

// The receipt replay is ghost. This is an accounting distribution, not a
// public reduction with access to the experiment's private trace.
let rec observe (#a:Type0) (f:a -> GTot outcome) (d:D.dist a) : GTot (D.dist outcome) (decreases d) =
  match d with
  | D.Abort -> D.Abort
  | D.Return x -> D.Return (f x)
  | D.Choice l r -> D.Choice (observe f l) (observe f r)
  | D.Weighted w l r -> D.Weighted w (observe f l) (observe f r)

let cost (d:D.dist outcome) = D.probability d Signature? +. D.probability d Collision? +. D.probability d Finished?

private let score (o:outcome) = D.indicator Signature? o +. D.indicator Collision? o +. D.indicator Finished? o

private let sum (d:D.dist outcome) : Lemma (D.expect d score == cost d) =
  let pair o = D.indicator Signature? o +. D.indicator Collision? o in
  D.expect_add d (D.indicator Signature?) (D.indicator Collision?);
  D.expect_ext d pair (fun x -> D.indicator Signature? x +. D.indicator Collision? x);
  D.expect_add d pair (D.indicator Finished?);
  D.expect_ext d score (fun x -> pair x +. D.indicator Finished? x)

private let rec account (#a:Type0) (f:a -> GTot outcome) (bad:a -> bool) (d:D.dist a)
  : Lemma (requires D.supported d (fun x -> bad x <==> not (NoReport? (f x))))
    (ensures D.probability d bad == D.expect (observe f d) score) (decreases d) =
  match d with
  | D.Abort -> ()
  | D.Return x -> (match f x with | NoReport | Signature _ _ _ | Collision _ _ | Finished _ _ -> ())
  | D.Choice l r | D.Weighted _ l r -> account f bad l; account f bad r

let account_reports (#a:Type0) (f:a -> GTot outcome) (bad:a -> bool) (d:D.dist a)
  : Lemma (requires D.supported d (fun x -> bad x <==> not (NoReport? (f x))))
    (ensures D.probability d bad == cost (observe f d)) =
  account f bad d; sum (observe f d)

let authentication (#s:Type0) (p:s -> CS.connection_state) (h:CR.hash{CR.realizes h}) (b:N.limits)
  (v:N.kernel CS.connection_state{S.initializes v /\ Atlas.KeySchedule.ActiveServerProvisioning.initializes v /\
    Atlas.KeySchedule.ActiveClientProvisioning.trust v /\ (forall name. Atlas.KeySchedule.ActiveNativeOffer.invariant (v.init_client name))})
  (k:N.kernel s{P.setup p k v /\ P.implements k p (S.contract v) /\ P.implements k p Atlas.KeySchedule.ActiveClientSession.contract})
  (a:N.strategy)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures D.supported (T.experiment b k a) (faithful p h) /\
      N.auth_probability b k a == cost (observe (report p h) (T.experiment b k a))) =
  R.authentication p b v k a;
  let d = T.experiment b k a in
  let one (st:T.state s) : Lemma (R.first_failure p st ==> faithful p h st) =
    if R.first_failure p st then first p h st in
  FStar.Classical.forall_intro one;
  D.supported_mono d (R.first_failure p) (faithful p h);
  T.authentication b k a;
  D.supported_mono d (faithful p h) (fun st -> T.bad st <==> not (NoReport? (report p h st)));
  account_reports (report p h) T.bad d

let ready (#s:Type0) (p:s -> CS.connection_state) (z:N.setup s) =
  let (|_,k|) = z in
  exists (v:N.kernel CS.connection_state). S.initializes v /\ Atlas.KeySchedule.ActiveServerProvisioning.initializes v /\
    Atlas.KeySchedule.ActiveClientProvisioning.trust v /\ (forall name. Atlas.KeySchedule.ActiveNativeOffer.invariant (v.init_client name)) /\
    P.setup p k v /\ P.implements k p (S.contract v) /\ P.implements k p Atlas.KeySchedule.ActiveClientSession.contract

private let traces (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) : D.dist (T.state s) =
  T.experiment b k a.act

let trace_at (#s #t:Type0) (b:N.limits) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (z:N.setup s) =
  let (|pub,k|) = z in D.bind coins (fun rho -> traces b k (f pub rho))

let trace_at_eq (#s #t:Type0) (b:N.limits) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (pub:N.public_setup) (k:N.kernel s{pub.certificates == N.public_directory k.credentials})
  : Lemma (trace_at b coins f (|pub,k|) == D.bind coins (fun rho -> T.experiment b k (f pub rho).act)) =
  assert (trace_at b coins f (|pub,k|) == D.bind coins (fun rho -> T.experiment b k (f pub rho).act))
    by (FStar.Tactics.trefl ())

private let auth (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) =
  D.bind (N.real b k a.act) (fun w -> D.Return w.bad)

private let auth_at (#s #t:Type0) (b:N.limits) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (z:N.setup s) =
  let (|pub,k|) = z in D.bind coins (fun rho -> auth b k (f pub rho))

let yes (x:bool) = x
private let aligned (#s:Type0) (p:s -> CS.connection_state) (h:CR.hash) (d:D.dist bool) (ts:D.dist (T.state s)) =
  D.probability d yes == D.probability ts T.bad /\ D.supported ts (faithful p h)

private let rec mix (#s #t:Type0) (p:s -> CS.connection_state) (h:CR.hash) (d:D.dist t)
  (a:t -> D.dist bool) (ts:t -> D.dist (T.state s))
  : Lemma (requires D.supported d (fun x -> aligned p h (a x) (ts x)))
    (ensures aligned p h (D.bind d a) (D.bind d ts)) (decreases d) =
  match d with
  | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> mix p h l a ts; mix p h r a ts

let sampled (#s #t:Type0) (p:s -> CS.connection_state) (h:CR.hash{CR.realizes h}) (b:N.limits)
  (setup:N.law (N.setup s){D.supported setup (ready p)}) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures (let d = D.bind setup (trace_at b coins f) in
      D.supported d (faithful p h) /\
      D.probability (N.experiments b setup coins f N.Authentication) yes == cost (observe (report p h) d))) =
  let one (z:N.setup s) : Lemma (ready p z ==> aligned p h (auth_at b coins f z) (trace_at b coins f z)) =
    let (|pub,k|) = z in
    if ready p z then (
      eliminate exists (v:N.kernel CS.connection_state). S.initializes v /\ Atlas.KeySchedule.ActiveServerProvisioning.initializes v /\
        Atlas.KeySchedule.ActiveClientProvisioning.trust v /\ (forall name. Atlas.KeySchedule.ActiveNativeOffer.invariant (v.init_client name)) /\
        P.setup p k v /\ P.implements k p (S.contract v) /\ P.implements k p Atlas.KeySchedule.ActiveClientSession.contract with (
        assert (auth_at b coins f (|pub,k|) == D.bind coins (fun rho -> auth b k (f pub rho))) by (FStar.Tactics.trefl ());
        assert (trace_at b coins f (|pub,k|) == D.bind coins (fun rho -> traces b k (f pub rho))) by (FStar.Tactics.trefl ());
        let each (rho:t) : Lemma (aligned p h (auth b k (f pub rho)) (traces b k (f pub rho))) =
          authentication p h b v k (f pub rho).act;
          T.authentication b k (f pub rho).act;
          D.expect_map_as (N.real b k (f pub rho).act) (fun w -> w.N.bad) (D.indicator yes)
            (D.indicator (fun w -> w.N.bad)) in
        FStar.Classical.forall_intro each;
        D.supported_all coins (fun rho -> aligned p h (auth b k (f pub rho)) (traces b k (f pub rho)));
        mix p h coins (fun rho -> auth b k (f pub rho)) (fun rho -> traces b k (f pub rho)))) in
  FStar.Classical.forall_intro one;
  D.supported_mono setup (ready p) (fun z -> aligned p h (auth_at b coins f z) (trace_at b coins f z));
  mix p h setup (auth_at b coins f) (trace_at b coins f);
  assert (D.bind setup (auth_at b coins f) == N.experiments b setup coins f N.Authentication) by (FStar.Tactics.trefl ());
  let d = D.bind setup (trace_at b coins f) in
  D.supported_mono d (faithful p h) (fun st -> T.bad st <==> not (NoReport? (report p h st)));
  account (report p h) T.bad d;
  sum (observe (report p h) d)
