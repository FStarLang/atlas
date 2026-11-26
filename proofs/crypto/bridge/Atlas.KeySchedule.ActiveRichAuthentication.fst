module Atlas.KeySchedule.ActiveRichAuthentication

module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module C = Atlas.KeySchedule.ActiveCut
module P = Atlas.KeySchedule.ActiveTraceProjection
module D = SSProve.Distribution
module CS = TLS13.Spec.StateMachine
module Client = Atlas.KeySchedule.ActiveClientSession
module Offer = Atlas.KeySchedule.ActiveNativeOffer
module CP = Atlas.KeySchedule.ActiveClientProvisioning
module Server = Atlas.KeySchedule.ActiveServerProvisioning
module S = Atlas.KeySchedule.ActiveSigningSource
module F = Atlas.KeySchedule.ActiveFinishedCut
module Fail = Atlas.KeySchedule.ActiveAuthFailure
module Branch = Atlas.KeySchedule.ActiveAuthBranches
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Start = Atlas.KeySchedule.ActiveSessionStart
module ID = FStar.IndefiniteDescription
module Guess = Atlas.KeySchedule.ActiveCutGuess
module L = FStar.List.Tot

let sampled (#s:Type0) (p:s -> CS.connection_state) (b:N.limits)
  (v:N.kernel CS.connection_state{S.initializes v /\ Server.initializes v /\ CP.trust v /\
    (forall name. Offer.invariant (v.init_client name))})
  (k:N.kernel s{P.setup p k v /\ P.implements k p (S.contract v) /\ P.implements k p Client.contract}) (a:N.strategy)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures D.supported (T.experiment b k a) (fun st -> S.classified (P.state p st))) =
  let clients (st:T.state s) = let ts = P.trace p st.past in
    P.steps Client.contract ts /\ Chain.chain ts /\ Start.firsts v ts in
  let servers (st:T.state s) = let ts = P.trace p st.past in F.native ts /\
    (forall i (r:C.cut s) (pt:N.point). C.first i st.past == Some r ==> Branch.sources ts (P.cut p r) pt) in
  P.provisioned p Client.contract b k v a; S.projected_sources p b v k a;
  let d = T.experiment b k a in D.supported_conj d clients servers;
  let one (st:T.state s) : Lemma (clients st /\ servers st ==> S.classified (P.state p st)) =
    if clients st /\ servers st then (
      let view = P.state p st in let ts = view.past in CP.trace_steps v ts;
      let each (i:N.sid) (r:C.cut CS.connection_state) : Lemma
        (C.first i ts == Some r /\ C.violation r ==>
          (exists (cred:N.credential) xs t cv why. r.intended == Some (cred.verification_point <: N.point) /\
            F.exact r.prior xs /\ Fail.evidence r xs cred t cv why)) =
        if C.first i ts == Some r /\ C.violation r then (
          Client.first_steps v i ts; Server.prefix i ts r; assert (CP.receipt v ts i);
          match r.intended with
          | None -> false_elim ()
          | Some pt ->
            P.first p i st.past;
            (match C.first i st.past with
             | None -> false_elim ()
             | Some old -> eliminate forall j (x:C.cut s) (point:N.point). C.first j st.past == Some x ==>
                 Branch.sources ts (P.cut p x) point with i old pt);
            CP.authorized v r pt;
            let cred = ID.indefinite_description_ghost N.credential (fun c -> r.intended == Some c.verification_point /\
              Atlas.KeySchedule.ActiveClient.binds_name r.after.cs_model.model_config c.identity) in
            let xs = F.ledger r.prior in let (| t,cv,why |) = Fail.explain_cut view i r cred xs in
            introduce exists (c:N.credential) es msg sigval w. r.intended == Some (c.verification_point <: N.point) /\
              F.exact r.prior es /\ Fail.evidence r es c msg sigval w with cred xs t cv why and ()) in
      FStar.Classical.forall_intro_2 each) in
  FStar.Classical.forall_intro one;
  D.supported_mono d (fun st -> clients st /\ servers st) (fun st -> S.classified (P.state p st))

let first_failure (#s:Type0) (p:s -> CS.connection_state) (st:T.state s) : prop =
  match Guess.first_bad st.past with
  | None -> st.world.bad == false
  | Some (pos,i) -> st.world.bad /\ (match C.first i st.past with
    | None -> False
    | Some r -> pos == L.length r.prior /\ C.violation r /\
      (exists (cred:N.credential) xs t cv why. r.intended == Some cred.verification_point /\
        F.exact (P.trace p r.prior) xs /\ Fail.evidence (P.cut p r) xs cred t cv why))

let authentication (#s:Type0) (p:s -> CS.connection_state) (b:N.limits)
  (v:N.kernel CS.connection_state{S.initializes v /\ Server.initializes v /\ CP.trust v /\
    (forall name. Offer.invariant (v.init_client name))})
  (k:N.kernel s{P.setup p k v /\ P.implements k p (S.contract v) /\ P.implements k p Client.contract}) (a:N.strategy)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures D.supported (T.experiment b k a) (first_failure p) /\
      N.auth_probability b k a == D.probability (T.experiment b k a) (fun st -> Some? (Guess.first_bad st.T.past))) =
  let d = T.experiment b k a in
  sampled p b v k a;
  let one (st:T.state s) : Lemma (S.classified (P.state p st) ==> first_failure p st) =
    if S.classified (P.state p st) then (
      C.alarm_exact st.past; Guess.exact st.past;
      match Guess.first_bad st.past with | None -> () | Some (_,i) ->
        P.first p i st.past;
        match C.first i st.past with | None -> false_elim () | Some r ->
          P.violation p r;
          let view = P.state p st in
          eliminate forall j (x:C.cut CS.connection_state). C.first j view.past == Some x /\ C.violation x ==>
            (exists (cred:N.credential) xs t cv why. x.intended == Some (cred.verification_point <: N.point) /\
              F.exact x.prior xs /\ Fail.evidence x xs cred t cv why) with i (P.cut p r)) in
  FStar.Classical.forall_intro one;
  D.supported_mono d (fun st -> S.classified (P.state p st)) (first_failure p);
  T.authentication b k a;
  let tests (st:T.state s) : Lemma (D.indicator (T.bad #s) st ==
    D.indicator (fun (u:T.state s) -> Some? (Guess.first_bad u.past)) st) = Guess.exact st.past in
  FStar.Classical.forall_intro tests;
  D.expect_ext d (D.indicator (T.bad #s)) (D.indicator (fun (st:T.state s) -> Some? (Guess.first_bad st.past)))
