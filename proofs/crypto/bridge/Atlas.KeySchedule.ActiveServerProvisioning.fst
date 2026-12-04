module Atlas.KeySchedule.ActiveServerProvisioning

module N = Atlas.KeySchedule.ActiveHandshake
module F = Atlas.KeySchedule.ActiveFinishedCut
module C = Atlas.KeySchedule.ActiveCut
module CS = TLS13.Spec.StateMachine
module Start = Atlas.KeySchedule.ActiveSessionStart
module Chain = Atlas.KeySchedule.ActiveSessionChain
module A = Atlas.KeySchedule.ActiveAuthBranches
module H = TLS13.Impl.Server.HandshakeTrace
module Chron = Atlas.KeySchedule.ActiveChronology
module Fail = Atlas.KeySchedule.ActiveAuthFailure
module Client = Atlas.KeySchedule.ActiveClientSession
module Trust = Atlas.KeySchedule.ActiveClient
module D = SSProve.Distribution

let initializes (k:N.kernel CS.connection_state) =
  forall name cred. N.lookup name k.credentials == Some cred ==>
    F.provisioned (k.init_server name cred) cred.N.verification_point

let rec steps (ts:list F.tick) : GTot prop =
  match ts with
  | [] -> True
  | C.Quiet _::prior -> steps prior
  | t::prior -> steps prior /\ (match t with
    | C.Ran _ cell _ _ _ q -> cell.side == N.Server ==> Atlas.KeySchedule.ActiveSessionFlight.idle t \/
      (exists (src:A.source) (s:H.step). F.native_step t src s /\
        (q.outcome == N.Running ==> s.after.cs_model.model_config == s.before.cs_model.model_config))
    | _ -> True)

private let stable (i:N.sid) (ts:list F.tick) =
  match Chain.last i ts with
  | Some (N.Server,Some point,local,true) -> F.provisioned local point
  | Some (N.Server,None,_,true) -> False
  | _ -> True

// Only running drives can be resumed; a terminal transition need not
// preserve its certificate to account for its final local Finished call.
let rec derive (k:N.kernel CS.connection_state{initializes k}) (ts:list F.tick)
  : Lemma (requires Start.firsts k ts /\ Chain.chain ts /\ steps ts)
    (ensures F.native ts /\ (forall i. stable i ts)) (decreases ts) =
  match ts with
  | [] -> ()
  | t::prior ->
    (match t with | C.Ran _ _ _ _ _ _ | C.Quiet _ -> derive k prior);
    match t with
    | C.Quiet _ -> ()
    | C.Ran j cell _ _ _ q ->
      (match cell.side with
       | N.Client -> ()
       | N.Server ->
         if FStar.IndefiniteDescription.strong_excluded_middle (Atlas.KeySchedule.ActiveSessionFlight.idle t) then (
           match Chain.last j prior with
           | None -> eliminate exists name. Start.from k cell name with
               (match N.lookup name k.credentials with
                | Some cred -> eliminate forall name cred. N.lookup name k.credentials == Some cred ==>
                    F.provisioned (k.init_server name cred) cred.N.verification_point with name cred
                | None -> false_elim ())
           | Some (_,_,_,_) -> assert (stable j prior))
         else
         eliminate exists (src:A.source) (s:H.step). F.native_step t src s /\
           (q.outcome == N.Running ==> s.after.cs_model.model_config == s.before.cs_model.model_config)
         with (
           (match Chain.last j prior with
            | None -> eliminate exists name. Start.from k cell name with
                (match N.lookup name k.credentials with
                 | Some cred -> eliminate forall name cred. N.lookup name k.credentials == Some cred ==>
                     F.provisioned (k.init_server name cred) cred.N.verification_point with name cred
                 | None -> false_elim ())
            | Some (_,_,_,_) -> assert (stable j prior));
           assert (F.provisioned s.before src.cred.verification_point);
           introduce exists src' s'. F.witnesses t src' s' with src s and ();
           if q.outcome = N.Running then assert (stable j ts)));
      let one (i:N.sid) : Lemma (stable i ts) = if i <> j then assert (stable i prior) in
      FStar.Classical.forall_intro one

let resumed (k:N.kernel CS.connection_state{initializes k}) (ts:list F.tick) (i:N.sid)
  (pt:option N.point) (st:CS.connection_state) :
  Lemma (requires Start.firsts k ts /\ Chain.chain ts /\ steps ts /\ Chain.last i ts == Some (N.Server,pt,st,true))
    (ensures Some? pt /\ F.provisioned st (Some?.v pt)) =
  derive k ts; assert (stable i ts); match pt with | Some _ -> () | None -> false_elim ()

let rec prefix (i:N.sid) (ts:list F.tick{F.native ts}) (r:C.cut CS.connection_state)
  : Lemma (requires C.first i ts == Some r) (ensures F.native r.prior) (decreases ts) =
  match ts with
  | [] -> false_elim ()
  | t::prior ->
    (match t with | C.Quiet _ -> () | C.Ran _ cell _ _ _ _ -> (match cell.side with | N.Client | N.Server -> ()));
    if Some? (C.first i prior) then prefix i prior r else
    match t with
    | C.Quiet _ -> false_elim ()
    | C.Ran _ cell _ _ _ q -> match cell.side with
      | N.Server -> false_elim ()
      | N.Client -> match C.accepts q.milestones with | Some (_,_) -> () | None -> false_elim ()

let classified (st:Chron.state CS.connection_state) =
  steps st.past ==> (forall i (r:C.cut CS.connection_state) (cred:N.credential).
    C.first i st.past == Some r /\ C.violation r /\ r.intended == Some cred.verification_point /\
    Trust.binds_name r.after.cs_model.model_config cred.identity /\ A.sources st.past r cred.verification_point ==>
    (exists xs t cv why. F.exact r.prior xs /\ Fail.evidence r xs cred t cv why))

let sampled (limits:N.limits) (k:N.kernel CS.connection_state{initializes k /\ Client.native k}) (a:N.strategy)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures D.supported (Chron.experiment limits k a) classified) =
  let one (st:Chron.state CS.connection_state) : Lemma (Chron.invariant k st ==> classified st) =
    if Chron.invariant k st /\ steps st.past then (
      derive k st.past;
      let each (i:N.sid) (r:C.cut CS.connection_state) (cred:N.credential) : Lemma
        (C.first i st.past == Some r /\ C.violation r /\ r.intended == Some cred.verification_point /\
         Trust.binds_name r.after.cs_model.model_config cred.identity /\ A.sources st.past r cred.verification_point ==>
         (exists xs t cv why. F.exact r.prior xs /\ Fail.evidence r xs cred t cv why)) =
        if C.first i st.past == Some r /\ C.violation r /\ r.intended == Some cred.verification_point /\
           Trust.binds_name r.after.cs_model.model_config cred.identity /\ A.sources st.past r cred.verification_point
        then (
          prefix i st.past r;
          let xs = F.ledger r.prior in
          let (| t,cv,why |) = Fail.explain st k i r cred xs in
          introduce exists es b v w. F.exact r.prior es /\ Fail.evidence r es cred b v w with xs t cv why and ()) in
      FStar.Classical.forall_intro_3 each) in
  FStar.Classical.forall_intro one;
  D.supported_mono (Chron.experiment limits k a) (Chron.invariant k) classified
