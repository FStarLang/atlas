module Atlas.KeySchedule.ActiveClientProvisioning

module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveCut
module T = Atlas.KeySchedule.ActiveChronology
module Session = Atlas.KeySchedule.ActiveClientSession
module Start = Atlas.KeySchedule.ActiveSessionStart
module Chain = Atlas.KeySchedule.ActiveSessionChain
module J = Atlas.KeySchedule.ActiveClientJournal
module Q = Atlas.KeySchedule.ActiveClientQuantum
module A = Atlas.KeySchedule.ActiveClient
module CS = TLS13.Spec.StateMachine
module H = TLS13.Impl.Client.HandshakeTrace
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module Drain = TLS13.Impl.Client.Drain
module B = TLS13.Bytes
module D = SSProve.Distribution
module BS = Common.BufferedStream

let config (s:H.step{H.valid s}) : Lemma
  (s.after.cs_model.model_config == s.before.cs_model.model_config) =
  match s.action with
  | H.Local res net app -> if res.ready_local_processed then (
    eliminate exists payload. CT.local_event_end_to_end_correct s.before s.after res.ready_local_resp
      res.ready_local_action.next_local_kind payload net app with
      (DS.lemma_ready_local_action_result_preserves_config s.before s.after res payload net app))
  | H.Drained -> Drain.lemma_drained_facts s.before s.after
  | H.Network oldnet net oldapp app res ->
    match res.completed_drive_outcome with
    | BS.DriveYield x _ _ _ | BS.DriveReject x _ _ ->
      let r = x.DS.buffered_network_read in
      Drain.lemma_drained_network_preserves_config s.before s.after r.network_read_buffer_resp
        (Ghost.reveal r.network_read_prefix) oldnet net oldapp app
    | BS.DriveExhausted -> ()
    | _ -> false_elim ()

private let preserves (st:CS.connection_state) (#n #cap:nat) (q:N.quantum CS.connection_state N.Client n cap)
  : Lemma (requires Session.action st q)
    (ensures q.local'.cs_model.model_config == st.cs_model.model_config) =
  if q.local' <> st then (
    eliminate exists (s:H.step). H.valid s /\ J.exact s.before /\ J.exact s.after /\
      s.before == st /\ s.after == q.local' /\ Q.new_milestones s == q.milestones with (config s))

let origin (k:N.kernel CS.connection_state) (p:N.point) (cfg:CS.connection_config) =
  exists name cred. N.lookup name k.credentials == Some cred /\ cred.N.verification_point == p /\
    (k.init_client name).cs_model.model_config == cfg

private let latest (k:N.kernel CS.connection_state) (ts:list (C.tick CS.connection_state)) (id:N.sid) =
  match Chain.last id ts with
  | Some (N.Client,Some p,st,_) -> origin k p st.cs_model.model_config
  | _ -> True

let receipt (k:N.kernel CS.connection_state) (ts:list (C.tick CS.connection_state)) (id:N.sid) =
  match C.first id ts with
  | Some r -> (match r.intended with | Some p -> origin k p r.after.cs_model.model_config | None -> True)
  | None -> True

private let retain (k:N.kernel CS.connection_state) (h:C.tick CS.connection_state)
  (prior:list (C.tick CS.connection_state)) (i:N.sid)
  : Lemma (requires latest k (h::prior) i /\ receipt k prior i)
    (ensures receipt k (h::prior) i) =
  match C.first i prior with
  | Some r -> assert (C.first i (h::prior) == Some r)
  | None ->
    assert (C.first i (h::prior) == C.here i h prior);
    match h with
    | C.Quiet _ -> ()
    | C.Ran j c _ _ _ q ->
      if i = j then match c.side with
        | N.Server -> ()
        | N.Client -> match C.accepts q.milestones with
          | None -> ()
          | Some (_,_) -> (match c.intended with | None | Some _ -> ())

let rec trace_steps (k:N.kernel CS.connection_state) (ts:list (C.tick CS.connection_state))
  : Lemma (requires Atlas.KeySchedule.ActiveTraceProjection.steps Session.contract ts /\ Chain.chain ts /\ Start.firsts k ts)
    (ensures forall id. latest k ts id /\ receipt k ts id) (decreases ts) =
  match ts with
  | [] -> ()
  | h::prior ->
    (match h with | C.Ran _ _ _ _ _ _ | C.Quiet _ -> ());
    trace_steps k prior;
    let advance (i:N.sid) : Lemma (latest k ts i) =
      assert (latest k prior i /\ receipt k prior i);
      match h with
      | C.Quiet _ -> ()
      | C.Ran j cell input cap fuel q ->
        if i = j then (
          match cell.side,cell.intended with
          | N.Client,Some p ->
            (match Chain.last i prior with
             | None -> eliminate exists name. Start.from k cell name with (
               match N.lookup name k.credentials with | None -> false_elim ()
               | Some credential ->
                 introduce exists nm cr. N.lookup nm k.credentials == Some cr /\ cr.N.verification_point == p /\
                   (k.init_client nm).cs_model.model_config == cell.local.cs_model.model_config
                 with name credential and ())
             | Some (_,_,_,_) -> ());
            preserves cell.local q
          | N.Client,None | N.Server,_ -> ()) in
    let one (i:N.sid) : Lemma (latest k ts i /\ receipt k ts i) =
      advance i; assert (receipt k prior i); retain k h prior i in
    FStar.Classical.forall_intro one

let trace (k:N.kernel CS.connection_state{Session.native k}) (ts:list (C.tick CS.connection_state))
  : Lemma (requires C.valid k ts /\ Chain.chain ts /\ Start.firsts k ts)
    (ensures forall id. latest k ts id /\ receipt k ts id) =
  Session.ordinary k ts; trace_steps k ts

let trust (k:N.kernel CS.connection_state) =
  forall name cred. N.lookup name k.credentials == Some cred ==>
    A.binds_name (k.init_client name).cs_model.model_config cred.N.identity

let authorized (k:N.kernel CS.connection_state{trust k}) (r:C.cut CS.connection_state)
  (p:N.point{r.intended == Some p /\ origin k p r.after.cs_model.model_config})
  : Lemma (exists (cred:N.credential). r.intended == Some cred.verification_point /\
    A.binds_name r.after.cs_model.model_config cred.identity) =
  eliminate exists name cred. N.lookup name k.credentials == Some cred /\ cred.N.verification_point == p /\
    (k.init_client name).cs_model.model_config == r.after.cs_model.model_config with (
    eliminate forall name cred. N.lookup name k.credentials == Some cred ==>
      A.binds_name (k.init_client name).cs_model.model_config cred.N.identity with name cred;
    introduce exists (c:N.credential). r.intended == Some c.verification_point /\
      A.binds_name r.after.cs_model.model_config c.identity with cred and ())

module Server = Atlas.KeySchedule.ActiveServerProvisioning
module Branch = Atlas.KeySchedule.ActiveAuthBranches
module F = Atlas.KeySchedule.ActiveFinishedCut
module Fail = Atlas.KeySchedule.ActiveAuthFailure

let classified (st:T.state CS.connection_state) =
  Server.steps st.past ==> (forall i (r:C.cut CS.connection_state) p.
    C.first i st.past == Some r /\ C.violation r /\ r.intended == Some p /\ Branch.sources st.past r p ==>
    (exists (cred:N.credential) xs t cv why. cred.verification_point == p /\ F.exact r.prior xs /\
      Fail.evidence r xs cred t cv why))

let sampled (b:N.limits) (k:N.kernel CS.connection_state{Session.native k /\ trust k /\ Server.initializes k})
  (a:N.strategy) : Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures D.supported (T.experiment b k a) classified) =
  let d = T.experiment b k a in
  Server.sampled b k a;
  D.supported_conj d (T.invariant k) Server.classified;
  let both (st:T.state CS.connection_state) = T.invariant k st /\ Server.classified st in
  let one (st:T.state CS.connection_state) : Lemma (both st ==> classified st) =
    if both st /\ Server.steps st.past then (
      trace k st.past;
      let each (i:N.sid) (r:C.cut CS.connection_state) (p:N.point) : Lemma
        (C.first i st.past == Some r /\ C.violation r /\ r.intended == Some p /\ Branch.sources st.past r p ==>
         (exists (cred:N.credential) xs t cv why. cred.verification_point == p /\ F.exact r.prior xs /\
           Fail.evidence r xs cred t cv why)) =
        if C.first i st.past == Some r /\ C.violation r /\ r.intended == Some p /\ Branch.sources st.past r p then (
          assert (receipt k st.past i); authorized k r p;
          eliminate exists (cred:N.credential). r.intended == Some cred.verification_point /\
            A.binds_name r.after.cs_model.model_config cred.identity with (
            assert (exists xs t cv why. F.exact r.prior xs /\ Fail.evidence r xs cred t cv why);
            eliminate exists xs t cv why. F.exact r.prior xs /\ Fail.evidence r xs cred t cv why with (
              introduce exists (c:N.credential) es msg sigval w. c.verification_point == p /\ F.exact r.prior es /\
                Fail.evidence r es c msg sigval w with cred xs t cv why and ()))) in
      FStar.Classical.forall_intro_3 each) in
  FStar.Classical.forall_intro one;
  D.supported_mono d both classified
