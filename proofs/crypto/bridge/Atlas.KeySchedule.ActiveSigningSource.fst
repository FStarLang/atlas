module Atlas.KeySchedule.ActiveSigningSource

module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveCut
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Start = Atlas.KeySchedule.ActiveSessionStart
module T = Atlas.KeySchedule.ActiveChronology
module F = Atlas.KeySchedule.ActiveFinishedCut
module A = Atlas.KeySchedule.ActiveAuthBranches
module Flight = Atlas.KeySchedule.ActiveSessionFlight
module J = Atlas.KeySchedule.ActiveServerJournal
module S = Atlas.KeySchedule.ActiveServerMilestone
module Server = Atlas.KeySchedule.ActiveServerProvisioning
module CP = Atlas.KeySchedule.ActiveClientProvisioning
module Client = Atlas.KeySchedule.ActiveClientSession
module Fail = Atlas.KeySchedule.ActiveAuthFailure
module CS = TLS13.Spec.StateMachine
module H = TLS13.Impl.Server.HandshakeTrace
module D = SSProve.Distribution
module B = TLS13.Bytes
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module P = Atlas.KeySchedule.ActiveTraceProjection

let installed (k:N.kernel CS.connection_state) (src:A.source) =
  exists name. N.lookup name k.credentials == Some src.cred /\
    k.init_server name src.cred == CS.initial src.cfg

let initializer (k:N.kernel CS.connection_state) (name:TLS13.Types.hostname) (cred:N.credential) =
  N.lookup name k.credentials == Some cred ==>
    (exists (src:A.source). src.cred == cred /\ k.init_server name cred == CS.initial src.cfg)

let initializes (k:N.kernel CS.connection_state) = forall name cred. initializer k name cred

let directory_setup (k:N.kernel CS.connection_state)
  (cfg:TLS13.Types.hostname -> N.credential -> CS.connection_config) =
  forall name cred. N.lookup name k.credentials == Some cred ==>
    k.init_server name cred == CS.initial (cfg name cred) /\
    (match (cfg name cred).CS.config_server with
     | Some server -> server.server_certificate_chain == cred.N.identity | None -> False)

let provision (k:N.kernel CS.connection_state) (cfg:TLS13.Types.hostname -> N.credential -> CS.connection_config)
  : Lemma (requires directory_setup k cfg) (ensures initializes k /\ Server.initializes k) =
  let one (name:TLS13.Types.hostname) (cred:N.credential) : Lemma
    (initializer k name cred /\ (N.lookup name k.credentials == Some cred ==>
      F.provisioned (k.init_server name cred) cred.verification_point)) =
    if N.lookup name k.credentials == Some cred then (
      TLS13.Crypto.Spec.lemma_credential_signature_scheme_def cred.identity;
      let signer = Atlas.KeySchedule.Signing.concrete cred.identity cred.scalar in
      let src:A.source = {cred=cred;signer=signer;cfg=cfg name cred} in
      introduce exists (v:A.source). v.cred == cred /\ k.init_server name cred == CS.initial v.cfg with src and ();
      match (cfg name cred).config_server with | Some _ -> () | None -> false_elim ()) in
  FStar.Classical.forall_intro_2 one

let stepped (src:A.source) (st:CS.connection_state) (#n #cap:nat)
  (q:N.quantum CS.connection_state N.Server n cap) =
  exists (s:H.step). H.valid src.cred.identity src.cred.scalar s /\
    s.before == st /\ s.after == q.local' /\
    J.signing_attempts (J.quantum src.cred src.signer s) == q.attempts /\
    S.milestones src.cred src.signer s == q.milestones /\
    (q.outcome == N.Running ==> H.continuing s.action /\ H.write_complete s.action /\
      s.after.cs_model.model_config == src.cfg)

// One native step, or none (HandshakeTrace.Output.execution allows an empty
// run). A stutter keeps the state and produces no attempt or milestone.
let acts (src:A.source) (st:CS.connection_state) (#n #cap:nat)
  (q:N.quantum CS.connection_state N.Server n cap) =
  stepped src st q \/ Flight.idle_quantum st q

let endpoint (k:N.kernel CS.connection_state) =
  forall src st hist input cap fuel. installed k src /\ st.CS.cs_model.model_config == src.A.cfg ==>
    D.supported (k.drive N.Server st hist input cap fuel) (acts src st)

private let born (k:N.kernel CS.connection_state{initializes k}) (c:N.cell CS.connection_state)
  : Lemma (requires Start.initial k c /\ c.side == N.Server)
    (ensures exists (src:A.source). installed k src /\ c.intended == Some src.cred.verification_point /\
      c.local == CS.initial src.cfg) =
  eliminate exists name. Start.from k c name with (
    match N.lookup name k.credentials with
    | None -> false_elim ()
    | Some cred ->
      eliminate forall nm cr. initializer k nm cr with name cred;
      eliminate exists (src:A.source). src.cred == cred /\ k.init_server name cred == CS.initial src.cfg with (
        introduce exists nm. N.lookup nm k.credentials == Some src.cred /\
          k.init_server nm src.cred == CS.initial src.cfg with name and ();
        introduce exists (v:A.source). installed k v /\ c.intended == Some v.cred.verification_point /\
          c.local == CS.initial v.cfg with src and ()))

let projection (sid:N.sid) (ts:list F.tick) (src:A.source) =
  Flight.projects sid src.cred src.signer (CS.initial src.cfg) ts

private let slot (k:N.kernel CS.connection_state) (sid:N.sid) (ts:list F.tick) =
  match Chain.last sid ts with
  | Some (N.Server,pt,st,live) ->
    exists (src:A.source). installed k src /\ pt == Some src.cred.verification_point /\
      (live ==> st.cs_model.model_config == src.cfg) /\ projection sid ts src
  | _ -> True

private let rec absent (sid:N.sid) (ts:list F.tick) (src:A.source)
  : Lemma (requires None? (Chain.last sid ts)) (ensures projection sid ts src) (decreases ts) =
  match ts with
  | [] -> ()
  | C.Quiet _::tl | C.Ran _ _ _ _ _ _::tl -> absent sid tl src

let contract (k:N.kernel CS.connection_state) : P.contract CS.connection_state =
  fun r st _ input cap fuel q -> match r with
  | N.Client -> True
  // The game drives only with positive work (`N.follow`), so nothing is asked at fuel 0.
  | N.Server -> fuel > 0 ==> (forall src. installed k src /\ st.cs_model.model_config == src.A.cfg ==> acts src st q)

// Every recorded drive ran with positive work, as in every valid trace.
let rec positive (#s:Type0) (ts:list (C.tick s)) : prop =
  match ts with
  | [] -> True
  | C.Quiet _::tl -> positive tl
  | C.Ran _ _ _ _ fuel _::tl -> fuel > 0 /\ positive tl

let rec valid_positive (#s:Type0) (k:N.kernel s) (ts:list (C.tick s))
  : Lemma (requires C.valid k ts) (ensures positive ts) (decreases ts) =
  match ts with
  | [] -> ()
  | C.Quiet _::tl | C.Ran _ _ _ _ _ _::tl -> valid_positive k tl

let rec trace_positive (#a #b:Type0) (p:a -> b) (ts:list (C.tick a))
  : Lemma (requires positive ts) (ensures positive (P.trace p ts)) (decreases ts) =
  match ts with
  | [] -> ()
  | C.Quiet _::tl | C.Ran _ _ _ _ _ _::tl -> trace_positive p tl

private let advance (k:N.kernel CS.connection_state) (prior:list F.tick) (i:N.sid)
  (c:N.cell CS.connection_state{c.side == N.Server}) (input:B.bytes) (cap fuel:nat)
  (q:N.quantum CS.connection_state c.side (B.length input) cap) (src:A.source)
  : Lemma (requires installed k src /\ projection i prior src /\ c.intended == Some src.cred.verification_point /\
      (None? (Chain.last i prior) ==> c.local == CS.initial src.cfg) /\ c.local.cs_model.model_config == src.cfg /\
      acts src c.local q)
    (ensures (let h = C.Ran i c input cap fuel q in slot k i (h::prior) /\ (Flight.idle h \/
      (exists (v:A.source) (s:H.step). F.native_step h v s /\
        (q.outcome == N.Running ==> s.after.cs_model.model_config == s.before.cs_model.model_config))))) =
  let h = C.Ran i c input cap fuel q in
  if FStar.IndefiniteDescription.strong_excluded_middle (Flight.idle_quantum c.local q) then (
    assert (projection i (h::prior) src);
    introduce exists (v:A.source). installed k v /\ c.intended == Some v.cred.verification_point /\
      ((q.outcome = N.Running) ==> q.local'.cs_model.model_config == v.cfg) /\ projection i (h::prior) v with src and ())
  else
  eliminate exists (s:H.step). H.valid src.cred.identity src.cred.scalar s /\ s.before == c.local /\ s.after == q.local' /\
    J.signing_attempts (J.quantum src.cred src.signer s) == q.attempts /\ S.milestones src.cred src.signer s == q.milestones /\
    (q.outcome == N.Running ==> H.continuing s.action /\ H.write_complete s.action /\ s.after.cs_model.model_config == src.cfg)
  with (
    introduce exists (v:H.step). H.valid src.cred.identity src.cred.scalar v /\ v.before == c.local /\ v.after == q.local' /\
      J.signing_attempts (J.quantum src.cred src.signer v) == q.attempts /\
      (q.outcome == N.Running ==> H.continuing v.action /\ H.write_complete v.action) with s and ();
    assert (projection i (h::prior) src);
    introduce exists (v:A.source). installed k v /\ c.intended == Some v.cred.verification_point /\
      ((q.outcome = N.Running) ==> q.local'.cs_model.model_config == v.cfg) /\ projection i (h::prior) v with src and ();
    introduce exists (v:A.source) (a:H.step). F.native_step h v a /\
      (q.outcome == N.Running ==> a.after.cs_model.model_config == a.before.cs_model.model_config) with src s and ())

let rec derive_steps (k:N.kernel CS.connection_state{initializes k}) (ts:list F.tick)
  : Lemma (requires P.steps (contract k) ts /\ positive ts /\ Start.firsts k ts /\ Chain.chain ts)
    (ensures Server.steps ts /\ (forall i. slot k i ts)) (decreases ts) =
  match ts with
  | [] -> ()
  | h::prior ->
    (match h with | C.Quiet _ | C.Ran _ _ _ _ _ _ -> derive_steps k prior);
    match h with
    | C.Quiet _ ->
      let one (i:N.sid) : Lemma (slot k i ts) = assert (slot k i prior);
        match Chain.last i prior with | Some (N.Server,_,_,_) | _ -> () in
      FStar.Classical.forall_intro one

    | C.Ran j c input cap fuel q ->
      (match c.side with
       | N.Client -> ()
       | N.Server -> match Chain.last j prior with
         | None -> born k c;
           eliminate exists (src:A.source). installed k src /\ c.intended == Some src.cred.verification_point /\
             c.local == CS.initial src.cfg with (absent j prior src; advance k prior j c input cap fuel q src)
         | Some (_,_,_,_) ->
           assert (slot k j prior);
           eliminate exists (src:A.source). installed k src /\ c.intended == Some src.cred.verification_point /\
             (true ==> c.local.cs_model.model_config == src.cfg) /\ projection j prior src
             with (advance k prior j c input cap fuel q src));
      let one (i:N.sid) : Lemma (slot k i ts) =
        if i <> j then (assert (slot k i prior); match Chain.last i prior with | Some (N.Server,_,_,_) | _ -> ()) in
      FStar.Classical.forall_intro one

private let rec ordinary (k:N.kernel CS.connection_state{endpoint k}) (ts:list F.tick)
  : Lemma (requires C.valid k ts) (ensures P.steps (contract k) ts) (decreases ts) =
  match ts with
  | [] -> ()
  | C.Quiet _::tl -> ordinary k tl
  | C.Ran _ c input cap fuel q::tl ->
    ordinary k tl; let hist = C.rng tl in
    match c.side with
    | N.Client -> ()
    | N.Server ->
      introduce forall src. installed k src /\ c.local.cs_model.model_config == src.A.cfg ==> acts src c.local q
      with introduce _ ==> _ with (
        eliminate forall src st h bytes n f. installed k src /\ st.CS.cs_model.model_config == src.A.cfg ==>
          D.supported (k.drive N.Server st h bytes n f) (acts src st) with src c.local hist input cap fuel;
        C.on_branch (k.drive N.Server c.local hist input cap fuel) q (acts src c.local))

let derive (k:N.kernel CS.connection_state{initializes k /\ endpoint k}) (ts:list F.tick)
  : Lemma (requires C.valid k ts /\ Start.firsts k ts /\ Chain.chain ts)
    (ensures Server.steps ts /\ (forall i. slot k i ts)) =
  ordinary k ts; valid_positive k ts; derive_steps k ts

private let rec signer_slot (ts:list F.tick{Chain.chain ts}) (id:N.sid) (p:N.point) (a:N.signing_attempt)
  : Lemma (requires L.memP (id,p,a) (C.ledger ts))
    (ensures (match Chain.last id ts with | Some (N.Server,Some pt,_,_) -> pt == p | _ -> False))
    (decreases ts) =
  match ts with
  | [] -> false_elim ()
  | C.Quiet _::tl -> signer_slot tl id p a
  | C.Ran j c _ _ _ q::tl ->
    (match c.side,c.intended with
     | N.Server,Some pt -> LP.append_memP (C.ledger tl) (N.tag_attempts j pt q.attempts) (id,p,a);
       Flight.tagged id j p pt a q.attempts
     | _,_ -> ());
    if L.memP (id,p,a) (C.ledger tl) then (
      signer_slot tl id p a;
      match Chain.last id tl with | Some (_,_,_,_) | None -> ())

private let rec persists (later prior:list F.tick) (x:C.stamped)
  : Lemma (requires L.memP x (C.ledger prior)) (ensures L.memP x (C.ledger (L.append later prior))) (decreases later) =
  match later with
  | [] -> ()
  | h::tl ->
    persists tl prior x;
    match h with
    | C.Quiet _ -> ()
    | C.Ran j c _ _ _ q -> match c.side,c.intended with
      | N.Server,Some pt -> LP.append_memP (C.ledger (L.append tl prior)) (N.tag_attempts j pt q.attempts) x
      | _,_ -> ()

let sources (k:N.kernel CS.connection_state) (ts:list F.tick)
  (i:N.sid) (r:C.cut CS.connection_state) (p:N.point)
  : Lemma (requires Chain.chain ts /\ (forall i. slot k i ts) /\ C.first i ts == Some r)
    (ensures A.sources ts r p) =
  C.original i ts r;
  let each (id:N.sid) (a:N.signing_attempt) : Lemma
    (L.memP (id,p,a) (C.ledger r.prior) ==> (exists (src:A.source). src.cred.verification_point == p /\ projection id ts src)) =
    if L.memP (id,p,a) (C.ledger r.prior) then (
      eliminate exists future h. ts == L.append future (h::r.prior) /\ C.first i r.prior == None /\
        C.here i h r.prior == Some r with (persists [h] r.prior (id,p,a); persists future (h::r.prior) (id,p,a);
          assert (L.memP (id,p,a) (C.ledger ts)));
      signer_slot ts id p a; assert (slot k id ts);
      match Chain.last id ts with
      | Some (N.Server,Some pt,st,live) ->
        eliminate exists (src:A.source). installed k src /\ Some pt == Some src.cred.verification_point /\
          (live ==> st.cs_model.model_config == src.cfg) /\ projection id ts src with (
          introduce exists (v:A.source). v.cred.verification_point == p /\ projection id ts v with src and ())
      | _ -> false_elim ()) in
  FStar.Classical.forall_intro_2 each

let classified (st:T.state CS.connection_state) =
  forall i (r:C.cut CS.connection_state). C.first i st.past == Some r /\ C.violation r ==>
    (exists (cred:N.credential) xs t cv why. r.intended == Some (cred.verification_point <: N.point) /\
      F.exact r.prior xs /\ Fail.evidence r xs cred t cv why)

let live_source_from_steps (#s:Type0) (p:s -> CS.connection_state) (v:N.kernel CS.connection_state{initializes v})
  (k:N.kernel s{P.setup p k v}) (st:T.state s{T.invariant k st /\ P.steps (contract v) (P.trace p st.past)})
  (i:N.sid) (c:N.cell s{st.world.at i == Some c /\ c.live /\ c.side == N.Server})
  : Lemma (exists (src:A.source). installed v src /\ c.intended == Some src.cred.verification_point /\
    (p c.local).cs_model.model_config == src.cfg) =
  let ts = P.trace p st.past in
  P.chain p st.past; P.starts p k v st.past;
  valid_positive k st.past; trace_positive p st.past;
  derive_steps v ts; P.last p i st.past;
  assert (Chain.slot st.world st.past i /\ Start.fresh k st.world st.past i);
  match Chain.last i st.past with
  | Some (_,_,_,_) -> assert (slot v i ts)
  | None ->
    let projected = P.cell p c in
    eliminate exists name. Start.from k c name with (
      match N.lookup name k.credentials with
      | None -> false_elim ()
      | Some cred ->
        introduce exists nm. Start.from v projected nm with name and ());
    born v projected;
    eliminate exists (src:A.source). installed v src /\ projected.intended == Some src.cred.verification_point /\
      projected.local == CS.initial src.cfg with (
      introduce exists (a:A.source). installed v a /\ c.intended == Some a.cred.verification_point /\
        (p c.local).cs_model.model_config == a.cfg with src and ())

let live_source (#s:Type0) (p:s -> CS.connection_state) (v:N.kernel CS.connection_state{initializes v})
  (k:N.kernel s{P.setup p k v /\ P.implements k p (contract v)}) (st:T.state s{T.invariant k st})
  (i:N.sid) (c:N.cell s{st.world.at i == Some c /\ c.live /\ c.side == N.Server})
  : Lemma (exists (src:A.source). installed v src /\ c.intended == Some src.cred.verification_point /\
    (p c.local).cs_model.model_config == src.cfg) =
  P.project_steps p (contract v) k st.past;
  live_source_from_steps p v k st i c

let projected_sources (#s:Type0) (p:s -> CS.connection_state) (b:N.limits)
  (v:N.kernel CS.connection_state{initializes v /\ Server.initializes v})
  (k:N.kernel s{P.setup p k v /\ P.implements k p (contract v)}) (a:N.strategy)
  : Lemma (D.supported (T.experiment b k a) (fun st ->
    let ts = P.trace p st.T.past in F.native ts /\
    (forall i (r:C.cut s) (pt:N.point). C.first i st.past == Some r ==> A.sources ts (P.cut p r) pt))) =
  let base (st:T.state s) = let ts = P.trace p st.past in
    P.steps (contract v) ts /\ Chain.chain ts /\ Start.firsts v ts in
  let pos (st:T.state s) = positive (P.trace p st.past) in
  let ok (st:T.state s) = base st /\ pos st in
  P.provisioned p (contract v) b k v a;
  let each (st:T.state s) : Lemma (T.invariant k st ==> pos st) =
    if T.invariant k st then (valid_positive k st.past; trace_positive p st.past) in
  FStar.Classical.forall_intro each;
  D.supported_mono (T.experiment b k a) (T.invariant k) pos;
  D.supported_conj (T.experiment b k a) base pos;
  let one (st:T.state s) : Lemma (ok st ==> (let ts = P.trace p st.past in F.native ts /\
    (forall i (r:C.cut s) (pt:N.point). C.first i st.past == Some r ==> A.sources ts (P.cut p r) pt))) =
    if ok st then (
      let ts = P.trace p st.past in
      derive_steps v ts; Server.derive v ts;
      introduce forall i (r:C.cut s) (pt:N.point). C.first i st.past == Some r ==> A.sources ts (P.cut p r) pt
      with introduce _ ==> _ with (P.first p i st.past; sources v ts i (P.cut p r) pt)) in
  FStar.Classical.forall_intro one;
  D.supported_mono (T.experiment b k a) ok (fun st -> let ts = P.trace p st.T.past in F.native ts /\
    (forall i (r:C.cut s) (pt:N.point). C.first i st.past == Some r ==> A.sources ts (P.cut p r) pt))

let sampled (b:N.limits) (k:N.kernel CS.connection_state{initializes k /\ endpoint k /\
  Server.initializes k /\ CP.trust k /\ Client.native k}) (a:N.strategy)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures D.supported (T.experiment b k a) classified) =
  let d = T.experiment b k a in
  CP.sampled b k a; D.supported_conj d (T.invariant k) CP.classified;
  let both (st:T.state CS.connection_state) = T.invariant k st /\ CP.classified st in
  let one (st:T.state CS.connection_state) : Lemma (both st ==> classified st) =
    if both st then (
      derive k st.past;
      let each (i:N.sid) (r:C.cut CS.connection_state) : Lemma
        (C.first i st.past == Some r /\ C.violation r ==>
         (exists (cred:N.credential) xs t cv why. r.intended == Some (cred.verification_point <: N.point) /\
           F.exact r.prior xs /\ Fail.evidence r xs cred t cv why)) =
        if C.first i st.past == Some r /\ C.violation r then match r.intended with
        | None -> false_elim ()
        | Some p -> sources k st.past i r p;
          assert (exists (cred:N.credential) xs t cv why. cred.verification_point == p /\
            F.exact r.prior xs /\ Fail.evidence r xs cred t cv why);
          eliminate exists (cred:N.credential) xs t cv why. cred.verification_point == p /\
            F.exact r.prior xs /\ Fail.evidence r xs cred t cv why with (
            introduce exists (v:N.credential) es msg sigval w. r.intended == Some (v.verification_point <: N.point) /\
              F.exact r.prior es /\ Fail.evidence r es v msg sigval w with cred xs t cv why and ()) in
      FStar.Classical.forall_intro_2 each) in
  FStar.Classical.forall_intro one; D.supported_mono d both classified
