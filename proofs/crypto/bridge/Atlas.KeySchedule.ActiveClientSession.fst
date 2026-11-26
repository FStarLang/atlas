module Atlas.KeySchedule.ActiveClientSession

module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Start = Atlas.KeySchedule.ActiveSessionStart
module P = Atlas.KeySchedule.ActiveNativeOffer
module Obs = Atlas.KeySchedule.ActiveCutObservation
module Q = Atlas.KeySchedule.ActiveClientQuantum
module J = Atlas.KeySchedule.ActiveClientJournal
module CS = TLS13.Spec.StateMachine
module H = TLS13.Impl.Client.HandshakeTrace
module D = SSProve.Distribution
module Proj = Atlas.KeySchedule.ActiveTraceProjection

let action (st:CS.connection_state) (#n #cap:nat) (q:N.quantum CS.connection_state N.Client n cap) =
  (q.local' == st /\ q.milestones == []) \/
  (exists (s:H.step). H.valid s /\ J.exact s.before /\ J.exact s.after /\
    s.before == st /\ s.after == q.local' /\ Q.new_milestones s == q.milestones)

let first_journal (st:CS.connection_state) (#n #cap:nat) (q:N.quantum CS.connection_state N.Client n cap)
  : Lemma (requires action st q /\ q.milestones <> [])
    (ensures (match J.journal st,J.journal q.local' with
      | Some (_,None),Some (_,Some _) -> True | _ -> False)) =
  eliminate exists (s:H.step). H.valid s /\ J.exact s.before /\ J.exact s.after /\
    s.before == st /\ s.after == q.local' /\ Q.new_milestones s == q.milestones
  with (match J.journal st,J.journal q.local' with
    | Some (_,None),Some (_,Some _) -> () | _ -> false_elim ())

let native (k:N.kernel CS.connection_state) : prop =
  (forall name. P.invariant (k.init_client name)) /\
  (forall st hist input cap fuel. D.supported (k.drive N.Client st hist input cap fuel) (action st))

private let reports (st:CS.connection_state) (#n #cap:nat) (q:N.quantum CS.connection_state N.Client n cap)
  : Lemma (requires action st q) (ensures Obs.reports q.local' q.milestones /\
      (P.invariant st /\ not TLS13.KEX.client_offers_hybrid ==> P.invariant q.local')) =
  if q.local' == st /\ q.milestones == [] then () else
  eliminate exists (s:H.step). H.valid s /\ J.exact s.before /\ J.exact s.after /\
    s.before == st /\ s.after == q.local' /\ Q.new_milestones s == q.milestones
  with (Obs.native s; if P.invariant st /\ not TLS13.KEX.client_offers_hybrid then P.step s)

let faithful (k:N.kernel CS.connection_state{native k}) : Lemma (Obs.faithful k) =
  let law st hist input cap fuel : Lemma (D.supported (k.drive N.Client st hist input cap fuel)
    (fun q -> Obs.reports q.local' q.milestones)) =
    let d = k.drive N.Client st hist input cap fuel in
    let one (q:N.quantum CS.connection_state N.Client (TLS13.Bytes.length input) cap)
      : Lemma (action st q ==> Obs.reports q.local' q.milestones) =
      if action st q then reports st q in
    FStar.Classical.forall_intro one;
    D.supported_mono d (action st) (fun q -> Obs.reports q.local' q.milestones) in
  introduce forall st hist input cap fuel. D.supported (k.drive N.Client st hist input cap fuel)
    (fun q -> Obs.reports q.local' q.milestones) with (law st hist input cap fuel)

let contract : Proj.contract CS.connection_state =
  fun r st _ _ _ _ q -> match r with | N.Client -> action st q | N.Server -> True

let rec ordinary (k:N.kernel CS.connection_state{native k}) (ts:list (Cut.tick CS.connection_state))
  : Lemma (requires Cut.valid k ts) (ensures Proj.steps contract ts) (decreases ts) =
  match ts with
  | [] -> ()
  | Cut.Quiet _::prior -> ordinary k prior
  | Cut.Ran _ c input cap fuel q::prior ->
    ordinary k prior;
    match c.side with | N.Server -> () | N.Client ->
      let hist = Cut.rng prior in
      eliminate forall st ds bytes cap fuel. D.supported (k.drive N.Client st ds bytes cap fuel) (action st)
        with c.local hist input cap fuel;
      Cut.on_branch (k.drive N.Client c.local hist input cap fuel) q (action c.local)

let rec first_steps (k:N.kernel CS.connection_state{forall name. P.invariant (k.init_client name)})
  (i:N.sid) (ts:list (Cut.tick CS.connection_state))
  : Lemma (requires not TLS13.KEX.client_offers_hybrid /\ Proj.steps contract ts /\ Start.firsts k ts /\ Chain.chain ts)
    (ensures (match Chain.last i ts with | Some (N.Client,_,x,_) -> P.invariant x | _ -> True) /\
      (match Cut.first i ts with | Some r -> P.invariant r.after /\ Obs.recorded r.after r.keys r.observed | _ -> True)) (decreases ts) =
  match ts with
  | [] -> ()
  | Cut.Quiet _::prior -> first_steps k i prior
  | Cut.Ran j c input cap fuel q::prior ->
    first_steps k i prior;
    if i = j then match c.side with
    | N.Server -> ()
    | N.Client ->
      (match Chain.last i prior with
       | Some (_,_,_,_) -> ()
       | None -> eliminate exists name. Start.from k c name with
           (match N.lookup name k.credentials with | Some _ | None -> ()));
      reports c.local q;
      match Cut.accepts q.milestones with | Some (_,_) | None -> ()

let first (k:N.kernel CS.connection_state{native k}) (i:N.sid) (ts:list (Cut.tick CS.connection_state))
  : Lemma (requires not TLS13.KEX.client_offers_hybrid /\ Cut.valid k ts /\ Start.firsts k ts /\ Chain.chain ts)
    (ensures (match Chain.last i ts with | Some (N.Client,_,x,_) -> P.invariant x | _ -> True) /\
      (match Cut.first i ts with | Some r -> P.invariant r.after | _ -> True)) =
  ordinary k ts; first_steps k i ts
