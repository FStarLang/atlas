module Atlas.KeySchedule.ActiveCutObservation

module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module J = Atlas.KeySchedule.ActiveClientJournal
module Mil = Atlas.KeySchedule.ActiveClientMilestone
module Q = Atlas.KeySchedule.ActiveClientQuantum
module H = TLS13.Impl.Client.HandshakeTrace
module CS = TLS13.Spec.StateMachine
module D = SSProve.Distribution
module L = FStar.List.Tot

let view (e:N.milestone N.Client) =
  match e with
  | N.VerifiedOutsideProfile keys -> keys,None
  | N.VerifiedServerFinished obs -> obs.app,Some obs

let recorded (after:CS.connection_state) (keys:N.app_keys) (obs:option N.agreement) : prop =
  J.exact after /\ (exists index (m:CS.connection_model).
    J.journal after == Some (after.cs_model,Some (index,m)) /\
    Some? m.model_handshake.hs_keys.ks_master_secret /\ view (Mil.milestone m.model_handshake) == (keys,obs))

let reports (after:CS.connection_state) (ms:list (N.milestone N.Client)) =
  match Cut.accepts ms with | None -> True | Some (keys,obs) -> recorded after keys obs

let native (s:H.step{J.exact s.before /\ J.exact s.after})
  : Lemma (reports s.after (Q.new_milestones s)) =
  match J.journal s.before,J.journal s.after with
  | Some (_,None),Some (_,Some (i,m)) ->
    let e = Mil.first s.after i m in
    (match e with | N.VerifiedOutsideProfile _ | N.VerifiedServerFinished _ ->
      introduce exists idx (v:CS.connection_model).
        J.journal s.after == Some (s.after.cs_model,Some (idx,v)) /\
        Some? v.model_handshake.hs_keys.ks_master_secret /\ view (Mil.milestone v.model_handshake) == view e
      with i m and ())
  | _,_ -> ()

let faithful (k:N.kernel CS.connection_state) : prop =
  forall st history input cap fuel.
    D.supported (k.drive N.Client st history input cap fuel) (fun q -> reports q.local' q.milestones)

let rec first (k:N.kernel CS.connection_state{faithful k})
  (ts:list (Cut.tick CS.connection_state){Cut.valid k ts}) (i:N.sid) (r:Cut.cut CS.connection_state)
  : Lemma (requires Cut.first i ts == Some r) (ensures recorded r.after r.keys r.observed) (decreases ts) =
  match ts with
  | [] -> false_elim ()
  | h::prior ->
    (match h with | Cut.Ran _ _ _ _ _ _ | Cut.Quiet _ -> assert (Cut.valid k prior));
    if Some? (Cut.first i prior) then first k prior i r else
    match h with
    | Cut.Ran _ c input cap fuel q ->
      (match c.side with
       | N.Server -> false_elim ()
       | N.Client ->
         let history = Cut.rng prior in
         eliminate forall st ds bytes cap fuel.
           D.supported (k.drive N.Client st ds bytes cap fuel) (fun q -> reports q.local' q.milestones)
           with c.local history input cap fuel;
         Cut.on_branch (k.drive N.Client c.local history input cap fuel) q (fun q -> reports q.local' q.milestones);
         (match Cut.accepts q.milestones with | None -> false_elim () | Some (_,_) -> ()))
    | Cut.Quiet _ -> false_elim ()
