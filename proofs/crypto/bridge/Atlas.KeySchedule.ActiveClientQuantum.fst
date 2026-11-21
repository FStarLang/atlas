module Atlas.KeySchedule.ActiveClientQuantum

module N = Atlas.KeySchedule.ActiveHandshake
module Clock = Atlas.KeySchedule.ActiveClientClock
module J = Atlas.KeySchedule.ActiveClientJournal
module M = Atlas.KeySchedule.ActiveClientMilestone
module H = TLS13.Impl.Client.HandshakeTrace
module CT = TLS13.Impl.Client.Types
module CS = TLS13.Spec.StateMachine
module RT = TLS13.Crypto.RandomTrace
module B = TLS13.Bytes
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module ID = FStar.IndefiniteDescription

let draws (s:H.step{H.valid s})
  : Ghost RT.trace (requires True) (ensures fun ds -> s.final_history == L.append s.history ds) =
  match s.action with
  | H.Local r _ _ ->
    if r.ready_local_processed && r.ready_local_action.next_local_kind = CT.LocalStartHandshake then
      ID.indefinite_description_ghost RT.trace (fun ds -> s.final_history == L.append s.history ds)
    else (LP.append_l_nil s.history; [])
  | _ -> LP.append_l_nil s.history; []

let new_milestones (s:H.step{J.exact s.before /\ J.exact s.after}) : GTot (list (N.milestone N.Client)) =
  match J.journal s.before with
  | Some (_,None) -> M.milestones s.after
  | _ -> []

let quantum (s:H.step{H.valid s /\ J.exact s.before /\ J.exact s.after})
  (pc:Clock.cursor{Some? (Clock.advance pc s)}) (input:B.bytes) (cap:nat)
  : Ghost (N.quantum CS.connection_state N.Client (B.length input) cap)
    (requires (
      let received = H.step_received B.empty s.action in
      B.length received <= B.length input /\ received == B.take (B.length received) input /\
      B.length (H.step_sent B.empty s.action) <= cap))
    (ensures fun q ->
      q.local' == s.after /\ B.take q.consumed input == H.step_received B.empty s.action /\
      q.emitted == H.step_sent B.empty s.action /\ q.attempts == [] /\
      RT.public_history s.final_history == L.append (RT.public_history s.history) q.draws /\
      q.outcome == Clock.public_status (Some?.v (Clock.advance pc s)) /\
      q.milestones == new_milestones s) =
  let ds = draws s in
  LP.map_append (fun (e:RT.event) -> e.width,Some? e.value) s.history ds;
  { N.local'=s.after; consumed=B.length (H.step_received B.empty s.action);
    emitted=H.step_sent B.empty s.action; attempts=[]; draws=RT.public_history ds;
    outcome=Clock.public_status (Some?.v (Clock.advance pc s)); milestones=new_milestones s }
