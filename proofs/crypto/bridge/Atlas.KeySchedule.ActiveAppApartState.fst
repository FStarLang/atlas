module Atlas.KeySchedule.ActiveAppApartState

// Aligned successor for any server drive that produces no server Finished
// milestone: the controller state moves by a function of the cell, the
// quantum and the public control alone, the key database is untouched and
// the session's flight is tombed. Generalizes ActiveAppRefusedState.

module C = Atlas.KeySchedule.ActiveAppController
module F = Atlas.KeySchedule.ActiveAppFlightCache
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module Cut = Atlas.KeySchedule.ActiveCut
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Q = Atlas.KeySchedule.ActiveAppQuiet
module J = Atlas.KeySchedule.ActiveAppNominationJoint
module L = Atlas.KeySchedule.ActiveAppStartupLedger
module Slots = Atlas.KeySchedule.ActiveAppPeerHistory
module Plan = Atlas.KeySchedule.ActiveAppFlightPlan
module B = TLS13.Bytes

let silent (#n #cap:nat) (q:N.quantum Ep.local N.Server n cap) = forall v. not (Cut.emits v q.milestones)

let arrival (id:N.sid) (c:N.cell Ep.local) (#n:nat) (input:B.bytes{B.length input == n}) (cap work:nat) (q:N.quantum Ep.local c.side n cap) =
  match Plan.entry (Cut.Ran id c input cap work q) with | Some (_,a) -> Some a | None -> None

let record (j:nat) (s:F.state) (id offered cap work:nat) (c:N.cell Ep.local) (#n:nat) (input:B.bytes{B.length input == n})
  (q:N.quantum Ep.local c.side n cap) : F.state =
  let a = N.Drive id offered cap in let pc = s.base in
  {base={pc with log=(a,N.Output q.emitted q.outcome)::pc.log;monitor=J.advance_ticket j pc.monitor J.Idle;
    arrivals=(id,arrival id c input cap work q)::pc.arrivals;rng=FStar.List.Tot.append pc.rng q.draws};
   flights=(id,None)::s.flights}

let next (e:C.setup) (z:F.aligned e) (id offered cap:nat{cap <= (fst (fst z)).world.output_left /\ (fst (fst z)).world.work_left > 0})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server})
  (q:N.quantum Ep.local c.side (min offered (B.length c.pending)) cap{silent q}) :
  Tot (u:F.aligned e{let w = (fst (fst z)).world in let av = min offered (B.length c.pending) in let act = N.Drive id offered cap in
    let work = min e.limits.per_drive w.work_left in
    fst (fst u) == T.driven e.kernel (fst (fst z)) id c av cap work act q /\
    snd (fst u) == snd (fst z) /\
    F.control e u == record e.index (F.control e z) id offered cap work c (B.take av c.pending) q}) =
  let joint,xs = z in let st,db = joint in let w = st.world in let ctl = F.control e z in
  let av = min offered (B.length c.pending) in let input = B.take av c.pending in let work = min e.limits.per_drive w.work_left in
  let act = N.Drive id offered cap in
  let u = T.driven e.kernel st id c av cap work act q in let tick = Cut.Ran id c input cap work q in
  Q.drive_counters e.index e.limits e.kernel st (Q.replay e.limits w.public_log) id c offered cap q;
  TLS.StateExtension.same_stores db db; L.grow st u tick db db;
  let ts = Proj.trace Ep.project st.past in let t = Proj.tick Ep.project tick in
  Slots.offer_step e.dh ts t db db; assert (Proj.trace Ep.project u.past == t::ts);
  assert (L.offer_at tick == None);
  assert (Plan.journal_at u.past == (id,arrival id c input cap work q)::ctl.base.arrivals);
  assert (C.valid e.limits e.pr e.dh u db);
  assert (J.event_of tick == J.Idle);
  assert (C.observed e.index u == (record e.index ctl id offered cap work c input q).base);
  let rest:F.cache = (id,None)::xs in
  TLS.StateExtension.reflexive db; F.sound_advance e.pr ts t xs db db; F.sound_tomb (t::ts) xs db id; (u,db),rest
