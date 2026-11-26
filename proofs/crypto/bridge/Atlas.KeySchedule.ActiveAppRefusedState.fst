module Atlas.KeySchedule.ActiveAppRefusedState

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

open Atlas.KeySchedule.ActiveAppRefusalCommand

let next (e:C.setup) (z:F.aligned e) (id offered cap:nat{cap <= (fst (fst z)).world.output_left /\ (fst (fst z)).world.work_left > 0})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server /\
    (match c.local.pc with | Ep.Server (Atlas.KeySchedule.ActiveServerClock.Tick n) -> n > 0 | _ -> false)})
  (ok:bool)
  (q:N.quantum Ep.local c.side (min offered (B.length c.pending)) cap{q.milestones == [] /\
    q.outcome == N.Failure /\ q.emitted == B.empty /\ q.draws == [(128,ok)]}) :
  Tot (u:F.aligned e{let w = (fst (fst z)).world in let av = min offered (B.length c.pending) in let act = N.Drive id offered cap in
    fst (fst u) == T.driven e.kernel (fst (fst z)) id c av cap (min e.limits.per_drive w.work_left) act q /\
    snd (fst u) == snd (fst z) /\ F.control e u == record e.index (F.control e z) id offered cap ok}) =
  let joint,xs = z in let st,db = joint in let w = st.world in let ctl = F.control e z in
  let av = min offered (B.length c.pending) in let input = B.take av c.pending in let work = min e.limits.per_drive w.work_left in
  let act = N.Drive id offered cap in
  let u = T.driven e.kernel st id c av cap work act q in let tick = Cut.Ran id c input cap work q in
  Q.drive_counters e.index e.limits e.kernel st (Q.replay e.limits w.public_log) id c offered cap q;
  TLS.StateExtension.same_stores db db; L.grow st u tick db db;
  let ts = Proj.trace Ep.project st.past in let t = Proj.tick Ep.project tick in
  Slots.offer_step e.dh ts t db db; assert (Proj.trace Ep.project u.past == t::ts);
  assert (L.offer_at tick == None /\ Plan.entry tick == None);
  assert (Plan.journal_at u.past == (id,None)::ctl.base.arrivals);
  assert (C.valid e.limits e.pr e.dh u db);
  assert (J.event_of tick == J.Idle);
  assert (C.observed e.index u == (record e.index ctl id offered cap ok).base);
  let rest:F.cache = (id,None)::xs in
  let each (i:N.sid) (entry:F.entry) : Lemma (F.lookup i rest == Some entry ==> exists key bit. F.tracked (t::ts) entry key bit db) =
    introduce _ ==> _ with (
      assert (i <> id /\ F.lookup i xs == Some entry);
      eliminate exists key bit. F.tracked ts entry key bit db with (
        F.advance e.pr ts t entry key bit db db;
        introduce exists key' bit'. F.tracked (t::ts) entry key' bit' db with key bit and ())) in
  FStar.Classical.forall_intro_2 each; (u,db),rest

