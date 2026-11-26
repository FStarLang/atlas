module Atlas.KeySchedule.ActiveAppFlightWrite

module C = Atlas.KeySchedule.ActiveAppController
module F = Atlas.KeySchedule.ActiveAppFlightCache
module Q = Atlas.KeySchedule.ActiveAppQuiet
module J = Atlas.KeySchedule.ActiveAppNominationJoint
module Slots = Atlas.KeySchedule.ActiveAppPeerHistory
module Ledger = Atlas.KeySchedule.ActiveAppStartupLedger
module Plan = Atlas.KeySchedule.ActiveAppFlightPlan
module Origin = Atlas.KeySchedule.ActiveAppShareOrigin
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Encrypted = Atlas.KeySchedule.ActivePairEncryptedFlight
module N = Atlas.KeySchedule.ActiveHandshake
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module Cut = Atlas.KeySchedule.ActiveCut
module T = Atlas.KeySchedule.ActiveChronology
module B = TLS13.Bytes
module D = SSProve.Distribution

let observe (j:nat) (s:F.state) (id offered cap:nat) (part:F.part) (body:B.bytes) (r:N.reply{N.Output? r}) : F.state =
  let a = N.Drive id offered cap in let pc = s.base in let N.Output _ status = r in
  {base={pc with log=(a,r)::pc.log;monitor=J.advance_ticket j pc.monitor J.Idle;arrivals=Plan.forget a pc.arrivals};
   flights=F.record_write s.flights id part body (status = N.Running)}

let sealed (#alg:TLS13.Crypto.Spec.aead_alg) (j:nat) (s:F.state) (id offered cap:nat) (part:F.part)
  (fmt:Encrypted.format alg) (prior:B.bytes) (ticks:pos) (wire:B.bytes) =
  observe j s id offered cap part fmt.bytes (Encrypted.written fmt prior ticks cap wire).reply

private let retained (prior:Slots.past) (v:F.entry) (key:TLS13.Crypto.Spec.x25519_shared_secret) (bit:bool)
  (db:TLS.Components.state{F.tracked prior v key bit db}) (part:F.part) (body:B.bytes) :
  Lemma (match F.wrote v part body with | None -> True | Some u -> F.tracked prior u key bit db) =
  match v.progress,part with | F.Hellos,F.EE | F.Extensions _,F.Cert | F.Certificate _,F.CV | F.Signature _ _,F.CV | _,_ -> ()

let frame (p:TLS.Crypto.primitives) (ts:Slots.past) (t:Cut.tick TLS13.Spec.StateMachine.connection_state{Origin.issued t == None})
  (xs:F.cache) (id:N.sid) (part:F.part) (body:B.bytes) (running:bool)
  (db:TLS.Components.state{Atlas.KeySchedule.ActiveSharedSchedule.valid p db /\ F.sound ts xs db}) :
  Lemma (F.sound (t::ts) (F.record_write xs id part body running) db) =
  TLS.StateExtension.reflexive db;
  let ys = F.record_write xs id part body running in
  let each (i:N.sid) (v:F.entry) : Lemma (F.lookup i ys == Some v ==> exists key bit. F.tracked (t::ts) v key bit db) =
    introduce _ ==> _ with (
      let Some before = F.lookup i xs in
      eliminate exists key bit. F.tracked ts before key bit db with (
        F.advance p ts t before key bit db db;
        if i = id then retained (t::ts) before key bit db part body;
        introduce exists k b. F.tracked (t::ts) v k b db with key bit and ())) in
  FStar.Classical.forall_intro_2 each

let turn (e:C.setup) (z:F.aligned e) (id offered cap:nat{let w = (fst (fst z)).world in cap <= w.output_left /\ w.work_left > 0})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server /\
    (match c.local.pc with | Ep.Server (Atlas.KeySchedule.ActiveServerClock.Tick _) -> True | _ -> False)})
  (part:F.part) (body:B.bytes) (r:N.reply{N.Output? r})
  (q:N.quantum Ep.local N.Server (min offered (B.length c.pending)) cap{let w = (fst (fst z)).world in
    q.draws == [] /\ q.milestones == [] /\ N.Output q.emitted q.outcome == r /\
    e.kernel.drive c.side c.local w.rng (B.take (min offered (B.length c.pending)) c.pending) cap (min e.limits.per_drive w.work_left) == D.Return q}) :
  Tot (u:F.aligned e{let a = N.Drive id offered cap in T.step e.limits e.kernel (fst (fst z)) a == D.Return (fst (fst u)) /\
    snd (fst u) == snd (fst z) /\ F.control e u == observe e.index (F.control e z) id offered cap part body r}) =
  let joint,xs = z in let st,db = joint in let w = st.world in let s = F.control e z in let act = N.Drive id offered cap in
  let av = min offered (B.length c.pending) in let work = min e.limits.per_drive w.work_left in
  let tick = Cut.Ran id c (B.take av c.pending) cap work q in let u = T.driven e.kernel st id c av cap work act q in
  Q.drive_counters e.index e.limits e.kernel st (Q.replay e.limits w.public_log) id c offered cap q;
  TLS.StateExtension.reflexive db; Ledger.grow st u tick db db;
  let ts = Proj.trace Ep.project st.past in let t = Proj.tick Ep.project tick in
  assert (Origin.issued t == None); Slots.offer_step e.dh ts t db db;
  assert (Proj.trace Ep.project u.past == t::ts);
  assert (Plan.entry tick == None /\ Ledger.offer_at tick == None);
  assert (Plan.journal_at u.past == (id,None)::s.base.arrivals);
  FStar.List.Tot.Properties.append_l_nil w.rng;
  let N.Output _ status = r in frame e.pr ts t xs id part body (status = N.Running) db;
  T.driven_step e.limits e.kernel st id offered cap c;
  (u,db),F.record_write xs id part body (status = N.Running)
