module Atlas.KeySchedule.ActiveClassicalStartupCut

module J = Atlas.KeySchedule.ActiveSharedStartup
module Drive = Atlas.KeySchedule.ActiveSharedRefresh
module N = Atlas.KeySchedule.ActiveHandshake
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Local = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveEndpointStartup
module Game = Atlas.KeySchedule.ActivePairStartupGame
module F = Atlas.KeySchedule.ActiveFocusedStartup
module Step = Atlas.KeySchedule.ActiveFocusedDH
module T = Atlas.KeySchedule.ActiveChronology
module Start = Atlas.KeySchedule.ActiveClientStart
module S = Atlas.KeySchedule.ClientStartupSampling
module D = SSProve.Distribution
module E = SSProve.Stopped
module U = Atlas.KeySchedule.ActiveCredentialUnion
module A = Atlas.KeySchedule.ActiveAliases
module B = TLS13.Bytes
module SZ = FStar.SizeT

private let dispatch (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:U.provisioning count)
  (bs:list (A.binding keys)) (f:EP.parameters pub time n) (clock:SZ.t) (tail:N.kernel Local.local)
  (ticks:pos) (ep:Game.endpoint ticks{K.select ep}) (h:N.rng_history) (input:B.bytes)
  (av:nat{av == B.length input}) (cap:nat) (work:pos) :
  Lemma (D.map #S.outcome #(N.quantum Local.local N.Client av cap) (J.quantum ticks ep f.x f.p256 av cap) (Start.sample f.policy h) ==
    (EP.kernel keys bs f clock tail ()).drive N.Client ep h input cap work) =
  J.native ticks ep f.x f.p256 (B.length input) cap f.policy h;
  assert ((EP.kernel keys bs f clock tail ()).drive N.Client ep h input cap work ==
    Local.client_start ep f.policy h f.x f.p256 (B.length input) cap);
  assert (D.map #S.outcome #(N.quantum Local.local N.Client av cap) (J.quantum ticks ep f.x f.p256 av cap) (Start.sample f.policy h) ==
    (EP.kernel keys bs f clock tail ()).drive N.Client ep h input cap work)
    by (FStar.Tactics.grewrite (quote av) (quote (B.length input)); FStar.Tactics.smt ())

let cut (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:U.provisioning count)
  (bs:list (A.binding keys)) (f:EP.parameters pub time n) (clock:SZ.t) (tail:N.kernel Local.local)
  (b:N.limits) (sid offered cap:nat) (st:T.state Local.local{cap <= st.world.output_left /\ st.world.work_left > 0})
  (c:N.cell Local.local{st.world.at sid == Some c /\ c.live /\ c.side == N.Client}) (ticks:pos)
  (ep:Game.endpoint ticks{ep == c.local /\ K.select ep})
  (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (db:TLS.Components.state) :
  Lemma (let k = EP.kernel keys bs f clock tail () in let av = min offered (B.length c.pending) in let h = st.world.rng in
    let d = Start.sample f.policy h in let cfg = ep.conn.cs_model.model_config in
    let replay = J.quantum ticks ep f.x f.p256 av cap in
    D.map #S.outcome #(T.state Local.local) (fun o -> Drive.advance b k sid offered cap st c (replay o)) d == T.step b k st (N.Drive sid offered cap) /\
    D.equivalent #J.end_of_turn (D.map #S.outcome #J.end_of_turn (J.endpoint f.x f.p256 cfg db) d)
      (E.run (F.startup f.policy h (Game.send f.p256 cfg)) (Step.step pr f.x parse) db)) =
  let av = min offered (B.length c.pending) in let h = st.world.rng in let k = EP.kernel keys bs f clock tail () in
  let replay = J.quantum ticks ep f.x f.p256 av cap in let d = Start.sample f.policy h in
  match c.side with | N.Server -> false_elim () | N.Client ->
  assert (D.map #S.outcome #(N.quantum Local.local c.side (min offered (B.length c.pending)) cap)
    (J.quantum ticks ep f.x f.p256 (min offered (B.length c.pending)) cap) (Start.sample f.policy st.world.rng) ==
    (EP.kernel keys bs f clock tail ()).drive c.side c.local st.world.rng (B.take (min offered (B.length c.pending)) c.pending) cap (min b.per_drive st.world.work_left))
    by (FStar.Tactics.grewrite (quote c.side) (quote N.Client); FStar.Tactics.grewrite (quote c.local) (quote ep);
      FStar.Tactics.exact (quote (dispatch keys bs f clock tail ticks ep st.world.rng (B.take (min offered (B.length c.pending)) c.pending)
        (min offered (B.length c.pending)) cap (min b.per_drive st.world.work_left))));
  Drive.native_marginal #S.outcome b (EP.kernel keys bs f clock tail ()) sid offered cap st c
    (J.quantum ticks ep f.x f.p256 (min offered (B.length c.pending)) cap) (Start.sample f.policy st.world.rng);
  J.marginal pr parse f.x f.p256 ep.conn.cs_model.model_config db f.policy st.world.rng ()

module Wait = Atlas.KeySchedule.ActiveSharedWait
module Cut = Atlas.KeySchedule.ActivePairOfferStartup
module Profile = Atlas.KeySchedule.ActivePairOfferCoupling
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Q = SSProve.QueryBound

let interleaved (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:U.provisioning count)
  (bs:list (A.binding keys)) (f:EP.parameters pub time n) (clock:SZ.t) (tail:N.kernel Local.local)
  (b:N.limits) (a:N.strategy) (client:N.sid) (blank:Local.local) (#profile:Profile.profile)
  (z:Cut.cut client profile{K.select z.ep /\ z.st.world.work_left > 0})
  (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (db:TLS.Components.state) :
  Lemma (let k = EP.kernel keys bs f clock tail () in let d = Wait.joint b k a z f.x f.p256 f.policy in
    let cfg = z.ep.conn.cs_model.model_config in
    let wait = Wait.shadow client blank b k a (Mon.erase z.st.world) z.cell z.offered z.cap z.skip z.fuel in
    let prog = Wait.program cfg f.p256 f.policy z.st.world.rng wait in
    Q.bounded prog 1 /\
    D.bind d (Wait.resumed client b k a) ==
      D.bind (T.step b k z.st (N.Drive client z.offered z.cap)) (T.run b k a z.fuel) /\
    D.equivalent #Wait.ending (D.map #Wait.path #Wait.ending (Wait.core client blank cfg f.x f.p256 db ()) d)
      (E.run prog (Step.step pr f.x parse) db) /\
    D.supported d (fun path -> Wait.occupied f.x (Wait.core client blank cfg f.x f.p256 db () path))) =
  let k = EP.kernel keys bs f clock tail () in let av = Cut.available z in
  cut keys bs f clock tail b client z.offered z.cap z.st z.cell z.ticks z.ep pr parse db;
  D.bind_ext #S.outcome #(T.state Local.local) (Start.sample f.policy z.st.world.rng)
    (fun v -> D.Return (Drive.advance b (EP.kernel keys bs f clock tail ()) client z.offered z.cap z.st z.cell
      (J.quantum z.ticks z.ep f.x f.p256 (min z.offered (B.length z.cell.pending)) z.cap v)))
    (fun v -> D.Return (Wait.after b (EP.kernel keys bs f clock tail ()) z f.x f.p256 v));
  Wait.native b (EP.kernel keys bs f clock tail ()) a z f.x f.p256 f.policy;
  Wait.bounded z.ep.conn.cs_model.model_config f.p256 f.policy z.st.world.rng
    (Wait.shadow client blank b (EP.kernel keys bs f clock tail ()) a (Mon.erase z.st.world) z.cell z.offered z.cap z.skip z.fuel);
  Wait.interleaved client blank b (EP.kernel keys bs f clock tail ()) a z f.x f.p256 f.policy pr parse db;
  Wait.residency client blank b (EP.kernel keys bs f clock tail ()) a z f.x f.p256 f.policy db
