module Atlas.KeySchedule.ActiveAppOriginBound

open FStar.Real
module I = Atlas.KeySchedule.ActiveAppFirstIssue
module Ch = Atlas.KeySchedule.ActiveAppChosenOrigin
module G = Atlas.KeySchedule.ActiveAppGuardedTest
module P = Atlas.KeySchedule.ActiveAppHiddenPair
module A = Atlas.KeySchedule.ActiveAppFreshPair
module T = Atlas.KeySchedule.ActiveAppSuffixLoss
module App = Atlas.KeySchedule.ActiveAppInstall
module L = Atlas.KeySchedule.ActiveInstallLoss
module Slots = Atlas.KeySchedule.ActiveOutputSlots
module Ref = Atlas.KeySchedule.ActiveAppCollisionReference
module F = TLS.OutputFunctionality
module D = SSProve.Distribution
module E = SSProve.Stopped
module Ho = SSProve.Hoare
module Q = SSProve.QueryBound
module O = SSProve.Oracle
module W = SSProve.Word

private let fresh (#a:Type0) (h:App.app_handle) (k:unit -> I.program a) (f:Slots.test a F.state{f E.Win == 0.0R})
  (score:F.state -> Tot real) (db:F.state) :
  Lemma (requires forall u. score u == D.expect (E.run (k ()) F.step u) f)
    (ensures D.expect (E.run (O.Call (F.Fresh h) k) F.step db) f == L.real_install h score db) =
  Slots.call F.step (F.Fresh h) k f db;
  let tail = Slots.tail_score F.step (F.Fresh h) k f in
  let one (z:E.result (unit & F.state)) : Lemma (tail z == L.observe score z) =
    match z with | E.Win | E.Normal ((),_) -> () in
  FStar.Classical.forall_intro one; D.expect_ext (F.step (F.Fresh h) db) tail (L.observe score)

private let paired (#a:Type0) (c:A.client) (s:A.server) (k j:unit -> I.program a) (test:a -> A.test) (db:F.state) :
  Lemma (requires k () == O.Call (F.Fresh s) j)
    (ensures T.game c s test (O.Call (F.Fresh c) k) db == G.play c s test (j ()) db) =
  let f = T.stored test c s in let g = T.checked_suffix (j ()) test c s in
  let one u : Lemma (L.real_install s g u == D.expect (E.run (k ()) F.step u) f) = fresh s j f g u in
  FStar.Classical.forall_intro one; fresh c k f (L.real_install s g) db

// Only an honest first write not covered by the contiguous two-command
// derivation is residual. The cut remains before the write on both sides.
let residual (#a:Type0) (#c:A.client) (#s:A.server) (z:E.result (I.cut c s a & F.state)) =
  match z with
  | E.Normal (I.First (F.Fresh h) k,_) ->
    (match k () with | O.Fail -> false | O.Call (F.Fresh j) _ -> h <> c || j <> s | _ -> true)
  | _ -> false

let collision (limit:nat) = of_int limit *. W.point_mass 256

private let range (#a:Type0) (c:A.client) (s:A.server) (test:a -> A.test) (p:I.program a) (db:F.state) :
  Lemma (0.0R <=. T.game c s test p db /\ T.game c s test p db <=. 1.0R) =
  let f = T.stored test c s in
  let each (v:E.result (a & F.state)) : Lemma (0.0R <=. f v /\ f v <=. 1.0R) =
    match v with | E.Win -> () | E.Normal (x,u) ->
    match A.read c u,A.read s u with
    | Some ck,Some sk ->
      let keys = {Atlas.KeySchedule.ActiveHandshake.client_app=ck;server_app=sk} in
      assert (0.0R <=. test x keys /\ test x keys <=. 1.0R)
    | _ -> () in
  FStar.Classical.forall_intro each; D.expect_bounds (E.run p F.step db) f

private let interrupted (#a:Type0) (c:A.client) (s:A.server) (h:App.app_handle)
  (k:(unit -> I.program a){k () == O.Fail}) (test:a -> A.test) (db:F.state) :
  Lemma (T.game c s test (O.Call (F.Fresh h) k) db == 0.0R) =
  fresh h k (T.stored test c s) (fun _ -> 0.0R) db;
  let d = F.step (F.Fresh h) db in let f = L.observe (fun _ -> 0.0R) in
  let one (v:E.result (unit & F.state)) : Lemma (f v == 0.0R) = match v with | E.Win | E.Normal _ -> () in
  FStar.Classical.forall_intro one; D.expect_ext d f (fun _ -> 0.0R); Atlas.KeySchedule.EntropyFactor.constant d 0.0R

private let rest (#a:Type0) (c:A.client) (s:A.server) (q:F.request) (k:F.response q -> I.program a) (v:F.response q)
  (fuel:nat{I.usable c s (O.Call q k) fuel}) :
  Lemma (I.usable c s (k v) fuel) =
  Q.monotone (k v) (fuel-1) fuel;
  let one ck sk : Lemma (P.unread (P.keys c s ck sk) (k v)) =
    assert (P.unread (P.keys c s ck sk) (O.Call q k));
    assert (P.unread (P.keys c s ck sk) (O.Call q k) ==
      (P.allowed (P.keys c s ck sk) q /\ (forall w. {:pattern (P.unread (P.keys c s ck sk) (k w))} P.unread (P.keys c s ck sk) (k w))))
      by (FStar.Tactics.trefl ()) in
  FStar.Classical.forall_intro_2 one

private let positive (limit:nat) : Lemma (0.0R <=. collision limit) =
  W.point_mass_bounds 256; assert (0.0R <=. of_int limit)

private let pair_bound (#a:Type0) (c:A.client) (s:A.server) (k j:unit -> I.program a)
  (u:F.state{G.vacant c s u}) (test:a -> A.test) (fuel limit:nat) :
  Lemma (requires k () == O.Call (F.Fresh s) j /\ I.usable c s (O.Call (F.Fresh c) k) fuel /\ Ref.size u + fuel <= limit)
    (ensures (let code = O.Call (F.Fresh c) k in let x = T.game c s test code u in let y = T.game c s (T.random test) code u in
      x <=. y +. collision limit /\ y <=. x +. collision limit)) =
  rest c s (F.Fresh c) k () fuel; rest c s (F.Fresh s) j () fuel;
  paired c s k j test u; paired c s k j (T.random test) u; G.joint c s u (j ()) fuel test;
  W.point_mass_bounds 256; assert (of_int (Ref.size u + fuel) <=. of_int limit)

let charge (#a:Type0) (#c:A.client) (#s:A.server) (limit:nat) (z:E.result (I.cut c s a & F.state)) =
  collision limit +. D.indicator residual z

private let leaf (#a:Type0) (c:A.client) (s:A.server) (test:a -> A.test) (limit:nat)
  (z:E.result (I.cut c s a & F.state){Ho.outcome (I.remaining limit) z /\ Ho.outcome (fun _ u -> G.vacant c s u) z}) :
  Lemma (let x = Ch.honest_score c s test z in let y = Ch.honest_score c s (T.random test) z in
    x <=. y +. charge limit z /\ y <=. x +. charge limit z) =
  positive limit;
  match z with
  | E.Win | E.Normal (I.Done _,_) -> ()
  | E.Normal (I.First q k,u) ->
    match q with
    | F.Read _ | F.Chosen _ _ -> ()
    | F.Fresh h ->
      assert (h == c \/ h == s);
      range c s test (O.Call (F.Fresh h) k) u; range c s (T.random test) (O.Call (F.Fresh h) k) u;
      match k () with
      | O.Fail -> interrupted c s h k test u; interrupted c s h k (T.random test) u
      | O.Call (F.Fresh j) after ->
        if h = c && j = s then
          eliminate exists n. Ref.size u + n <= limit /\ I.usable c s (I.resume (I.First #c #s (F.Fresh h) k)) n
          with (pair_bound c s k after u test n limit)
      | _ -> ()

let bound (#a:Type0) (c:A.client) (s:A.server) (test:a -> A.test)
  (p:I.program a) (fuel:nat{I.usable c s p fuel}) (db:F.state{G.vacant c s db}) :
  Lemma (let x = T.game c s test p db in let y = T.game c s (T.random test) p db in
    let d = E.run (I.prefix c s p) F.step db in let loss = collision (Ref.size db + fuel) +. D.probability d residual in
    x <=. y +. loss /\ y <=. x +. loss) =
  let limit = Ref.size db + fuel in let prefix = I.prefix c s p in let d = E.run prefix F.step db in
  let ok = Ho.outcome (I.remaining #a #c #s limit) in let vacant = Ho.outcome #(I.cut c s a) (fun _ u -> G.vacant c s u) in
  I.vacant c s p db; I.accounting c s p db fuel limit; Ho.sound prefix F.step (I.remaining limit) db;
  D.supported_conj d ok vacant;
  let x = Ch.honest_score c s test in let y = Ch.honest_score c s (T.random test) in let err = charge #a #c #s limit in
  FStar.Classical.forall_intro (leaf c s test limit);
  D.supported_mono d (fun z -> ok z /\ vacant z) (fun z -> x z <=. y z +. err z); D.expect_mono d x (fun z -> y z +. err z);
  D.supported_mono d (fun z -> ok z /\ vacant z) (fun z -> y z <=. x z +. err z); D.expect_mono d y (fun z -> x z +. err z);
  D.expect_add d x err; D.expect_add d y err;
  let cost = collision limit in positive limit;
  D.expect_add d (fun _ -> cost) (D.indicator residual);
  D.expect_ext d err (fun z -> cost +. D.indicator residual z);
  Atlas.KeySchedule.EntropyFactor.constant d cost; D.expect_bounds d (fun _ -> 1.0R);
  assert (D.expect d (fun _ -> cost) <=. cost);
  Ch.origin c s p test db; Ch.origin c s p (T.random test) db

module QC = Atlas.KeySchedule.ActiveAppQueryCost
module Frame = Atlas.KeySchedule.ActiveAppSimulatorFrame
module Sim = TLS.OutputSimulator
module CT = SSProve.Context

let core (#a:Type0) (pr:TLS.Crypto.primitives) (dh:TLS.Core.dh) (l limit:nat) (parse:TLS.Check.transcript)
  (c:A.client) (s:A.server) (p:O.code TLS.Core.request TLS.Core.response a) (fuel:nat{Q.bounded p fuel})
  (st:Sim.state) (test:E.result (a & Sim.state) -> A.test) :
  Lemma (requires forall ck sk. Frame.unread (P.keys c s ck sk) p)
    (ensures (let code = CT.reduce p (F.implementation (Sim.simulate pr dh l limit parse)) st in
      let d = E.run (I.prefix c s code) F.step F.initial in
      let loss = collision (QC.output_budget fuel) +. D.probability d residual in
      let x = T.game c s test code F.initial in let y = T.game c s (T.random test) code F.initial in
      x <=. y +. loss /\ y <=. x +. loss)) =
  let sim = Sim.simulate pr dh l limit parse in let code = CT.reduce p (F.implementation sim) st in
  QC.reduce pr dh l limit parse p fuel st;
  FStar.Classical.forall_intro_2 (fun ck sk -> Frame.reduce (P.keys c s ck sk) sim p st);
  Slots.coherent_initial (); assert (Ref.size F.initial == 0);
  bound c s test code (QC.output_budget fuel) F.initial
