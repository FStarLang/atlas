module Atlas.KeySchedule.ActiveAppReachableCells

module D = SSProve.Distribution
module B = Atlas.KeySchedule.ActiveAppBackedWalk
module R = Atlas.KeySchedule.ActiveAppReplayDomain
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveAppController
module O = Atlas.KeySchedule.ActiveAppOriginWalk
module Chain = Atlas.KeySchedule.ActiveSessionChain
module ST = Atlas.KeySchedule.ActiveSeedTable
module Proj = Atlas.KeySchedule.ActiveTraceProjection

// The public allocation log bounds the indices consulted by writer replay.
// Compare only those cells, not functions in the private scheduler world.
// The recorded startup offers are public chronology and must agree too.
// Acceptance is a proof device on the native marginal, so it may also compare
// every allocated cell, the client scalars issued so far, and the server
// arrival journal read by the flight controller.
private let same (a b:option (N.cell Ep.local)) : r:bool{r <==> a == b} =
  match a,b with | None,None -> true | Some a,Some b ->
    a.N.side = b.N.side && a.N.intended = b.N.intended && a.N.pending = b.N.pending && a.N.live = b.N.live &&
    a.N.local.Ep.conn = b.N.local.Ep.conn && a.N.local.Ep.pc = b.N.local.Ep.pc &&
    a.N.local.Ep.ahead = b.N.local.Ep.ahead && a.N.local.Ep.physical = b.N.local.Ep.physical
  | _ -> false

let matches (x y:T.state Ep.local) =
  x.world.public_log = y.world.public_log &&
  Atlas.KeySchedule.ActiveAppStartupLedger.offers_at x.past = Atlas.KeySchedule.ActiveAppStartupLedger.offers_at y.past &&
  R.all (R.limit x.world.public_log) (fun id -> same (x.world.at id) (y.world.at id)) &&
  x.world.next = y.world.next && R.all x.world.next (fun id -> same (x.world.at id) (y.world.at id)) &&
  ST.seeds (Proj.trace Ep.project x.past) = ST.seeds (Proj.trace Ep.project y.past) &&
  Atlas.KeySchedule.ActiveAppFlightPlan.journal_at x.past = Atlas.KeySchedule.ActiveAppFlightPlan.journal_at y.past

let at (x:T.state Ep.local) (y:T.state Ep.local{matches x y}) (id:nat{id < R.limit x.world.public_log}) :
  Lemma (x.world.at id == y.world.at id) =
  let _ = R.all (R.limit x.world.public_log) (fun i -> same (x.world.at i) (y.world.at i)) in
  assert (same (x.world.at id) (y.world.at id))

let cell (x:T.state Ep.local) (y:T.state Ep.local{matches x y}) (id:nat) :
  Lemma (x.world.at id == y.world.at id) =
  if id < x.world.next then (
    let _ = R.all x.world.next (fun i -> same (x.world.at i) (y.world.at i)) in
    assert (same (x.world.at id) (y.world.at id)))
  else (assert (Chain.slot x.world x.past id); assert (Chain.slot y.world y.past id))

private let rec any (#a:Type0) (p:a -> Tot bool) (d:D.dist a) : Tot bool (decreases d) =
  match d with | D.Abort -> false | D.Return x -> p x | D.Choice l r | D.Weighted _ l r -> any p l || any p r

private let rec sound (#a:Type0) (d:D.dist a) (p:a -> Tot bool) (ok:a -> prop) :
  Lemma (requires D.supported d ok /\ any p d)
    (ensures exists x. p x /\ ok x) (decreases d) =
  match d with | D.Abort -> () | D.Return x -> introduce exists y. p y /\ ok y with x and ()
  | D.Choice l r | D.Weighted _ l r -> if any p l then sound l p ok else sound r p ok

private let rec included (#a:Type0) (eq:(f:(a -> a -> Tot bool){forall x. f x x})) (d:D.dist a) :
  Lemma (ensures D.supported d (fun y -> any (fun x -> eq x y) d)) (decreases d) =
  match d with | D.Abort | D.Return _ -> () | D.Choice l r | D.Weighted _ l r ->
    included eq l; included eq r;
    D.supported_mono l (fun y -> any (fun x -> eq x y) l) (fun y -> any (fun x -> eq x y) d);
    D.supported_mono r (fun y -> any (fun x -> eq x y) r) (fun y -> any (fun x -> eq x y) d)

let domain (e:C.setup) (ok:T.state Ep.local -> prop)
  (start:(unit -> Lemma (ok (fst (fst (O.initial e))))))
  (round:(st:T.state Ep.local{ok st} -> a:N.action -> Lemma (D.supported (T.step e.limits e.kernel st a) ok)))
  (transfer:(x:T.state Ep.local{ok x} -> y:T.state Ep.local{matches x y} -> Lemma (ok y))) :
  v:B.domain e{v.ok == ok /\ (forall s. v.B.hold s)} =
  let accept (st:T.state Ep.local{ok st}) (a:N.action) (y:T.state Ep.local) :
    b:bool{(b ==> ok y) /\ b == any (fun x -> matches x y) (T.step e.limits e.kernel st a)} =
    let d = T.step e.limits e.kernel st a in let p x = matches x y in
    let b = any p d in
    if b then (round st a; sound d p ok;
      eliminate exists x. p x /\ ok x with (transfer x y)); b in
  let supported (st:T.state Ep.local{ok st}) (a:N.action) :
    Lemma (D.supported (T.step e.limits e.kernel st a) (fun u -> accept st a u)) =
    let d = T.step e.limits e.kernel st a in
    let refl (x:T.state Ep.local) : Lemma (matches x x) =
      let _ = R.all (R.limit x.world.public_log) (fun id -> same (x.world.at id) (x.world.at id)) in
      let _ = R.all x.world.next (fun id -> same (x.world.at id) (x.world.at id)) in () in
    FStar.Classical.forall_intro refl; included matches d;
    D.supported_mono d (fun y -> any (fun x -> matches x y) d) (fun y -> accept st a y) in
  {B.ok=ok;start=start;accepts=accept;round=supported;
   hold=(fun _ -> true);hold_start=(fun () -> ());hold_quiet=(fun _ _ -> ());
   tag=(fun _ _ -> false);tag_step=(fun _ _ _ _ -> ());
   full=(fun _ _ -> true);full_start=(fun () -> ())}
