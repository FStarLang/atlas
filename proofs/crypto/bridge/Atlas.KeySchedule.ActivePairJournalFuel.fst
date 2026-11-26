module Atlas.KeySchedule.ActivePairJournalFuel

module J = Atlas.KeySchedule.ActivePairJournalCut
module I = Atlas.KeySchedule.ActivePairInterleaving
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module D = SSProve.Distribution
module L = FStar.List.Tot

#set-options "--z3rlimit 10"

// The selected action is already charged but its journal tick is not
// recorded until the drive is resumed.
let fits (#s:Type0) (limit:nat) (cut:J.boundary s) : prop = match cut with
  | J.Ended st -> L.length st.past <= limit
  | J.DriveAt st _ _ _ r -> L.length st.past + 1 + r == limit

private let tick (old fresh fuel rest:nat) :
  Lemma (requires fresh == 1+old /\ fuel > 0 /\ rest == fuel-1) (ensures fresh+rest == old+fuel) = ()

let rec accounting (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (fuel:nat) (st:T.state s) :
  Lemma (D.supported (J.until mask b k a fuel st) (fits (L.length st.past + fuel))) (decreases fuel) =
  if fuel > 0 then (
    let r = fuel-1 in let next = J.until mask b k a r in let pred = fits (L.length st.past + fuel) in
    let cut = J.advance mask b k st r next in
    let one (c:option N.action) : Lemma (D.supported (cut c) pred) =
      match c with | None -> () | Some act ->
      if I.target mask st.world act then (match act with | N.Drive _ _ _ -> () | _ -> false_elim ())
      else (
        let d = T.step b k st act in
        let sub (x:T.state s) : Lemma (L.length x.past == 1+L.length st.past ==> D.supported (next x) pred) =
          if L.length x.past = 1+L.length st.past then (
            tick (L.length st.past) (L.length x.past) fuel r;
            accounting mask b k a r x) in
        FStar.Classical.forall_intro sub;
        D.supported_mono d (fun x -> L.length x.past == 1+L.length st.past) (fun x -> D.supported (next x) pred);
        D.supported_bind d next pred;
        match act with | N.Drive _ _ _ | _ -> ()) in
    J.unfold_until mask b k a fuel st; FStar.Classical.forall_intro one;
    D.supported_all (a st.world.public_log) (fun c -> D.supported (cut c) pred);
    D.supported_bind (a st.world.public_log) cut pred)

let smaller (#s:Type0) (fuel:nat) (cut:J.boundary s) : prop =
  match cut with | J.Ended _ -> True | J.DriveAt _ _ _ _ r -> r < fuel

let rec decreases_at_drive (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (fuel:nat) (st:T.state s) : Lemma (D.supported (J.until mask b k a fuel st) (smaller fuel)) (decreases fuel) =
  if fuel > 0 then (
    let r = fuel-1 in let next = J.until mask b k a r in let cut = J.advance mask b k st r next in
    let one (c:option N.action) : Lemma (D.supported (cut c) (smaller fuel)) =
      match c with | None -> () | Some act ->
      if I.target mask st.world act then (match act with | N.Drive _ _ _ -> () | _ -> false_elim ()) else (
        let sub (x:T.state s) : Lemma (D.supported (next x) (smaller fuel)) =
          decreases_at_drive mask b k a r x;
          let weaken (z:J.boundary s) : Lemma (smaller r z ==> smaller fuel z) =
            match z with | J.Ended _ | J.DriveAt _ _ _ _ _ -> () in
          FStar.Classical.forall_intro weaken; D.supported_mono (next x) (smaller r) (smaller fuel) in
        let d = T.step b k st act in FStar.Classical.forall_intro sub;
        D.supported_all d (fun x -> D.supported (next x) (smaller fuel));
        D.supported_bind d next (smaller fuel);
        match act with | N.Drive _ _ _ | _ -> ()) in
    J.unfold_until mask b k a fuel st; FStar.Classical.forall_intro one;
    D.supported_all (a st.world.public_log) (fun c -> D.supported (cut c) (smaller fuel));
    D.supported_bind (a st.world.public_log) cut (smaller fuel))

let rec run (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (rounds fuel:nat) (st:T.state s) : Tot (D.dist (T.state s)) (decreases rounds) =
  if rounds = 0 then D.Return st else
  D.bind (J.until mask b k a fuel st) (fun cut -> match cut with | J.Ended x -> D.Return x
    | J.DriveAt x i o c r -> D.bind (T.step b k x (N.Drive i o c)) (run mask b k a (rounds-1) r))

private let rec bind_on (#s #t:Type0) (d:D.dist s) (k j:s -> D.dist t) :
  Lemma (requires D.supported d (fun v -> k v == j v))
    (ensures D.bind d k == D.bind d j) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> bind_on l k j; bind_on r k j

let rec exact (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (rounds:nat) (fuel:nat{fuel <= rounds}) (st:T.state s) :
  Lemma (run mask b k a rounds fuel st == T.run b k a fuel st) (decreases rounds) =
  if rounds > 0 then (
    let d = J.until mask b k a fuel st in let next (cut:J.boundary s) = match cut with
      | J.Ended x -> D.Return x | J.DriveAt x i o c r ->
        D.bind (T.step b k x (N.Drive i o c)) (run mask b k a (rounds-1) r) in
    let go = J.resume b k a in
    let one (cut:J.boundary s) : Lemma (smaller fuel cut ==> next cut == go cut) =
      match cut with | J.Ended _ -> () | J.DriveAt x i o c r ->
      if r < fuel then (
        FStar.Classical.forall_intro (exact mask b k a (rounds-1) r);
        D.bind_ext (T.step b k x (N.Drive i o c)) (run mask b k a (rounds-1) r) (T.run b k a r)) in
    decreases_at_drive mask b k a fuel st; FStar.Classical.forall_intro one;
    D.supported_mono d (smaller fuel) (fun cut -> next cut == go cut);
    bind_on d next go; J.exact mask b k a fuel st;
    assert (run mask b k a rounds fuel st ==
      (if rounds = 0 then D.Return st else
        D.bind (J.until mask b k a fuel st) (fun cut -> match cut with | J.Ended x -> D.Return x
          | J.DriveAt x i o c r -> D.bind (T.step b k x (N.Drive i o c)) (run mask b k a (rounds-1) r))))
      by (FStar.Tactics.trefl ()))
