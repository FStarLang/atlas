module Atlas.KeySchedule.ActivePairRefreshWait

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActivePairInterleaving
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module One = Atlas.KeySchedule.ActivePairStartupCommit

#set-options "--z3rlimit 10"

noeq type boundary (s:Type0) =
  | Ended : N.world s -> boundary s
  | ClientDrive : N.world s -> offered:nat -> cap:nat -> gap:nat -> remaining:nat -> boundary s
  | Guessed : N.world s -> option N.action -> remaining:nat -> boundary s

private let previous (skip:nat) = if skip = 0 then 0 else skip-1

let advance (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (w:N.world s) (skip remaining:nat)
  (next:N.world s -> D.dist (boundary s)) (choice:option N.action) =
  if skip = 0 then D.Return (Guessed w choice remaining) else
  match choice with
  | None -> D.Return (Ended w)
  | Some act -> match act with
    | N.Drive i offered cap -> if I.target (One.mask client) w act
      then D.Return (ClientDrive w offered cap (skip-1) remaining) else D.bind (N.step b k w act) next
    | _ -> D.bind (N.step b k w act) next

let rec until (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (w:N.world s) : Tot (D.dist (boundary s)) (decreases fuel) =
  if fuel = 0 then D.Return (Ended w) else
  D.bind (a w.public_log) (advance client b k w skip (fuel-1) (until client b k a (previous skip) (fuel-1)))

let resume (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy) (z:boundary s) =
  match z with
  | Ended w -> D.Return w
  | ClientDrive w offered cap _ remaining -> N.follow b k w (N.interact b k a remaining) (Some (N.Drive client offered cap))
  | Guessed w ch remaining -> N.follow b k w (N.interact b k a remaining) ch

let unfold_until (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip:nat) (fuel:pos) (w:N.world s) : Lemma (until client b k a skip fuel w ==
    D.bind (a w.public_log) (advance client b k w skip (fuel-1) (until client b k a (previous skip) (fuel-1)))) =
  assert_norm (until client b k a skip fuel w == (if fuel = 0 then D.Return (Ended w) else
    D.bind (a w.public_log) (advance client b k w skip (fuel-1) (until client b k a (previous skip) (fuel-1)))))

let rec exact (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (w:N.world s) : Lemma
  (D.bind (until client b k a skip fuel w) (resume client b k a) == N.interact b k a fuel w) (decreases fuel) =
  if fuel > 0 then (
    N.scheduled_round b k a fuel w; unfold_until client b k a skip fuel w;
    let r = fuel-1 in let next = until client b k a (previous skip) r in
    let at = advance client b k w skip r next in let go = resume client b k a in
    let run = N.interact b k a r in let follow = N.follow b k w run in
    let one (ch:option N.action) : Lemma (D.bind (at ch) go == follow ch) =
      if skip > 0 then match ch with | None -> () | Some act ->
      if I.target (One.mask client) w act then (match act with | N.Drive i _ _ -> assert (i == client) | _ -> false_elim ())
      else (
        let d = N.step b k w act in
        (match act with | N.Drive _ _ _ | _ -> assert (at ch == D.bind d next));
        FStar.Classical.forall_intro (exact client b k a (skip-1) r);
        D.bind_assoc d next go; D.bind_ext d (fun v -> D.bind (next v) go) run) in
    FStar.Classical.forall_intro one;
    D.bind_assoc (a w.public_log) at go; D.bind_ext (a w.public_log) (fun ch -> D.bind (at ch) go) follow)

let related (#s:Type0) (client:N.sid) (x y:boundary s) =
  match x,y with
  | Ended w,Ended u -> I.agrees (One.mask client) w u
  | ClientDrive w o c g r,ClientDrive u p d h t -> I.agrees (One.mask client) w u /\ o == p /\ c == d /\ g == h /\ r == t
  | Guessed w ch r,Guessed u other t -> I.agrees (One.mask client) w u /\ ch == other /\ r == t
  | _ -> False

private let rec equal (#s:Type0) (d:D.dist s) (l r:s -> GTot real) :
  Lemma (requires forall x. l x == r x) (ensures G.expect d l == G.expect d r) (decreases d) =
  match d with | D.Choice a b | D.Weighted _ a b -> equal a l r; equal b l r | _ -> ()

let rec masked (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (w u:N.world s) (l r:boundary s -> GTot real) :
  Lemma (requires I.agrees (One.mask client) w u /\ (forall x y. related client x y ==> l x == r y))
    (ensures G.expect (until client b k a skip fuel w) l == G.expect (until client b k a skip fuel u) r) (decreases fuel) =
  if fuel = 0 then assert (related client (Ended w) (Ended u)) else (
    let n = fuel-1 in let mask = One.mask client in let next = until client b k a (previous skip) n in
    let x = advance client b k w skip n next in let y = advance client b k u skip n next in
    let left ch = G.expect (x ch) l in let right ch = G.expect (y ch) r in
    let lhs v = G.expect (next v) l in let rhs v = G.expect (next v) r in
    let ih v z : Lemma (I.agrees mask v z ==> lhs v == rhs z) =
      if I.agrees mask v z then masked client b k a (previous skip) n v z l r in
    FStar.Classical.forall_intro_2 ih;
    let one (ch:option N.action) : Lemma (left ch == right ch) =
      if skip = 0 then assert (related client (Guessed w ch n) (Guessed u ch n)) else
      match ch with | None -> assert (related client (Ended w) (Ended u)) | Some act ->
      if I.target mask w act then (match act with | N.Drive i o c ->
        assert (I.slot (mask i) (w.at i) (u.at i));
        assert (I.target mask u act);
        assert (related client (ClientDrive w o c (skip-1) n) (ClientDrive u o c (skip-1) n))
       | _ -> false_elim ())
      else (
        I.ordinary mask b k w u act lhs rhs;
        (match act with | N.Drive _ _ _ | _ -> assert (x ch == D.bind (N.step b k w act) next /\ y ch == D.bind (N.step b k u act) next));
        G.bind (N.step b k w act) next l; G.bind (N.step b k u act) next r) in
    FStar.Classical.forall_intro one;
    unfold_until client b k a skip fuel w; unfold_until client b k a skip fuel u;
    let choices = a w.public_log in
    G.bind choices x l; G.bind choices y r; equal choices left right)

module Mon = Atlas.KeySchedule.ActivePairMonitorErase

let erase (#s:Type0) (z:boundary s) =
  match z with | Ended w -> Ended (Mon.erase w)
  | ClientDrive w o c g r -> ClientDrive (Mon.erase w) o c g r
  | Guessed w ch r -> Guessed (Mon.erase w) ch r

module Pair = Atlas.KeySchedule.ActivePairFlightSuffix

let visible (#s:Type0) (client:N.sid) (blank:s) (z:boundary s) =
  let table (w:N.world s) = Pair.table client client blank (Mon.erase w) in
  match z with | Ended w -> Ended (table w)
  | ClientDrive w o c g r -> ClientDrive (table w) o c g r
  | Guessed w ch r -> Guessed (table w) ch r

private let visible_agrees (#s:Type0) (client:N.sid) (blank:s) (w u:N.world s) :
  Lemma (requires I.agrees (One.mask client) w u)
    (ensures Pair.table client client blank (Mon.erase w) == Pair.table client client blank (Mon.erase u)) =
  let one (i:N.sid) : Lemma (I.slot (Pair.pair client client i) (w.at i) (u.at i)) =
    assert (I.slot (One.mask client i) (w.at i) (u.at i)) in
  FStar.Classical.forall_intro one;
  Pair.table_equal client client blank (Mon.erase w) (Mon.erase u)

let rec monitor (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (w u:N.world s) (l r:boundary s -> GTot real) :
  Lemma (requires Mon.erase w == Mon.erase u /\ (forall x y. erase x == erase y ==> l x == r y))
    (ensures G.expect (until client b k a skip fuel w) l == G.expect (until client b k a skip fuel u) r) (decreases fuel) =
  if fuel = 0 then assert (erase (Ended w) == erase (Ended u)) else (
    let n = fuel-1 in let next = until client b k a (previous skip) n in
    let x = advance client b k w skip n next in let y = advance client b k u skip n next in
    let left ch = G.expect (x ch) l in let right ch = G.expect (y ch) r in
    let lhs v = G.expect (next v) l in let rhs v = G.expect (next v) r in
    let ih v z : Lemma (Mon.erase v == Mon.erase z ==> lhs v == rhs z) =
      if Mon.erase v == Mon.erase z then monitor client b k a (previous skip) n v z l r in
    FStar.Classical.forall_intro_2 ih;
    let one (ch:option N.action) : Lemma (left ch == right ch) =
      if skip = 0 then assert (erase (Guessed w ch n) == erase (Guessed u ch n)) else
      match ch with | None -> assert (erase (Ended w) == erase (Ended u)) | Some act ->
      if I.target (One.mask client) w act then (match act with | N.Drive _ o c ->
        assert (erase (ClientDrive w o c (skip-1) n) == erase (ClientDrive u o c (skip-1) n))
       | _ -> false_elim ())
      else (
        Mon.step b k w u act lhs rhs;
        (match act with | N.Drive _ _ _ | _ -> assert (x ch == D.bind (N.step b k w act) next /\ y ch == D.bind (N.step b k u act) next));
        G.bind (N.step b k w act) next l; G.bind (N.step b k u act) next r) in
    FStar.Classical.forall_intro one;
    unfold_until client b k a skip fuel w; unfold_until client b k a skip fuel u;
    let choices = a w.public_log in G.bind choices x l; G.bind choices y r; equal choices left right)

let observed (#s:Type0) (client:N.sid) (blank:s) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (w u:N.world s) (test:boundary s -> GTot real) :
  Lemma (requires I.agrees (One.mask client) (Mon.erase w) u)
    (ensures (let obs z = test (visible client blank z) in
      G.expect (until client b k a skip fuel w) obs == G.expect (until client b k a skip fuel u) obs)) =
  let obs (z:boundary s) = test (visible client blank z) in
  let same (x y:boundary s) : Lemma (related client x y ==> obs x == obs y) =
    if related client x y then match x,y with
      | Ended w,Ended u | ClientDrive w _ _ _ _,ClientDrive u _ _ _ _
      | Guessed w _ _,Guessed u _ _ -> visible_agrees client blank w u
      | _,_ -> false_elim () in
  let clear (x y:boundary s) : Lemma (erase x == erase y ==> obs x == obs y) =
    match x,y with | Ended _,Ended _ | ClientDrive _ _ _ _ _,ClientDrive _ _ _ _ _
    | Guessed _ _ _,Guessed _ _ _ | _,_ -> () in
  FStar.Classical.forall_intro_2 same; FStar.Classical.forall_intro_2 clear;
  monitor client b k a skip fuel w (Mon.erase w) obs obs;
  masked client b k a skip fuel (Mon.erase w) u obs obs
