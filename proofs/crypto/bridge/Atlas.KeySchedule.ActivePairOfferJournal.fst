module Atlas.KeySchedule.ActivePairOfferJournal

module W = Atlas.KeySchedule.ActivePairRefreshWait
module T = Atlas.KeySchedule.ActiveChronology
module I = Atlas.KeySchedule.ActivePairInterleaving
module S = Atlas.KeySchedule.ActivePairStartupCommit
module N = Atlas.KeySchedule.ActiveHandshake
module D = SSProve.Distribution
module L = FStar.List.Tot
module Cut = Atlas.KeySchedule.ActivePairJournalCut
module Chain = Atlas.KeySchedule.ActiveSessionChain

#set-options "--z3rlimit 10"

noeq type boundary (s:Type0) =
  | Ended : T.state s -> boundary s
  | Drive : T.state s -> nat -> nat -> nat -> nat -> boundary s
  | Guess : T.state s -> option N.action -> nat -> boundary s

let project (#s:Type0) (z:boundary s) = match z with
  | Ended st -> W.Ended st.world
  | Drive st o c g r -> W.ClientDrive st.world o c g r
  | Guess st ch r -> W.Guessed st.world ch r

let advance (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (st:T.state s) (skip r:nat)
  (next:T.state s -> D.dist (boundary s)) (ch:option N.action) =
  if skip = 0 then D.Return (Guess st ch r) else match ch with | None -> D.Return (Ended st)
  | Some act -> match act with | N.Drive i o c ->
    if I.target (S.mask client) st.world act then D.Return (Drive st o c (skip-1) r) else D.bind (T.step b k st act) next
    | _ -> D.bind (T.step b k st act) next

let rec until (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (st:T.state s) : Tot (D.dist (boundary s)) (decreases fuel) =
  if fuel = 0 then D.Return (Ended st) else
  D.bind (a st.world.public_log) (advance client b k st skip (fuel-1) (until client b k a (if skip = 0 then 0 else skip-1) (fuel-1)))

let resume (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy) (z:boundary s) =
  match z with | Ended st -> D.Return st
  | Drive st o c _ r -> T.follow b k st (T.run b k a r) (Some (N.Drive client o c))
  | Guess st ch r -> T.follow b k st (T.run b k a r) ch

let rec exact (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (st:T.state s) :
  Lemma (D.bind (until client b k a skip fuel st) (resume client b k a) == T.run b k a fuel st /\
    D.map project (until client b k a skip fuel st) == W.until client b k a skip fuel st.world) (decreases fuel) =
  if fuel > 0 then (
    let r = fuel-1 in let gap = if skip = 0 then 0 else skip-1 in
    let next = until client b k a gap r in let plain = W.until client b k a gap r in
    let at = advance client b k st skip r next in let shadow = W.advance client b k st.world skip r plain in
    let run = T.run b k a r in let go = resume client b k a in let follow = T.follow b k st run in
    let ret (z:boundary s) = D.Return (project z) in let world (u:T.state s) : D.dist (N.world s) = D.Return u.world in
    let choices = a st.world.public_log in
    T.unfold_run b k a fuel st; W.unfold_until client b k a skip fuel st.world;
    assert_norm (until client b k a skip fuel st == (if fuel = 0 then D.Return (Ended st) else D.bind choices at));
    let one (ch:option N.action) : Lemma (D.bind (at ch) go == follow ch /\ D.bind (at ch) ret == shadow ch) =
      if skip > 0 then match ch with | None -> () | Some act ->
      if I.target (S.mask client) st.world act then
        (match act with | N.Drive i _ _ -> assert (i == client) | _ -> false_elim ())
      else (
        let d = T.step b k st act in
        (match act with | N.Drive _ _ _ | _ -> assert (at ch == D.bind d next /\ shadow ch == D.bind (N.step b k st.world act) plain));
        FStar.Classical.forall_intro (exact client b k a gap r);
        D.bind_assoc d next go; D.bind_ext d (fun u -> D.bind (next u) go) run;
        D.bind_assoc d next ret; D.bind_assoc d world plain;
        D.bind_ext d (fun u -> D.bind (next u) ret) (fun u -> D.bind (world u) plain)) in
    FStar.Classical.forall_intro one;
    D.bind_assoc choices at go; D.bind_ext choices (fun ch -> D.bind (at ch) go) follow;
    D.bind_assoc choices at ret; D.bind_ext choices (fun ch -> D.bind (at ch) ret) shadow)

let fits (#s:Type0) (at limit:nat) (z:boundary s) = match z with
  | Ended st -> L.length st.past <= at /\ L.length st.past <= limit
  | Drive st _ _ gap r -> L.length st.past + 1 + gap == at /\ L.length st.past + 1 + r == limit
  | Guess st _ r -> L.length st.past == at /\ L.length st.past + 1 + r == limit

let state_at (#s:Type0) (z:boundary s) = match z with
  | Ended st | Guess st _ _ | Drive st _ _ _ _ -> st

let rec preserve (#s:Type0) (inv:T.state s -> prop) (client:N.sid) (b:N.limits)
  (k:N.kernel s) (a:N.strategy) (skip fuel:nat) (st:T.state s{inv st}) :
  Lemma (requires forall u act. inv u ==> D.supported (T.step b k u act) inv)
    (ensures D.supported (until client b k a skip fuel st) (fun z -> inv (state_at z))) (decreases fuel) =
  if fuel > 0 then (
    let r = fuel-1 in let gap = if skip = 0 then 0 else skip-1 in
    let next = until client b k a gap r in let at = advance client b k st skip r next in
    let choices = a st.world.public_log in let ok z = inv (state_at z) in
    assert_norm (until client b k a skip fuel st == (if fuel = 0 then D.Return (Ended st) else D.bind choices at));
    let one ch : Lemma (D.supported (at ch) ok) =
      if skip > 0 then match ch with | None -> () | Some act ->
        if I.target (S.mask client) st.world act then (match act with | N.Drive _ _ _ | _ -> ()) else (
          let d = T.step b k st act in
          (match act with | N.Drive _ _ _ | _ -> assert (at ch == D.bind d next));
          eliminate forall u e. inv u ==> D.supported (T.step b k u e) inv with st act;
          let sub mid : Lemma (inv mid ==> D.supported (next mid) ok) =
            if inv mid then preserve inv client b k a gap r mid in
          FStar.Classical.forall_intro sub;
          D.supported_mono d inv (fun mid -> D.supported (next mid) ok); D.supported_bind d next ok) in
    FStar.Classical.forall_intro one; D.supported_all choices (fun ch -> D.supported (at ch) ok);
    D.supported_bind choices at ok)

let holds (#s:Type0) (i:N.sid) (st:T.state s) (z:boundary s) =
  Cut.last i (state_at z) == Cut.last i st /\
  (match z with | Drive u o c _ _ -> I.target (S.mask i) u.world (N.Drive i o c) | _ -> True)

let rec frame (#s:Type0) (i:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (st:T.state s) :
  Lemma (D.supported (until i b k a skip fuel st) (holds i st)) (decreases fuel) =
  if fuel > 0 then (
    let r = fuel-1 in let g = if skip = 0 then 0 else skip-1 in
    let next = until i b k a g r in let at = advance i b k st skip r next in
    let ok = holds i st in let choices = a st.world.public_log in
    assert_norm (until i b k a skip fuel st == (if fuel = 0 then D.Return (Ended st) else D.bind choices at));
    let one (ch:option N.action) : Lemma (D.supported (at ch) ok) =
      if skip > 0 then match ch with | None -> () | Some act ->
      if I.target (S.mask i) st.world act then (match act with | N.Drive j _ _ -> assert (i == j) | _ -> false_elim ())
      else (
        let d = T.step b k st act in Cut.ordinary (S.mask i) i b k st act;
        let sub (u:T.state s) : Lemma (Cut.last i u == Cut.last i st ==> D.supported (next u) ok) =
          if Cut.last i u == Cut.last i st then (
            frame i b k a g r u;
            let weaken (z:boundary s) : Lemma (holds i u z ==> ok z) = () in
            FStar.Classical.forall_intro weaken; D.supported_mono (next u) (holds i u) ok) in
        FStar.Classical.forall_intro sub;
        D.supported_mono d (fun u -> Cut.last i u == Cut.last i st) (fun u -> D.supported (next u) ok);
        D.supported_bind d next ok; match act with | N.Drive _ _ _ | _ -> ()) in
    FStar.Classical.forall_intro one; D.supported_all choices (fun ch -> D.supported (at ch) ok);
    D.supported_bind choices at ok)

// Disconnect may clear the live bit but cannot change the allocated endpoint.
let retained (#s:Type0) (i:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (st:T.state s) (ep:s) :
  Lemma (requires (match Cut.last i st with | Some (N.Client,_,x,_) -> ep == x | _ -> False))
    (ensures D.supported (until i b k a skip fuel st) (fun z ->
      match (state_at z).world.at i with | None -> False | Some c ->
        c.side == N.Client /\ c.local == ep /\ (Drive? z ==> c.live))) =
  frame i b k a skip fuel st;
  let ok (z:boundary s) = match (state_at z).world.at i with | None -> False | Some c ->
    c.side == N.Client /\ c.local == ep /\ (Drive? z ==> c.live) in
  let one (z:boundary s) : Lemma (holds i st z ==> ok z) =
    let u = state_at z in assert (Chain.slot u.world u.past i);
    match z with | Ended _ | Guess _ _ _ | Drive _ _ _ _ _ -> () in
  FStar.Classical.forall_intro one; D.supported_mono (until i b k a skip fuel st) (holds i st) ok

private let shift (before after:nat) (n:pos) (left:nat) :
  Lemma (requires after == 1+before /\ left == n-1) (ensures after+left == before+n) = ()

let rec ordinal (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (st:T.state s) :
  Lemma (D.supported (until client b k a skip fuel st) (fits (L.length st.past+skip) (L.length st.past+fuel)))
    (decreases fuel) =
  if fuel > 0 then (
    let r = fuel-1 in let gap = if skip = 0 then 0 else skip-1 in
    let next = until client b k a gap r in let at = advance client b k st skip r next in
    let ok = fits (L.length st.past+skip) (L.length st.past+fuel) in let choices = a st.world.public_log in
    assert_norm (until client b k a skip fuel st == (if fuel = 0 then D.Return (Ended st) else D.bind choices at));
    let one (ch:option N.action) : Lemma (D.supported (at ch) ok) =
      if skip > 0 then match ch with | None -> () | Some act ->
      if I.target (S.mask client) st.world act then (match act with | N.Drive _ _ _ | _ -> ()) else (
        let d = T.step b k st act in
        let sub (x:T.state s) : Lemma (L.length x.past == 1+L.length st.past ==> D.supported (next x) ok) =
          if L.length x.past = 1+L.length st.past then (
            shift (L.length st.past) (L.length x.past) skip gap;
            shift (L.length st.past) (L.length x.past) fuel r;
            ordinal client b k a gap r x) in
        FStar.Classical.forall_intro sub;
        D.supported_mono d (fun x -> L.length x.past == 1+L.length st.past) (fun x -> D.supported (next x) ok);
        D.supported_bind d next ok;
        match act with | N.Drive _ _ _ | _ -> ()) in
    FStar.Classical.forall_intro one; D.supported_all choices (fun ch -> D.supported (at ch) ok);
    D.supported_bind choices at ok)
