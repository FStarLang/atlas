module Atlas.KeySchedule.ActivePairOfferSplice

module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module J = Atlas.KeySchedule.ActivePairOfferJournal
module C = Atlas.KeySchedule.ActivePairCut
module I = Atlas.KeySchedule.ActivePairInterleaving
module S = Atlas.KeySchedule.ActivePairStartupCommit
module D = SSProve.Distribution

#set-options "--z3rlimit 10"

let to_guess (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy) (z:J.boundary s) =
  match z with
  | J.Ended st -> D.Return (C.Done st)
  | J.Guess st ch r -> D.Return (C.Pending st ch r)
  | J.Drive st o cap gap r -> D.bind (T.step b k st (N.Drive client o cap)) (C.before b k a gap r)

// A selected client drive may be replayed separately without changing the
// distribution at the guessed action, including its already sampled choice.
let rec splice (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (st:T.state s) :
  Lemma (D.bind (J.until client b k a skip fuel st) (to_guess client b k a) == C.before b k a skip fuel st)
    (decreases fuel) =
  if fuel > 0 then (
    let r = fuel-1 in let g = if skip = 0 then 0 else skip-1 in
    let next = J.until client b k a g r in let cut = C.before b k a g r in
    let at = J.advance client b k st skip r next in let go = to_guess client b k a in
    let step = C.branch b k a skip r st in
    let choices = a st.world.public_log in
    assert_norm (J.until client b k a skip fuel st == (if fuel = 0 then D.Return (J.Ended st) else D.bind choices at));
    C.stopped_round b k a skip fuel st;
    let one (ch:option N.action) : Lemma (D.bind (at ch) go == step ch) =
      if skip > 0 then match ch with | None -> () | Some act ->
        if I.target (S.mask client) st.world act then
          (match act with | N.Drive i _ _ -> assert (i == client) | _ -> false_elim ())
        else (
          let d = T.step b k st act in
          (match act with | N.Drive _ _ _ | _ -> assert (at ch == D.bind d next));
          FStar.Classical.forall_intro (splice client b k a g r);
          D.bind_assoc d next go; D.bind_ext d (fun u -> D.bind (next u) go) cut) in
    FStar.Classical.forall_intro one;
    D.bind_assoc choices at go; D.bind_ext choices (fun ch -> D.bind (at ch) go) step)

// Private proof journal only: neither endpoint history is passed to the attacker.
noeq type entry (s:Type0) = {before:T.state s; offered:nat; cap:nat; after:T.state s}
type path (s:Type0) = list (entry s) & C.boundary s
let finish (#s:Type0) (z:C.boundary s) : D.dist (path s) = D.Return ([],z)
let prepend (#s:Type0) (e:entry s) (p:path s) : path s = e::fst p,snd p
let forget (#s:Type0) (p:path s) = D.Return (snd p)

let record (#s:Type0) (next:T.state s -> D.dist (path s)) (w:T.state s) (o cap:nat) (u:T.state s) =
  D.map (prepend {before=w;offered=o;cap;after=u}) (next u)

let visit (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (skip:nat)
  (recur:(g:nat{g < skip} -> nat -> T.state s -> D.dist (path s))) (z:J.boundary s) : D.dist (path s) =
  match z with
  | J.Ended st -> finish (C.Done st)
  | J.Guess st ch r -> finish (C.Pending st ch r)
  | J.Drive st o cap g r ->
    if g >= skip then D.Abort else
    D.bind (T.step b k st (N.Drive client o cap)) (record (recur g r) st o cap)

let rec prefix (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (st:T.state s) : Tot (D.dist (path s)) (decreases skip) =
  D.bind (J.until client b k a skip fuel st) (visit client b k skip (fun g r -> prefix client b k a g r))

private let unfold_prefix (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (st:T.state s) :
  Lemma (prefix client b k a skip fuel st == D.bind (J.until client b k a skip fuel st)
    (visit client b k skip (fun g r -> prefix client b k a g r))) =
  assert_norm (prefix client b k a skip fuel st == D.bind (J.until client b k a skip fuel st)
    (visit client b k skip (fun g r -> prefix client b k a g r)))

private let rec bind_supported (#s #v:Type0) (d:D.dist s) (f g:s -> D.dist v) :
  Lemma (requires D.supported d (fun x -> f x == g x)) (ensures D.bind d f == D.bind d g) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> bind_supported l f g; bind_supported r f g | _ -> ()

private let rec erase_entry (#s:Type0) (e:entry s) (d:D.dist (path s)) :
  Lemma (D.bind (D.map (prepend e) d) forget == D.bind d forget) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> erase_entry e l; erase_entry e r | _ -> ()

private let rec gaps (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (st:T.state s) :
  Lemma (D.supported (J.until client b k a skip fuel st) (fun z -> match z with
    | J.Drive _ _ _ g _ -> g < skip | _ -> True)) (decreases fuel) =
  if fuel > 0 then (
    let r = fuel-1 in let g = if skip = 0 then 0 else skip-1 in
    let next = J.until client b k a g r in let at = J.advance client b k st skip r next in
    let ok (z:J.boundary s) : prop = match z with | J.Drive _ _ _ gap _ -> gap < skip | _ -> True in
    let choices = a st.world.public_log in
    assert_norm (J.until client b k a skip fuel st == (if fuel = 0 then D.Return (J.Ended st) else D.bind choices at));
    let one (ch:option N.action) : Lemma (D.supported (at ch) ok) =
      if skip > 0 then match ch with | None -> () | Some act ->
      if I.target (S.mask client) st.world act then (match act with | N.Drive _ _ _ | _ -> ())
      else (
        let sub (u:T.state s) : Lemma (D.supported (next u) ok) =
          gaps client b k a g r u;
          let small (z:J.boundary s) : prop = match z with | J.Drive _ _ _ gap _ -> gap < g | _ -> True in
          let weaken (z:J.boundary s) : Lemma (small z ==> ok z) = match z with | J.Drive _ _ _ _ _ | _ -> () in
          FStar.Classical.forall_intro weaken; D.supported_mono (next u) small ok in
        FStar.Classical.forall_intro sub;
        let d = T.step b k st act in D.supported_all d (fun u -> D.supported (next u) ok);
        D.supported_bind d next ok; match act with | N.Drive _ _ _ | _ -> ()) in
    FStar.Classical.forall_intro one; D.supported_all choices (fun ch -> D.supported (at ch) ok);
    D.supported_bind choices at ok)

let rec exact (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (st:T.state s) :
  Lemma (D.bind (prefix client b k a skip fuel st) forget == C.before b k a skip fuel st) (decreases skip) =
  let d = J.until client b k a skip fuel st in let go = to_guess client b k a in
  let f = visit client b k skip (fun g r -> prefix client b k a g r) in
  let ok (z:J.boundary s) : prop = match z with | J.Drive _ _ _ g _ -> g < skip | _ -> True in
  let one (z:J.boundary s) : Lemma (ok z ==> D.bind (f z) forget == go z) =
    match z with | J.Ended _ | J.Guess _ _ _ -> () | J.Drive w o cap g r -> if g < skip then (
      let note = record (prefix client b k a g r) w o cap in
      let sub (u:T.state s) : Lemma (D.bind (note u) forget == C.before b k a g r u) =
        erase_entry {before=w;offered=o;cap;after=u} (prefix client b k a g r u); exact client b k a g r u in
      FStar.Classical.forall_intro sub;
      let step = T.step b k w (N.Drive client o cap) in
      assert (f z == D.bind step note);
      assert (go z == D.bind step (C.before b k a g r));
      D.bind_assoc step note forget; D.bind_ext step (fun u -> D.bind (note u) forget) (C.before b k a g r)) in
  FStar.Classical.forall_intro one; gaps client b k a skip fuel st;
  D.supported_mono d ok (fun z -> D.bind (f z) forget == go z);
  bind_supported d (fun z -> D.bind (f z) forget) go;
  D.bind_assoc d f forget; splice client b k a skip fuel st;
  unfold_prefix client b k a skip fuel st

module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module G = Atlas.KeySchedule.ActiveGhostScore
module H = Atlas.KeySchedule.ActiveCollisionReport
module Auth = Atlas.KeySchedule.ActivePairAuthentication

let charge (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (hash:H.hash) (i j:nat) (p:path E.local) =
  C.charged b k a hash i j (snd p)

let score (client:N.sid) (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (hash:H.hash) (i j:nat{i < j}) :
  Lemma (let init:T.state E.local = {past=[];world=N.initial b} in
    G.probability (T.experiment b k a) (Auth.hit hash (i,j)) ==
    G.expect (prefix client b k a j b.actions init) (charge b k a hash i j)) =
  let init:T.state E.local = {past=[];world=N.initial b} in
  let d = prefix client b k a j b.actions init in let test = C.charged b k a hash i j in
  let rec observe (xs:D.dist (path E.local)) :
    Lemma (G.expect xs (fun p -> G.expect (forget p) test) == G.expect xs (charge b k a hash i j)) (decreases xs) =
    match xs with | D.Choice l r | D.Weighted _ l r -> observe l; observe r | _ -> () in
  calc (==) {
    G.probability (T.experiment b k a) (Auth.hit hash (i,j));
    == {C.score b k a hash i j} G.expect (C.before b k a j b.actions init) test;
    == {exact client b k a j b.actions init} G.expect (D.bind d forget) test;
    == {G.bind d forget test} G.expect d (fun p -> G.expect (forget p) test);
    == {observe d} G.expect d (charge b k a hash i j);
  }
