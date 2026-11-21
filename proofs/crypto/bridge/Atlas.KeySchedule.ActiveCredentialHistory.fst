module Atlas.KeySchedule.ActiveCredentialHistory

module A = Atlas.KeySchedule.ActivePrefix
module N = Atlas.KeySchedule.ActiveHandshake
module P = Atlas.KeySchedule.ActiveCredentialProjection
module U = Atlas.KeySchedule.ActiveCredentialUnion
module R = Atlas.KeySchedule.ActiveNativeReport
module Cut = Atlas.KeySchedule.ActiveCut
module SR = Atlas.KeySchedule.ActiveScheduledReport
module CS = TLS13.Spec.StateMachine
module L = FStar.List.Tot
module V = Atlas.KeySchedule.ClientSignature

// The credential interpreter adds a transcript even when the returned
// signature is None. Its seen-list is most recent first; the global ledger
// to which the scheduler appends a batch of attempts is oldest first.
private let rec append (n:nat) (p:N.point) (xs ys:list Cut.stamped) (acc:A.calls n)
  : Lemma (requires R.fits n (L.append xs ys))
    (ensures R.fits n xs /\ R.fits n ys /\
      R.seen n p (L.append xs ys) acc == R.seen n p ys (R.seen n p xs acc)) (decreases xs) =
  match xs with | [] -> () | (_,point,a)::tl ->
    append n p tl ys (if point = p then a.transcript::acc else acc)

let rec signs (#n:nat) (#c:pos) (st:U.state n c) (i:P.index c) (sid:N.sid) (point:N.point)
  (xs:list N.signing_attempt{R.fits n (N.tag_attempts sid point xs)})
  : Tot (U.state n c) (decreases xs) =
  match xs with
  | [] -> st
  | a::tl -> signs (U.put st i {(st i) with seen=a.transcript::(st i).seen}) i sid point tl

let rec batch (#n:nat) (#c:pos) (s:U.provisioning c) (st:U.state n c)
  (i j:P.index c) (sid:N.sid) (xs:list N.signing_attempt{R.fits n (N.tag_attempts sid (s.cred i).verification_point xs)})
  : Lemma (
    let p = (s.cred i).verification_point in
    let u = signs st i sid p xs in
    (u j).seen == R.seen n (s.cred j).verification_point (N.tag_attempts sid p xs) (st j).seen /\
    (u j).exposed == (st j).exposed /\ (u j).bad == (st j).bad) (decreases xs) =
  match xs with | [] -> () | a::tl ->
    batch s (U.put st i {(st i) with seen=a.transcript::(st i).seen}) i j sid tl

let server (#c:pos) (s:U.provisioning c) (n:nat) (prior:list (Cut.tick CS.connection_state))
  (i j:P.index c) (sid:N.sid) (cell:N.cell CS.connection_state{cell.side == N.Server /\
     cell.intended == Some (s.cred i).verification_point})
  (input:TLS13.Bytes.bytes) (cap fuel:nat) (q:N.quantum CS.connection_state cell.side (TLS13.Bytes.length input) cap)
  (bad:P.index c -> bool)
  : Lemma (requires R.fits n (Cut.ledger (Cut.Ran sid cell input cap fuel q::prior)))
    (ensures R.fits n (Cut.ledger prior) /\ R.fits n (N.tag_attempts sid (s.cred i).verification_point q.attempts) /\
      (signs (SR.slots s n prior bad) i sid (s.cred i).verification_point q.attempts) j ==
      SR.slots s n (Cut.Ran sid cell input cap fuel q::prior) bad j) =
  let p = (s.cred i).verification_point in
  append n (s.cred j).verification_point (Cut.ledger prior) (N.tag_attempts sid p q.attempts) [];
  batch s (SR.slots s n prior bad) i j sid q.attempts

let disclose (#c:pos) (s:U.provisioning c) (n:nat)
  (prior:list (Cut.tick CS.connection_state){R.fits n (Cut.ledger prior)})
  (i j:P.index c) (bad:P.index c -> bool) : Lemma (
    let st = SR.slots s n prior bad in let p = (s.cred i).verification_point in
    U.put st i {(st i) with exposed=true} j ==
    SR.slots s n (Cut.Quiet (Some p)::prior) bad j) = ()

let accept (#c:pos) (s:U.provisioning c) (n:nat)
  (prior:list (Cut.tick CS.connection_state){R.fits n (Cut.ledger prior)})
  (i j:P.index c) (bad:P.index c -> bool) (input:A.cv_input n) (v:V.verifier) (cert:A.candidate n)
  : Lemma (
    let st = SR.slots s n prior bad in
    let next = U.report_state input (U.public s) v st i cert in
    next j == SR.slots s n prior (fun k -> (next k).bad) j) = ()

// Routing is checked locally, by decoded point. The input does not contain a
// predicted seen-list or exposure bit at any cut.
type route (n:nat) (c:pos) =
  | Idle
  | Disclosed : P.index c -> route n c
  | Signed : P.index c -> route n c
  | Reported : P.index c -> A.candidate n -> route n c

let routed (#n:nat) (#c:pos) (s:U.provisioning c) (h:Cut.tick CS.connection_state) (r:route n c) : prop =
  match h,r with
  | Cut.Quiet None,Idle -> True
  | Cut.Quiet (Some p),Disclosed i -> p == (s.cred i).verification_point
  | Cut.Ran _ cell _ _ _ q,Signed i -> cell.side == N.Server /\ cell.intended == Some (s.cred i).verification_point
  | Cut.Ran _ cell _ _ _ q,Idle -> cell.side == N.Client \/ cell.intended == None \/ q.attempts == []
  | Cut.Ran _ cell _ _ _ _,Reported i _ -> cell.side == N.Client /\ cell.intended == Some (s.cred i).verification_point
  | _,_ -> False

let update (#n:nat) (#c:pos) (s:U.provisioning c) (input:A.cv_input n) (v:V.verifier) (st:U.state n c)
  (h:Cut.tick CS.connection_state) (r:route n c{routed s h r})
  : Pure (U.state n c)
    (requires (match h,r with | Cut.Ran sid _ _ _ _ q,Signed i ->
      R.fits n (N.tag_attempts sid (s.cred i).verification_point q.attempts) | _,_ -> True))
    (ensures fun _ -> True) =
  match h,r with
  | _,Idle -> st
  | _,Disclosed i -> U.put st i {(st i) with exposed=true}
  | Cut.Ran sid _ _ _ _ q,Signed i -> signs st i sid (s.cred i).verification_point q.attempts
  | _,Reported i cert -> U.report_state input (U.public s) v st i cert
  | _,_ -> false_elim ()

let rec ticks (#n:nat) (#c:pos) (s:U.provisioning c)
  (xs:list (h:Cut.tick CS.connection_state & r:route n c{routed s h r})) : list (Cut.tick CS.connection_state) =
  match xs with | [] -> [] | (| h,_ |)::tl -> h::ticks s tl

let rec replay (#n:nat) (#c:pos) (s:U.provisioning c) (input:A.cv_input n) (v:V.verifier)
  (xs:list (h:Cut.tick CS.connection_state & r:route n c{routed s h r}))
  : Pure (U.state n c) (requires R.fits n (Cut.ledger (ticks s xs)))
    (ensures fun st -> forall (j:P.index c). st j == SR.slots s n (ticks s xs) (fun i -> (st i).bad) j)
    (decreases xs) =
  match xs with
  | [] -> U.initial
  | (| h,r |)::tl ->
    let prior = ticks s tl in
    (match h with
     | Cut.Ran id cell _ _ _ q -> (match cell.side,cell.intended with
       | N.Server,Some p -> append n p (Cut.ledger prior) (N.tag_attempts id p q.attempts) []
       | _,_ -> ())
     | _ -> ());
    let st = replay s input v tl in
    let bad (i:P.index c) = (st i).bad in
    let next = update s input v st h r in
    let one (j:P.index c) : Lemma (next j == SR.slots s n (h::prior) (fun k -> (next k).bad) j) =
      match h,r with
      | Cut.Quiet (Some _),Disclosed i -> disclose s n prior i j bad
      | Cut.Ran id cell bytes cap fuel q,Signed i ->
        let p = (s.cred i).verification_point in
        assert (st j == SR.slots s n prior bad j);
        append n (s.cred j).verification_point (Cut.ledger prior) (N.tag_attempts id p q.attempts) [];
        assert (next j == signs st i id p q.attempts j);
        batch s st i j id q.attempts
      | Cut.Ran _ _ _ _ _ _,Reported i cert -> accept s n prior i j bad input v cert
      | Cut.Ran id cell _ _ _ q,Idle ->
        (match cell.side,cell.intended with
         | N.Server,Some p -> FStar.List.Tot.Properties.append_l_nil (Cut.ledger prior)
         | _,_ -> ())
      | _,_ -> () in
    FStar.Classical.forall_intro one;
    next
