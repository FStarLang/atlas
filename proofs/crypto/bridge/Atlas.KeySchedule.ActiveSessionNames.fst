module Atlas.KeySchedule.ActiveSessionNames

module N = Atlas.KeySchedule.ActiveHandshake
module D = SSProve.Distribution
module B = TLS13.Bytes
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Cut = Atlas.KeySchedule.ActiveCut

#set-options "--z3rlimit 10"

let rec name (role:N.role) (i:N.sid) (log:N.history) : Tot (option B.bytes) (decreases log) =
  match log with | [] -> None
  | (N.Start r nm,N.Started j)::tl -> if j = i then (if r = role then Some nm else None) else name role i tl
  | _::tl -> name role i tl

let rec driven (i:N.sid) (log:N.history) : Tot bool (decreases log) =
  match log with | [] -> false
  | (N.Drive j _ _,N.Output _ _)::tl -> j = i || driven i tl
  | _::tl -> driven i tl

let born (#s:Type0) (k:N.kernel s) (role:N.role) (nm:B.bytes) (p:s -> prop) =
  match role with | N.Client -> p (k.init_client nm)
  | N.Server -> (match N.lookup nm k.credentials with | None -> False | Some cred -> p (k.init_server nm cred))

let stable (#s:Type0) (k:N.kernel s) (role:N.role) (p:s -> prop) =
  forall (x:s) hist input cap (fuel:pos). p x ==>
    D.supported (k.drive role x hist input cap fuel) (fun q -> q.outcome == N.Running ==> p q.local')

let from_name (#s:Type0) (k:N.kernel s) (role:N.role) (nm:B.bytes) (x:s) =
  forall (p:s -> prop). born k role nm p /\ stable k role p ==> p x

private let resume (#s:Type0) (k:N.kernel s) (role:N.role) (nm:B.bytes) (x:s{from_name k role nm x})
  (hist:N.rng_history) (input:B.bytes) (cap:nat) (fuel:pos)
  (q:N.quantum s role (B.length input) cap{Cut.branch (k.drive role x hist input cap fuel) q /\ q.outcome == N.Running}) :
  Lemma (from_name k role nm q.local') =
  introduce forall (p:s -> prop). born k role nm p /\ stable k role p ==> p q.local' with (
    if born k role nm p /\ stable k role p then (
      assert (p x);
      Cut.on_branch (k.drive role x hist input cap fuel) q (fun v -> v.outcome == N.Running ==> p v.local')))

let slot (#s:Type0) (k:N.kernel s) (w:N.world s) (i:N.sid) =
  match w.at i with | None -> True | Some c ->
    i < w.next /\ (match name c.side i w.public_log with | None -> False | Some nm ->
      (c.side == N.Client /\ not (driven i w.public_log) ==> c.local == k.init_client nm) /\
      (c.live ==> from_name k c.side nm c.local) /\
      (match N.lookup nm k.credentials with | None -> c.side == N.Client /\ c.intended == None
      | Some cred -> c.intended == Some cred.verification_point))

let tracks (#s:Type0) (k:N.kernel s) (w:N.world s) = forall i. slot k w i

private let rec logged (#s:Type0) (w:N.world s) (i:N.sid) (p:option N.point) (#r:N.role)
  (ms:list (N.milestone r)) : Lemma ((N.record_many w i p ms).public_log == w.public_log) (decreases ms) =
  match ms with | [] -> () | e::tl ->
    (match e with | N.VerifiedClientFinished | N.ProducedServerFinished _ | N.VerifiedServerFinished _
     | N.VerifiedOutsideProfile _ -> logged (N.record w i p (Some e)) i p tl)

let step (#s:Type0) (b:N.limits) (k:N.kernel s) (w:N.world s{tracks k w}) (act:N.action) :
  Lemma (D.supported (N.step b k w act) (tracks k)) =
  match act with
  | N.Start r nm -> (match r,N.lookup nm k.credentials with
    | N.Client,None | N.Client,Some _ | N.Server,None | N.Server,Some _ -> ())
  | N.CorruptSigningKey nm -> (match N.lookup nm k.credentials with | Some _ | None -> ())
  | N.Feed i _ | N.Disconnect i -> (match w.at i with | Some _ | None -> ())
  | N.Drive i offered cap -> match w.at i with | None -> () | Some c ->
    if c.live && cap <= w.output_left && w.work_left > 0 then (
      let n = min offered (B.length c.pending) in let fuel = min b.per_drive w.work_left in
      let d = k.drive c.side c.local w.rng (B.take n c.pending) cap fuel in
      let next = N.drive_answer w i c n cap fuel act in
      let one (q:N.quantum s c.side n cap) : Lemma (Cut.branch d q ==> D.supported (next q) (tracks k)) =
        if Cut.branch d q then (
        assert (slot k w i); let Some nm = name c.side i w.public_log in
        (if q.outcome = N.Running then resume k c.side nm c.local w.rng (B.take n c.pending) cap fuel q);
        let sigs = match c.side,c.intended with | N.Server,Some p ->
          FStar.List.Tot.append w.signatures (N.tag_attempts i p q.attempts) | _ -> w.signatures in
        logged {w with signatures=sigs;work_left=w.work_left-fuel;output_left=w.output_left-cap;
          rng=FStar.List.Tot.append w.rng q.draws} i c.intended q.milestones;
        Chain.drive_table w i c n cap fuel q;
        let u = N.finish_drive w i c n cap fuel q in
        let final = {u with public_log=(act,N.Output q.emitted q.outcome)::u.public_log} in
        let at (j:N.sid) : Lemma (slot k final j) =
          assert (slot k w j); if i = j then () else (match w.at j with | None | Some _ -> ()) in
        FStar.Classical.forall_intro at) in
      FStar.Classical.forall_intro one; Cut.branches d; D.supported_mono d (Cut.branch d) (fun q -> D.supported (next q) (tracks k));
      D.supported_bind d next (tracks k); N.scheduled_drive b k w i c offered cap)

let rec run (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (fuel:nat) (w:N.world s{tracks k w}) :
  Lemma (D.supported (N.interact b k a fuel w) (tracks k)) (decreases fuel) =
  if fuel > 0 then (
    let next = N.interact b k a (fuel-1) in let follow = N.follow b k w next in
    let one (ch:option N.action) : Lemma (D.supported (follow ch) (tracks k)) =
      match ch with | None -> () | Some act ->
        let d = N.step b k w act in step b k w act;
        let sub (u:N.world s) : Lemma (tracks k u ==> D.supported (next u) (tracks k)) =
          if tracks k u then run b k a (fuel-1) u in
        FStar.Classical.forall_intro sub;
        D.supported_mono d (tracks k) (fun u -> D.supported (next u) (tracks k));
        D.supported_bind d next (tracks k) in
    FStar.Classical.forall_intro one; let choices = a w.public_log in
    D.supported_all choices (fun ch -> D.supported (follow ch) (tracks k)); D.supported_bind choices follow (tracks k);
    N.scheduled_round b k a fuel w)

let real (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) :
  Lemma (D.supported (N.real b k a) (tracks k)) = run b k a b.actions (N.initial b)

module J = Atlas.KeySchedule.ActivePairOfferJournal
module T = Atlas.KeySchedule.ActiveChronology
module W = Atlas.KeySchedule.ActivePairRefreshWait
module Mask = Atlas.KeySchedule.ActivePairStartupCommit
module I = Atlas.KeySchedule.ActivePairInterleaving

let boundary (#s:Type0) (k:N.kernel s) (z:W.boundary s) =
  match z with | W.Ended w | W.ClientDrive w _ _ _ _ | W.Guessed w _ _ -> tracks k w

let rec until (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (w:N.world s{tracks k w}) :
  Lemma (D.supported (W.until client b k a skip fuel w) (boundary k)) (decreases fuel) =
  if fuel > 0 then (
    let r = fuel-1 in let g = if skip = 0 then 0 else skip-1 in
    let next = W.until client b k a g r in let at = W.advance client b k w skip r next in
    let one (ch:option N.action) : Lemma (D.supported (at ch) (boundary k)) =
      if skip > 0 then match ch with | None -> () | Some act ->
      if I.target (Mask.mask client) w act then (match act with | N.Drive _ _ _ -> () | _ -> false_elim ()) else (
        let d = N.step b k w act in step b k w act;
        let sub (u:N.world s) : Lemma (tracks k u ==> D.supported (next u) (boundary k)) =
          if tracks k u then until client b k a g r u in
        FStar.Classical.forall_intro sub; D.supported_mono d (tracks k) (fun u -> D.supported (next u) (boundary k));
        D.supported_bind d next (boundary k); match act with | N.Drive _ _ _ | _ -> ()) in
    FStar.Classical.forall_intro one; let choices = a w.public_log in
    D.supported_all choices (fun ch -> D.supported (at ch) (boundary k)); D.supported_bind choices at (boundary k);
    W.unfold_until client b k a skip fuel w)

private let rec lift (#s:Type0) (k:N.kernel s) (d:D.dist (J.boundary s)) :
  Lemma (requires D.supported (D.map J.project d) (boundary k))
    (ensures D.supported d (fun z -> tracks k (J.state_at z).world)) (decreases d) =
  match d with | D.Weighted _ l r | D.Choice l r -> lift k l; lift k r
  | D.Return z -> (match z with | J.Ended _ | J.Guess _ _ _ | J.Drive _ _ _ _ _ -> ()) | D.Abort -> ()

let cuts (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (st:T.state s{tracks k st.world}) :
  Lemma (D.supported (J.until client b k a skip fuel st) (fun z -> tracks k (J.state_at z).world)) =
  until client b k a skip fuel st.world; J.exact client b k a skip fuel st;
  lift k (J.until client b k a skip fuel st)
