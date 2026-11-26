module Atlas.KeySchedule.ActiveCredentialCount

module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveCut
module U = Atlas.KeySchedule.ActiveCredentialUnion
module H = Atlas.KeySchedule.ActiveCredentialHistory
module R = Atlas.KeySchedule.ActiveReportRouting
module CS = TLS13.Spec.StateMachine
module D = SSProve.Distribution
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties

let rec queries (#c:pos) (#n:nat) (s:U.provisioning c) (xs:R.history s n) : Tot nat (decreases xs) =
  match xs with
  | [] -> 0
  | (| tick,op |)::tl ->
    queries s tl + (match op,tick with
      | H.Signed _,C.Ran _ _ _ _ _ q -> L.length q.attempts
      | H.Disclosed _,_ | H.Reported _ _,_ -> 1
      | _,_ -> 0)

private let rec stamp_count (id:N.sid) (p:N.point) (calls:list N.signing_attempt) : Lemma
  (ensures L.length (N.tag_attempts id p calls) == L.length calls) (decreases calls) =
  match calls with | [] -> () | _::rest -> stamp_count id p rest

let rec count (#c:pos) (#n:nat) (s:U.provisioning c) (xs:R.history s n) : Lemma
  (ensures (let ts = H.ticks s xs in queries s xs <= L.length (C.ledger ts) + L.length ts)) (decreases xs) =
  match xs with
  | [] -> ()
  | (| h,r |)::tl ->
    count s tl;
    let prior = H.ticks s tl in
    (match h with
     | C.Ran id cell _ _ _ q -> (match cell.side,cell.intended with
       | N.Server,Some p -> stamp_count id p q.attempts;
         LP.append_length (C.ledger prior) (N.tag_attempts id p q.attempts)
       | _,_ -> ())
     | C.Quiet _ -> ());
    match h,r with
    | C.Ran _ _ _ _ _ _,H.Signed _ | C.Ran _ _ _ _ _ _,H.Reported _ _
    | C.Quiet _,H.Disclosed _ | _,H.Idle -> ()
    | _,_ -> false_elim ()

private let rec mapped (#a #b:Type0) (d:D.dist a) (f:a -> b) (p:b -> prop)
  : Lemma (requires D.supported (D.map f d) p)
    (ensures D.supported d (fun x -> p (f x))) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> mapped l f p; mapped r f p

let affordable (#c:pos) (s:U.provisioning c) (n limit:nat) (st:T.state CS.connection_state) =
  forall (xs:R.history s n). H.ticks s xs == st.past ==> queries s xs <= limit

let sampled (#c:pos) (s:U.provisioning c) (n:nat) (b:N.limits) (k:N.kernel CS.connection_state) (a:N.strategy)
  : Lemma (D.supported (T.experiment b k a) (affordable s n (b.work + b.actions))) =
  let d = T.experiment b k a in
  let paid (w:N.world CS.connection_state) : prop = L.length w.signatures <= b.work in
  N.signing_bound b k a;
  mapped d (fun x -> x.world) paid;
  T.action_bound b k a;
  let both (st:T.state CS.connection_state) = paid st.world /\ L.length st.past <= b.actions in
  let rec join (d:D.dist (T.state CS.connection_state)) : Lemma
    (requires D.supported d (fun x -> paid x.world) /\ D.supported d (fun x -> L.length x.past <= b.actions))
    (ensures D.supported d both) (decreases d) =
    match d with | D.Return _ | D.Abort -> ()
    | D.Choice l r | D.Weighted _ l r -> join l; join r in
  join d;
  let one (st:T.state CS.connection_state) : Lemma (both st ==> affordable s n (b.work + b.actions) st) =
    let each (xs:R.history s n) : Lemma (both st /\ H.ticks s xs == st.past ==> queries s xs <= b.work + b.actions) =
      count s xs in
    FStar.Classical.forall_intro each in
  FStar.Classical.forall_intro one;
  D.supported_mono d both (affordable s n (b.work + b.actions))
