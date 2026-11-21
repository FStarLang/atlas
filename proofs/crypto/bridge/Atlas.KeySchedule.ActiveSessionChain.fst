module Atlas.KeySchedule.ActiveSessionChain

module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module B = TLS13.Bytes

let rec last (#s:Type0) (i:N.sid) (ts:list (Cut.tick s)) : option (N.role & option N.point & s & bool) =
  match ts with
  | [] -> None
  | Cut.Ran j c _ _ _ q::prior ->
    if i = j then Some (c.side,c.intended,q.local',q.outcome = N.Running) else last i prior
  | Cut.Quiet _::prior -> last i prior

let rec chain (#s:Type0) (ts:list (Cut.tick s)) : prop =
  match ts with
  | [] -> True
  | Cut.Ran i c _ _ _ _::prior -> chain prior /\ c.live /\
    (match last i prior with | None -> True | Some x -> x == (c.side,c.intended,c.local,true))
  | Cut.Quiet _::prior -> chain prior

let slot (#s:Type0) (w:N.world s) (ts:list (Cut.tick s)) (i:N.sid) : prop =
  (i >= w.next ==> w.at i == None) /\
  (match last i ts with
   | None -> True
   | Some (r,p,x,live) ->
     match w.at i with | None -> False | Some c ->
       c.side == r /\ c.intended == p /\ c.local == x /\ (c.live ==> live))

let tracks (#s:Type0) (w:N.world s) (ts:list (Cut.tick s)) : prop =
  chain ts /\ (forall i. slot w ts i)

let preserved (#s:Type0) (a b:option (N.cell s)) : prop =
  match a,b with
  | None,_ -> True | Some _,None -> False
  | Some c,Some v -> v.N.side == c.N.side /\ v.N.intended == c.N.intended /\
    v.N.local == c.N.local /\ (v.N.live ==> c.N.live)

let idle (#s:Type0) (w u:N.world s) (ts:list (Cut.tick s)) (leak:option N.point)
  : Lemma (requires tracks w ts /\ w.next <= u.next /\
      (forall i. i >= u.next ==> u.at i == None) /\
      (forall (i:N.sid). preserved (w.at i) (u.at i)))
    (ensures tracks u (Cut.Quiet leak::ts)) =
  let one (i:N.sid) : Lemma (slot u (Cut.Quiet leak::ts) i) =
    assert (slot w ts i);
    assert (preserved (w.at i) (u.at i));
    match last i ts,w.at i,u.at i with
    | Some (_,_,_,_),Some _,Some _ -> () | _,_,_ -> () in
  FStar.Classical.forall_intro one

let quiet_frame (#s:Type0) (w u:N.world s) : prop =
  w.next <= u.next /\ (forall (i:N.sid). i >= u.next ==> u.at i == None) /\
  (forall (i:N.sid). preserved (w.at i) (u.at i))

let quiet_step (#s:Type0) (b:N.limits) (k:N.kernel s) (w:N.world s) (a:N.action)
  : Lemma (requires (forall (i:N.sid). i >= w.next ==> w.at i == None) /\
      (match a with | N.Drive i _ cap -> (match w.at i with
       | Some c -> not c.live || cap > w.output_left || w.work_left = 0 | _ -> True) | _ -> True))
    (ensures SSProve.Distribution.supported (N.step b k w a) (quiet_frame w)) =
  match a with
  | N.Start r name -> (match r,N.lookup name k.credentials with
    | N.Client,None | N.Client,Some _ | N.Server,None | N.Server,Some _ -> ())
  | N.CorruptSigningKey name -> (match N.lookup name k.credentials with | Some _ | None -> ())
  | N.Feed i _ | N.Drive i _ _ | N.Disconnect i -> (match w.at i with | Some _ | None -> ())

private let rec table (#s:Type0) (w:N.world s) (i:N.sid) (p:option N.point) (#r:N.role)
  (ms:list (N.milestone r)) : Lemma (let u = N.record_many w i p ms in u.at == w.at /\ u.next == w.next)
    (decreases ms) =
  match ms with
  | [] -> ()
  | e::tl -> (match e with
    | N.VerifiedClientFinished | N.ProducedServerFinished _ | N.VerifiedServerFinished _ | N.VerifiedOutsideProfile _ ->
      table (N.record w i p (Some e)) i p tl)

let drive_table (#s:Type0) (w:N.world s) (i:N.sid) (c:N.cell s)
  (n:nat{n<=B.length c.pending}) (cap:nat{cap<=w.output_left}) (fuel:nat{fuel<=w.work_left})
  (q:N.quantum s c.side n cap)
  : Lemma (let u = N.finish_drive w i c n cap fuel q in u.next == w.next /\
      u.at i == Some {c with local=q.local'; live=(q.outcome = N.Running);pending=B.drop q.consumed c.pending} /\
      (forall j. j <> i ==> u.at j == w.at j)) =
  let sigs = match c.side,c.intended with | N.Server,Some p ->
    FStar.List.Tot.append w.signatures (N.tag_attempts i p q.attempts) | _ -> w.signatures in
  table {w with signatures=sigs;work_left=w.work_left-fuel;output_left=w.output_left-cap;
    rng=FStar.List.Tot.append w.rng q.draws} i c.intended q.milestones

let drive (#s:Type0) (w u:N.world s) (ts:list (Cut.tick s)) (i:N.sid) (c:N.cell s)
  (input:B.bytes) (cap fuel:nat) (q:N.quantum s c.side (B.length input) cap)
  : Lemma (requires tracks w ts /\ w.at i == Some c /\ c.live /\ u.next == w.next /\
      (exists (v:N.cell s). u.at i == Some v /\ v.side == c.side /\ v.intended == c.intended /\
        v.local == q.local' /\ (v.live <==> q.outcome == N.Running)) /\
      (forall j. j <> i ==> u.at j == w.at j))
    (ensures tracks u (Cut.Ran i c input cap fuel q::ts)) =
  let tick = Cut.Ran i c input cap fuel q in
  assert (slot w ts i);
  (match last i ts with | None | Some (_,_,_,_) -> ());
  let one (j:N.sid) : Lemma (slot u (tick::ts) j) =
    assert (slot w ts j); if i = j then () else () in
  FStar.Classical.forall_intro one
