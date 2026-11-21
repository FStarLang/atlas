module Atlas.KeySchedule.ActiveSessionStart

module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveCut
module K = Atlas.KeySchedule.ActiveSessionChain
module B = TLS13.Bytes
module D = SSProve.Distribution

let from (#s:Type0) (k:N.kernel s) (c:N.cell s) (name:TLS13.Types.hostname) : prop =
  match c.side,N.lookup name k.credentials with
    | N.Client,None -> c.intended == None /\ c.local == k.init_client name
    | N.Client,Some cred -> c.intended == Some cred.N.verification_point /\ c.local == k.init_client name
    | N.Server,Some cred -> c.intended == Some cred.N.verification_point /\ c.local == k.init_server name cred
    | N.Server,None -> False

let initial (#s:Type0) (k:N.kernel s) (c:N.cell s) : prop = exists name. from k c name

let registered (#s:Type0) (k:N.kernel s) (p:N.point) : prop =
  exists name cred. N.lookup name k.credentials == Some cred /\ cred.N.verification_point == p

let leak_valid (#s:Type0) (k:N.kernel s) (p:option N.point) =
  match p with | None -> True | Some point -> registered k point

let rec firsts (#s:Type0) (k:N.kernel s) (ts:list (C.tick s)) : prop =
  match ts with
  | [] -> True
  | C.Quiet p::prior -> firsts k prior /\ leak_valid k p
  | C.Ran i c _ _ _ _::prior -> firsts k prior /\ (None? (K.last i prior) ==> initial k c)

let fresh (#s:Type0) (k:N.kernel s) (w:N.world s) (ts:list (C.tick s)) (i:N.sid) : prop =
  match w.at i with | None -> True | Some c -> None? (K.last i ts) ==> initial k c

let tracks (#s:Type0) (k:N.kernel s) (w:N.world s) (ts:list (C.tick s)) =
  firsts k ts /\ (forall i. fresh k w ts i)

private let same (#s:Type0) (k:N.kernel s) (c v:N.cell s)
  : Lemma (requires initial k c /\ c.side == v.side /\ c.intended == v.intended /\ c.local == v.local)
    (ensures initial k v) = ()

let framed (#s:Type0) (k:N.kernel s) (w u:N.world s) (i:N.sid) : prop =
  match u.at i with | None -> True | Some v ->
    (match w.at i with | None -> initial k v | Some c ->
      v.side == c.side /\ v.intended == c.intended /\ v.local == c.local)

let frame (#s:Type0) (k:N.kernel s) (w u:N.world s) = forall i. framed k w u i

let quiet_step (#s:Type0) (b:N.limits) (k:N.kernel s) (w:N.world s) (a:N.action)
  : Lemma (requires (forall (i:N.sid). i >= w.next ==> w.at i == None) /\
      (match a with | N.Drive i _ cap -> (match w.at i with
       | Some c -> not c.live || cap > w.output_left || w.work_left = 0 | _ -> True) | _ -> True))
    (ensures D.supported (N.step b k w a) (frame k w)) =
  match a with
  | N.Start r name ->
    let born (v:N.cell s) : Lemma (from k v name ==> initial k v) =
      if from k v name then introduce exists nm. from k v nm with name and () in
    FStar.Classical.forall_intro born;
    (match r,N.lookup name k.credentials with | N.Client,None | N.Client,Some _ | N.Server,None | N.Server,Some _ -> ())
  | N.CorruptSigningKey name -> (match N.lookup name k.credentials with | None | Some _ -> ())
  | N.Feed i _ | N.Disconnect i | N.Drive i _ _ -> (match w.at i with | None | Some _ -> ())

let quiet (#s:Type0) (k:N.kernel s) (w u:N.world s) (ts:list (C.tick s)) (leak:option N.point)
  : Lemma (requires tracks k w ts /\ frame k w u /\ leak_valid k leak)
    (ensures tracks k u (C.Quiet leak::ts)) =
  let one (i:N.sid) : Lemma (fresh k u (C.Quiet leak::ts) i) =
    assert (framed k w u i); assert (fresh k w ts i);
    match w.at i,u.at i with
    | Some c,Some v -> if None? (K.last i ts) then same k c v
    | _,_ -> () in
  FStar.Classical.forall_intro one

let lookup_registered (#s:Type0) (k:N.kernel s) (name:TLS13.Types.hostname) : Lemma
  (match N.lookup name k.credentials with | Some c -> registered k c.N.verification_point | None -> True) =
  match N.lookup name k.credentials with | None -> () | Some c ->
    introduce exists nm cred. N.lookup nm k.credentials == Some cred /\ cred.N.verification_point == c.verification_point
    with name c and ()

let drive (#s:Type0) (k:N.kernel s) (w u:N.world s) (ts:list (C.tick s)) (i:N.sid) (c:N.cell s)
  (input:B.bytes) (cap fuel:nat) (q:N.quantum s c.side (B.length input) cap)
  : Lemma (requires tracks k w ts /\ w.at i == Some c /\ (forall j. j <> i ==> u.at j == w.at j))
    (ensures tracks k u (C.Ran i c input cap fuel q::ts)) =
  assert (fresh k w ts i);
  let one (j:N.sid) : Lemma (fresh k u (C.Ran i c input cap fuel q::ts) j) =
    assert (fresh k w ts j); if i = j then () else () in
  FStar.Classical.forall_intro one

private let intended (#s:Type0) (k:N.kernel s) (v:N.cell s) : Lemma
  (requires initial k v) (ensures leak_valid k v.intended) =
  eliminate exists nm. from k v nm with (
    lookup_registered k nm; match v.side,N.lookup nm k.credentials with
    | N.Server,Some _ | N.Client,Some _ | N.Client,None | N.Server,None -> ())

let rec points (#s:Type0) (k:N.kernel s) (ts:list (C.tick s)) : prop =
  match ts with | [] -> True
  | C.Quiet p::prior -> leak_valid k p /\ points k prior
  | C.Ran _ v _ _ _ _::prior -> leak_valid k v.intended /\ points k prior

private let rec previous (#s:Type0) (k:N.kernel s) (i:N.sid) (ts:list (C.tick s))
  : Lemma (requires points k ts)
    (ensures (match K.last i ts with | None -> True | Some (_,p,_,_) -> leak_valid k p))
    (decreases ts) =
  match ts with | [] -> () | C.Quiet _::tl -> previous k i tl
  | C.Ran j _ _ _ _ _::tl -> if i <> j then previous k i tl

let rec directory (#s:Type0) (k:N.kernel s) (ts:list (C.tick s))
  : Lemma (requires firsts k ts /\ K.chain ts) (ensures points k ts) (decreases ts) =
  match ts with
  | [] -> ()
  | C.Quiet _::tl -> directory k tl
  | C.Ran i v _ _ _ _::tl ->
    directory k tl; previous k i tl;
    match K.last i tl with | None -> intended k v | Some (_,_,_,_) -> ()
