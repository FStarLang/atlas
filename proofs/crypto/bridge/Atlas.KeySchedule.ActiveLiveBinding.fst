module Atlas.KeySchedule.ActiveLiveBinding

module N = Atlas.KeySchedule.ActiveHandshake
module S = Atlas.KeySchedule.ActiveCredentialScheduler
module T = Atlas.KeySchedule.ActiveSessionChain
module D = SSProve.Distribution
module B = TLS13.Bytes
module L = FStar.List.Tot

type binding (s:Type0) = N.role -> option N.point -> s -> prop
let live (#s:Type0) (bind:binding s) (w:N.world s) =
  forall (i:N.sid) (x:N.cell s). w.at i == Some x /\ x.live ==> bind x.side x.intended x.local

let initialized (#s:Type0) (#c:pos) (bind:binding s) (names:list (S.published c)) (init:S.initializers s) =
  forall name. match S.resolve name names with
    | None -> bind N.Client None (init.client name)
    | Some x -> bind N.Client (Some x.point) (init.client name) /\
      bind N.Server (Some x.point) (init.server name x.leaf x.point)

let continues (#s:Type0) (bind:binding s) (cell:N.cell s) (#av #cap:nat) (q:N.quantum s cell.side av cap) =
  q.outcome == N.Running ==> bind cell.side cell.intended q.local'

let preserved (#s:Type0) (bind:binding s) (k:N.kernel s) =
  forall (cell:N.cell s) hist bytes cap (fuel:pos). bind cell.side cell.intended cell.local ==>
    D.supported (k.drive cell.side cell.local hist bytes cap fuel)
      (continues bind cell)

let initial (#s:Type0) (bind:binding s) (b:N.limits) : Lemma (live bind (N.initial b)) = ()

private let replace (#s:Type0) (bind:binding s) (w u:N.world s) (i:N.sid) (x:N.cell s)
  : Lemma (requires live bind w /\ (x.live ==> bind x.side x.intended x.local) /\ u.at i == Some x /\
    (forall j. j <> i ==> u.at j == w.at j)) (ensures live bind u) =
  introduce forall (j:N.sid) (y:N.cell s). u.at j == Some y /\ y.live ==> bind y.side y.intended y.local
  with (if i = j then () else ())

let after (#a #s:Type0) (bind:binding s) (next:a -> N.world s) (q:a) = live bind (next q)

private let committed (#s:Type0) (bind:binding s) (k:N.kernel s{preserved bind k})
  (w:N.world s{live bind w}) (a:N.action) (i:N.sid) (x:N.cell s{w.at i == Some x /\ x.live})
  (n:nat{n <= B.length x.pending}) (cap:nat{cap <= w.output_left}) (fuel:pos{fuel <= w.work_left})
  : Lemma (D.supported (k.drive x.side x.local w.rng (B.take n x.pending) cap fuel)
    (after bind (S.commit w a i x n cap fuel))) =
  let d = k.drive x.side x.local w.rng (B.take n x.pending) cap fuel in
  let ok = continues bind x #n #cap in
  let one (q:N.quantum s x.side n cap) : Lemma (ok q ==> live bind (S.commit w a i x n cap fuel q)) =
    T.drive_table w i x n cap fuel q;
    if ok q then replace bind w (S.commit w a i x n cap fuel q) i
      {x with local=q.local';live=(q.outcome = N.Running);pending=B.drop q.consumed x.pending} in
  FStar.Classical.forall_intro one;
  eliminate forall (j:N.sid) (y:N.cell s). w.at j == Some y /\ y.live ==> bind y.side y.intended y.local with i x;
  eliminate forall (cell:N.cell s) hist bytes capacity (f:pos). bind cell.side cell.intended cell.local ==>
    D.supported (k.drive cell.side cell.local hist bytes capacity f)
      (continues bind cell)
    with x w.rng (B.take n x.pending) cap fuel;
  D.supported_mono d ok (after bind (S.commit w a i x n cap fuel))

let dispatch (#s:Type0) (#c:pos) (bind:binding s) (k:N.kernel s{preserved bind k}) (b:N.limits)
  (names:list (S.published c)) (init:S.initializers s{initialized bind names init})
  (w:N.world s{live bind w}) (a:N.action)
  : Lemma (match S.dispatch b names init w a with
    | S.Next u -> live bind u
    | S.Leak _ next -> forall sk. live bind (next sk)
    | S.Run i cell bytes cap fuel next -> w.at i == Some cell /\ cell.live /\ bind cell.side cell.intended cell.local /\
      D.supported (k.drive cell.side cell.local w.rng bytes cap fuel) (after bind next)) =
  match a with
  | N.Start role name ->
    eliminate forall nm. (match S.resolve nm names with
      | None -> bind N.Client None (init.client nm)
      | Some x -> bind N.Client (Some x.point) (init.client nm) /\
        bind N.Server (Some x.point) (init.server nm x.leaf x.point)) with name;
    (match role,S.resolve name names with
     | N.Client,None | N.Server,None | N.Client,Some _ | N.Server,Some _ -> ())
  | N.Feed i _ | N.Disconnect i -> (match w.at i with | None | Some _ -> ())
  | N.CorruptSigningKey name -> (match S.resolve name names with | None | Some _ -> ())
  | N.Drive i n cap -> (match w.at i with
    | Some x -> if x.live && cap <= w.output_left && w.work_left > 0 then
      committed bind k w a i x (min n (B.length x.pending)) cap (min b.per_drive w.work_left)
    | None -> ())
