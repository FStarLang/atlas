module Atlas.KeySchedule.ActiveInitializedProjection

module P = Atlas.KeySchedule.ActiveTraceProjection
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveCut
module K = Atlas.KeySchedule.ActiveSessionChain
module Start = Atlas.KeySchedule.ActiveSessionStart
module D = SSProve.Distribution
module B = TLS13.Bytes

type domain (a:Type0) = N.role -> a -> prop
let initializes (#a:Type0) (inv:domain a) (k:N.kernel a) =
  forall (c:N.cell a) name. Start.from k c name ==> inv c.side c.local

let implements (#a #b:Type0) (inv:domain a) (k:N.kernel a) (p:a -> b) (spec:P.contract b) =
  forall (r:N.role) (x:a) (hist:N.rng_history) (input:B.bytes) (cap work:nat). inv r x ==>
    D.supported (k.drive r x hist input cap work)
      (fun q -> inv r q.local' /\ spec r (p x) hist input cap work (P.quantum p q))

let at (#a #b:Type0) (inv:domain a) (p:a -> b) (spec:P.contract b) (k:N.kernel a{implements inv k p spec})
  (r:N.role) (x:a{inv r x}) (h:N.rng_history) (bs:B.bytes) (cap w:nat) :
  Lemma (D.supported (k.drive r x h bs cap w) (fun q -> inv r q.local' /\ spec r (p x) h bs cap w (P.quantum p q))) =
  eliminate forall (role:N.role) (v:a) (hist:N.rng_history) (bytes:B.bytes) (c fuel:nat). inv role v ==>
    D.supported (k.drive role v hist bytes c fuel) (fun q -> inv role q.local' /\ spec role (p v) hist bytes c fuel (P.quantum p q))
  with r x h bs cap w

let latest (#a:Type0) (inv:domain a) (ts:list (C.tick a)) (i:N.sid) =
  match K.last i ts with | None -> True | Some (r,_,x,_) -> inv r x

let rec history (#a #b:Type0) (inv:domain a) (p:a -> b) (spec:P.contract b)
  (k:N.kernel a{initializes inv k /\ implements inv k p spec}) (ts:list (C.tick a)) :
  Lemma (requires C.valid k ts /\ Start.firsts k ts /\ K.chain ts)
    (ensures P.steps spec (P.trace p ts) /\ (forall i. latest inv ts i)) (decreases ts) =
  match ts with
  | [] -> ()
  | C.Quiet _::tl -> history inv p spec k tl
  | C.Ran i c input cap work q::tl ->
    history inv p spec k tl; P.logs p tl;
    (match K.last i tl with
     | Some _ -> assert (latest inv tl i)
     | None ->
       eliminate exists name. Start.from k c name with (
         eliminate forall (cell:N.cell a) nm. Start.from k cell nm ==> inv cell.side cell.local with c name));
    assert (inv c.side c.local);
    let hist = C.rng tl in
    let post (out:N.quantum a c.side (B.length input) cap) =
      inv c.side out.local' /\ spec c.side (p c.local) hist input cap work (P.quantum p out) in
    eliminate forall (r:N.role) (x:a) (h:N.rng_history) (bytes:B.bytes) (n w:nat). inv r x ==>
      D.supported (k.drive r x h bytes n w) (fun out -> inv r out.local' /\ spec r (p x) h bytes n w (P.quantum p out))
    with c.side c.local hist input cap work;
    C.on_branch (k.drive c.side c.local hist input cap work) q post;
    introduce forall j. latest inv ts j with (if i <> j then assert (latest inv tl j))

let sampled (#a #b:Type0) (inv:domain a) (p:a -> b) (spec:P.contract b) (lim:N.limits)
  (k:N.kernel a{initializes inv k /\ implements inv k p spec}) (adv:N.strategy) :
  Lemma (D.supported (T.experiment lim k adv) (fun st -> P.steps spec (P.trace p st.T.past) /\ (forall i. latest inv st.past i))) =
  let one (st:T.state a) : Lemma (T.invariant k st ==> P.steps spec (P.trace p st.past) /\ (forall i. latest inv st.past i)) =
    if T.invariant k st then history inv p spec k st.past in
  FStar.Classical.forall_intro one;
  D.supported_mono (T.experiment lim k adv) (T.invariant k) (fun st -> P.steps spec (P.trace p st.past) /\ (forall i. latest inv st.past i))

let occupied (#a:Type0) (inv:domain a) (w:N.world a) =
  forall i (c:N.cell a). w.at i == Some c ==> inv c.side c.local

let holds (#a #b:Type0) (inv:domain a) (p:a -> b) (spec:P.contract b) (st:T.state a) =
  occupied inv st.world /\ P.steps spec (P.trace p st.past)

private let allocated (#a:Type0) (inv:domain a) (k:N.kernel a{initializes inv k}) (c:N.cell a{Start.initial k c}) :
  Lemma (inv c.side c.local) =
  eliminate exists name. Start.from k c name with (
    eliminate forall (cell:N.cell a) nm. Start.from k cell nm ==> inv cell.side cell.local with c name)

let from_history (#a #b:Type0) (inv:domain a) (p:a -> b) (spec:P.contract b)
  (k:N.kernel a{initializes inv k /\ implements inv k p spec}) (st:T.state a{T.invariant k st}) :
  Lemma (holds inv p spec st) =
  history inv p spec k st.past;
  introduce forall i (c:N.cell a). st.world.at i == Some c ==> inv c.side c.local with (
    if st.world.at i == Some c then (
      assert (K.slot st.world st.past i /\ Start.fresh k st.world st.past i /\ latest inv st.past i);
      match K.last i st.past with | Some _ -> () | None -> allocated inv k c))

private let rec pullback (#a #b:Type0) (d:D.dist a) (f:a -> b) (pred:b -> prop) :
  Lemma (requires D.supported (D.map f d) pred) (ensures D.supported d (fun x -> pred (f x))) (decreases d) =
  match d with | D.Return _ | D.Abort -> () | D.Choice l r | D.Weighted _ l r -> pullback l f pred; pullback r f pred

private let disabled (#a:Type0) (lim:N.limits) (w:N.world a) (act:N.action) :
  Lemma (requires not (T.enabled lim w act))
    (ensures (match act with | N.Drive i _ cap -> (match w.at i with
       | Some c -> not c.live || cap > w.output_left || w.work_left = 0 | _ -> True) | _ -> True)) =
  match act with | N.Drive i _ _ -> (match w.at i with | None | Some _ -> ()) | _ -> ()

// A reduction may substitute a draw outside the original sampler's support.
// Resuming only needs the actual occupied slots and the projected prefix.
let step (#a #b:Type0) (inv:domain a) (p:a -> b) (spec:P.contract b) (lim:N.limits)
  (k:N.kernel a{initializes inv k /\ implements inv k p spec}) (st:T.state a{holds inv p spec st}) (act:N.action) :
  Lemma (D.supported (T.step lim k st act) (holds inv p spec)) =
  let w = st.world in let ok = holds inv p spec in
  if not (T.enabled lim w act) then (
    let d = T.quiet lim k st act in let tick = C.Quiet (T.disclosure k act) in
    let frame (u:T.state a) = Start.frame k w u.world in
    let past (u:T.state a) = u.past == tick::st.past in
    let free (i:N.sid) : Lemma (i >= w.next ==> w.at i == None) = assert (K.slot w st.past i) in
    FStar.Classical.forall_intro free;
    disabled lim w act;
    Start.quiet_step lim k w act;
    pullback d (fun u -> u.T.world) (Start.frame k w);
    let one (u:T.state a) : Lemma (frame u /\ past u ==> ok u) =
      if frame u /\ past u then
        introduce forall i (c:N.cell a). u.world.at i == Some c ==> inv c.side c.local with (
          if u.world.at i == Some c then (
            assert (Start.framed k w u.world i);
            match w.at i with | None -> allocated inv k c | Some old -> assert (inv old.side old.local))) in
    FStar.Classical.forall_intro one; D.supported_conj d frame past;
    D.supported_mono d (fun u -> frame u /\ past u) ok)
  else (
    let N.Drive i offered cap = act in let Some c = w.at i in
    let n = min offered (B.length c.pending) in let input = B.take n c.pending in let work = min lim.per_drive w.work_left in
    let d = k.drive c.side c.local w.rng input cap work in
    let finish = T.drive_result k st i c n cap work act in
    let post (q:N.quantum a c.side (B.length input) cap) =
      inv c.side q.local' /\ spec c.side (p c.local) w.rng input cap work (P.quantum p q) in
    eliminate forall (r:N.role) (x:a) (h:N.rng_history) (bytes:B.bytes) (n w:nat). inv r x ==>
      D.supported (k.drive r x h bytes n w) (fun q -> inv r q.local' /\ spec r (p x) h bytes n w (P.quantum p q))
    with c.side c.local w.rng input cap work;
    P.logs p st.past;
    let one q : Lemma (post q ==> D.supported (finish q) ok) =
      if post q then (
        let u = T.driven k st i c n cap work act q in K.drive_table w i c n cap work q;
        introduce forall j (cell:N.cell a). u.world.at j == Some cell ==> inv cell.side cell.local with (
          if u.world.at j == Some cell && j <> i then assert (w.at j == Some cell));
        assert (ok u)) in
    FStar.Classical.forall_intro one; D.supported_mono d post (fun q -> D.supported (finish q) ok);
    D.supported_bind d finish ok; T.driven_step lim k st i offered cap c)

let rec run (#a #b:Type0) (inv:domain a) (p:a -> b) (spec:P.contract b) (lim:N.limits)
  (k:N.kernel a{initializes inv k /\ implements inv k p spec}) (adv:N.strategy) (fuel:nat) (st:T.state a{holds inv p spec st}) :
  Lemma (D.supported (T.run lim k adv fuel st) (holds inv p spec)) (decreases fuel) =
  if fuel > 0 then (
    let ok = holds inv p spec in let next = T.run lim k adv (fuel-1) in let follow = T.follow lim k st next in
    let sub (u:T.state a) : Lemma (ok u ==> D.supported (next u) ok) =
      if ok u then run inv p spec lim k adv (fuel-1) u in
    FStar.Classical.forall_intro sub;
    let one choice : Lemma (D.supported (follow choice) ok) = match choice with | None -> () | Some act ->
      let d = T.step lim k st act in step inv p spec lim k st act;
      D.supported_mono d ok (fun u -> D.supported (next u) ok); D.supported_bind d next ok in
    FStar.Classical.forall_intro one; D.supported_all (adv st.world.public_log) (fun ch -> D.supported (follow ch) ok);
    D.supported_bind (adv st.world.public_log) follow ok; T.unfold_run lim k adv fuel st)
