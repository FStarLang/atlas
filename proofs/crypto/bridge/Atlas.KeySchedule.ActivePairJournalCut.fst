module Atlas.KeySchedule.ActivePairJournalCut

module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActivePairInterleaving
module D = SSProve.Distribution

// Keep the native past only on the proof side. The network choice is
// sampled once; resumption must not ask the strategy for it again.
noeq type boundary (s:Type0) =
  | Ended : T.state s -> boundary s
  | DriveAt : T.state s -> N.sid -> nat -> nat -> nat -> boundary s

let erase (#s:Type0) (z:boundary s) = match z with
  | Ended st -> I.Ended st.world
  | DriveAt st i o c r -> I.DriveAt st.world i o c r

let advance (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s) (st:T.state s)
  (remaining:nat) (next:T.state s -> D.dist (boundary s)) (choice:option N.action) =
  match choice with | None -> D.Return (Ended st) | Some act ->
    match act with | N.Drive i o c -> if I.target mask st.world act then D.Return (DriveAt st i o c remaining)
      else D.bind (T.step b k st act) next
    | _ -> D.bind (T.step b k st act) next

let rec until (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (fuel:nat) (st:T.state s) : Tot (D.dist (boundary s)) (decreases fuel) =
  if fuel = 0 then D.Return (Ended st) else
    D.bind (a st.world.public_log) (advance mask b k st (fuel-1) (until mask b k a (fuel-1)))

let unfold_until (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (fuel:pos) (st:T.state s) : Lemma (until mask b k a fuel st ==
    D.bind (a st.world.public_log) (advance mask b k st (fuel-1) (until mask b k a (fuel-1)))) =
  assert_norm (until mask b k a fuel st == (if fuel = 0 then D.Return (Ended st) else
    D.bind (a st.world.public_log) (advance mask b k st (fuel-1) (until mask b k a (fuel-1)))))

let resume (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (cut:boundary s) =
  match cut with | Ended st -> D.Return st | DriveAt st i o c r ->
    T.follow b k st (T.run b k a r) (Some (N.Drive i o c))

let rec exact (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (fuel:nat) (st:T.state s) : Lemma (D.bind (until mask b k a fuel st) (resume b k a) == T.run b k a fuel st)
    (decreases fuel) =
  if fuel > 0 then (
    let r = fuel-1 in let next = until mask b k a r in let go = resume b k a in
    let choices = a st.world.public_log in let cut = advance mask b k st r next in
    let run = T.run b k a r in let follow = T.follow b k st run in
    unfold_until mask b k a fuel st; T.unfold_run b k a fuel st;
    let one (choice:option N.action) : Lemma (D.bind (cut choice) go == follow choice) =
      match choice with | None -> () | Some act ->
      if I.target mask st.world act then (match act with | N.Drive _ _ _ | _ -> ()) else (
        let d = T.step b k st act in
        (match act with | N.Drive _ _ _ | _ -> assert (cut choice == D.bind d next));
        FStar.Classical.forall_intro (exact mask b k a r);
        D.bind_assoc d next go; D.bind_ext d (fun x -> D.bind (next x) go) run) in
    FStar.Classical.forall_intro one;
    D.bind_assoc choices cut go; D.bind_ext choices (fun c -> D.bind (cut c) go) follow)

let rec projection (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (fuel:nat) (st:T.state s) : Lemma (D.map erase (until mask b k a fuel st) == I.until mask b k a fuel st.world)
    (decreases fuel) =
  if fuel > 0 then (
    let r = fuel-1 in let next = until mask b k a r in let native = I.until mask b k a r in
    let cut = advance mask b k st r next in let plain = I.advance mask b k st.world r native in
    let ret (z:boundary s) = D.Return (erase z) in let world (x:T.state s) : D.dist (N.world s) = D.Return x.world in
    unfold_until mask b k a fuel st; I.unfold_until mask b k a fuel st.world;
    let one (choice:option N.action) : Lemma (D.bind (cut choice) ret == plain choice) =
      match choice with | None -> () | Some act ->
      if I.target mask st.world act then (match act with | N.Drive _ _ _ | _ -> ()) else (
        let d = T.step b k st act in
        (match act with | N.Drive _ _ _ | _ -> assert (cut choice == D.bind d next /\
          plain choice == D.bind (N.step b k st.world act) native));
        let each (x:T.state s) : Lemma (D.bind (next x) ret == D.bind (world x) native) =
          projection mask b k a r x in
        FStar.Classical.forall_intro each;
        D.bind_assoc d next ret; D.bind_assoc d world native;
        D.bind_ext d (fun x -> D.bind (next x) ret) (fun x -> D.bind (world x) native)) in
    FStar.Classical.forall_intro one;
    let choices = a st.world.public_log in
    D.bind_assoc choices cut ret; D.bind_ext choices (fun c -> D.bind (cut c) ret) plain)

module Chain = Atlas.KeySchedule.ActiveSessionChain
module Cut = Atlas.KeySchedule.ActiveCut
module B = TLS13.Bytes

let last (#s:Type0) (i:N.sid) (st:T.state s) = Chain.last i st.past

let ordinary (#s:Type0) (mask:N.sid -> bool) (i:N.sid{mask i}) (b:N.limits) (k:N.kernel s)
  (st:T.state s) (act:N.action{not (I.target mask st.world act)}) :
  Lemma (D.supported (T.step b k st act) (fun x -> last i x == last i st)) =
  let ok (x:T.state s) = last i x == last i st in
  if T.enabled b st.world act then (
    let N.Drive j offered cap = act in let Some c = st.world.at j in
    let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
    let d = k.drive c.side c.local st.world.rng (B.take n c.pending) cap work in
    let cont = T.drive_result k st j c n cap work act in
    T.driven_step b k st j offered cap c;
    let one (q:N.quantum s c.side n cap) : Lemma (D.supported (cont q) ok) =
      assert (i <> j);
      let u = T.driven k st j c n cap work act q in assert (last i u == last i st) in
    FStar.Classical.forall_intro one;
    D.supported_all d (fun q -> D.supported (cont q) ok); D.supported_bind d cont ok)
  else (
    let d = T.quiet b k st act in
    let tick = Cut.Quiet (T.disclosure k act) in
    let post (x:T.state s) = x.past == tick::st.past in
    D.supported_mono d post ok;
    match act with | N.Drive j _ _ -> (match st.world.at j with | None | Some _ -> ()) | _ -> ())

let holds (#s:Type0) (i:N.sid) (before:T.state s) (z:boundary s) =
  match z with | Ended st -> last i st == last i before
  | DriveAt st j o c _ -> last i st == last i before /\ I.target (fun _ -> true) st.world (N.Drive j o c)

let rec frame (#s:Type0) (mask:N.sid -> bool) (i:N.sid{mask i}) (b:N.limits) (k:N.kernel s)
  (a:N.strategy) (fuel:nat) (st:T.state s) :
  Lemma (D.supported (until mask b k a fuel st) (holds i st)) (decreases fuel) =
  if fuel > 0 then (
    let r = fuel-1 in let next = until mask b k a r in let choices = a st.world.public_log in
    let at = advance mask b k st r next in let ok = holds i st in
    unfold_until mask b k a fuel st;
    let one (choice:option N.action) : Lemma (D.supported (at choice) ok) =
      match choice with | None -> () | Some act ->
      if I.target mask st.world act then (match act with | N.Drive _ _ _ | _ -> ()) else (
        let d = T.step b k st act in ordinary mask i b k st act;
        let sub (x:T.state s) : Lemma (last i x == last i st ==> D.supported (next x) ok) =
          if last i x == last i st then (
            frame mask i b k a r x;
            let same (z:boundary s) : Lemma (holds i x z ==> ok z) = match z with | Ended _ | DriveAt _ _ _ _ _ -> () in
            FStar.Classical.forall_intro same; D.supported_mono (next x) (holds i x) ok) in
        FStar.Classical.forall_intro sub;
        D.supported_mono d (fun x -> last i x == last i st) (fun x -> D.supported (next x) ok);
        D.supported_bind d next ok;
        match act with | N.Drive _ _ _ | _ -> ()) in
    FStar.Classical.forall_intro one; D.supported_all choices (fun c -> D.supported (at c) ok);
    D.supported_bind choices at ok)

let at_drive (#s:Type0) (i:N.sid) (ok:s -> prop) (z:boundary s) =
  match z with | Ended _ -> True | DriveAt st j _ _ _ ->
    j == i ==> (match st.world.at i with | Some c -> c.live /\ ok c.local | None -> False)

let retained (#s:Type0) (mask:N.sid -> bool) (i:N.sid{mask i}) (b:N.limits) (k:N.kernel s)
  (a:N.strategy) (fuel:nat) (st:T.state s) (ok:s -> prop) :
  Lemma (requires (match last i st with | Some (_,_,x,live) -> live ==> ok x | None -> False))
    (ensures D.supported (until mask b k a fuel st) (at_drive i ok)) =
  frame mask i b k a fuel st;
  let one (z:boundary s) : Lemma (holds i st z ==> at_drive i ok z) =
    match z with | Ended _ -> () | DriveAt u j _ _ _ -> if i = j then (
      assert (Chain.slot u.world u.past i);
      match last i st,u.world.at i with | Some (_,_,_,_),Some _ -> () | _,_ -> ()) in
  FStar.Classical.forall_intro one; D.supported_mono (until mask b k a fuel st) (holds i st) (at_drive i ok)
