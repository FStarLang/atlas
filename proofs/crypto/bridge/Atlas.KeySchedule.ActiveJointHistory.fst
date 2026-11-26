module Atlas.KeySchedule.ActiveJointHistory

module N = Atlas.KeySchedule.ActiveHandshake
module S = Atlas.KeySchedule.ActiveCredentialScheduler
module C = Atlas.KeySchedule.ActiveCredentialCoupling
module U = Atlas.KeySchedule.ActiveCredentialUnion
module P = Atlas.KeySchedule.ActiveCredentialProjection
module H = Atlas.KeySchedule.ActiveCredentialHistory
module R = Atlas.KeySchedule.ActiveNativeReport
module A = Atlas.KeySchedule.ActiveAliases
module L = FStar.List.Tot
module B = TLS13.Bytes
module D = SSProve.Distribution
module Mon = Atlas.KeySchedule.ActiveOnlineReport
module Bounds = Atlas.KeySchedule.ActiveTranscriptBounds
module Prefix = Atlas.KeySchedule.ActivePrefix
module V = Atlas.KeySchedule.ClientSignature
module Reader = Atlas.KeySchedule.ActiveCredentialReceipt
module CS = TLS13.Spec.StateMachine

let exact (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (pair:N.world s & U.state n c) =
  let w,st = pair in
  R.fits n w.signatures /\
  (forall (j:P.index c). let p = (prov.cred j).verification_point in
    (st j).seen == R.seen n p w.signatures [] /\ (st j).exposed == L.mem p w.exposed)

let batch (#s:Type0) (i:N.sid) (cell:N.cell s) (#av #cap:nat) (q:N.quantum s cell.side av cap) =
  match cell.side,cell.intended with
  | N.Server,Some p -> N.tag_attempts i p q.attempts
  | _,_ -> []

let delta (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c)
  (i:N.sid) (cell:N.cell s) (#av #cap:nat) (q:N.quantum s cell.side av cap) (st next:U.state n c) =
  let xs = batch i cell q in R.fits n xs /\
  (forall (j:P.index c). let p = (prov.cred j).verification_point in
    (next j).seen == R.seen n p xs (st j).seen /\ (next j).exposed == (st j).exposed)

let local (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (k:N.kernel s) (mark:C.update s n c) =
  forall i (cell:N.cell s) first hist bytes cap (fuel:pos) (st:U.state n c).
    D.supported (k.drive cell.side cell.local hist bytes cap fuel)
      (fun q -> delta prov i cell q st (mark i cell first q st))

let idle (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c)
  (i:N.sid) (cell:N.cell s) (#av #cap:nat) (q:N.quantum s cell.side av cap)
  (st:U.state n c) : Lemma (requires q.attempts == [] \/ cell.side == N.Client)
    (ensures delta prov i cell q st st) =
  match cell.side,cell.intended with | N.Server,Some _ -> () | _,_ -> ()

let sign (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (j:P.index c)
  (i:N.sid) (cell:N.cell s{cell.side == N.Server /\ cell.intended == Some (prov.cred j).verification_point})
  (#av #cap:nat) (q:N.quantum s N.Server av cap) (t:Prefix.transcript n) (st:U.state n c)
  : Lemma (requires (exists result. q.attempts == [{N.transcript=t;result=result}]))
    (ensures delta prov i cell q st (U.put st j {(st j) with seen=t::(st j).seen})) =
  let [a] = q.attempts in
  H.batch prov st j j i [a];
  let one (k:P.index c) : Lemma
    (let u = U.put st j {(st j) with seen=t::(st j).seen} in
     (u k).seen == R.seen n (prov.cred k).verification_point (batch i cell q) (st k).seen /\
     (u k).exposed == (st k).exposed) =
    H.batch prov st j k i [a] in
  FStar.Classical.forall_intro one

private let lift (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (k:N.kernel s)
  (raw:C.update s n c{local prov k raw}) (mark:C.update s n c)
  (one:(i:N.sid -> cell:N.cell s -> first:bool -> #av:nat -> #cap:nat ->
    q:N.quantum s cell.side av cap -> st:U.state n c ->
    Lemma (delta prov i cell q st (raw i cell first q st) ==> delta prov i cell q st (mark i cell first q st))))
  : Lemma (local prov k mark) =
  introduce forall i (cell:N.cell s) first hist bytes cap (fuel:pos) (st:U.state n c).
    D.supported (k.drive cell.side cell.local hist bytes cap fuel)
      (fun q -> delta prov i cell q st (mark i cell first q st))
  with (
    eliminate forall id (x:N.cell s) f hist data budget (count:pos) (u:U.state n c).
      D.supported (k.drive x.side x.local hist data budget count)
        (fun q -> delta prov id x q u (raw id x f q u))
      with i cell first hist bytes cap fuel st;
    FStar.Classical.forall_intro (fun (q:N.quantum s cell.side (B.length bytes) cap) -> one i cell first q st);
    D.supported_mono (k.drive cell.side cell.local hist bytes cap fuel)
      (fun q -> delta prov i cell q st (raw i cell first q st))
      (fun q -> delta prov i cell q st (mark i cell first q st)))

let monitored (#s:Type0) (#c:pos) (prov:U.provisioning c) (k:N.kernel s)
  (names:list (S.published c)) (project:s -> CS.connection_state) (r:Reader.reader)
  (input:Prefix.cv_input Bounds.limit) (v:V.verifier) (signed:Mon.signing_update s c)
  : Lemma (requires local prov k (fun i cell _ #av #cap q st -> signed i cell q st))
    (ensures local prov k (Mon.marked names project r prov input v signed)) =
  let mark = Mon.marked names project r prov input v signed in
  let one (i:N.sid) (cell:N.cell s) (first:bool) (#av #cap:nat) (q:N.quantum s cell.side av cap)
    (st:U.state Bounds.limit c) : Lemma
    (delta prov i cell q st (signed i cell q st) ==> delta prov i cell q st (mark i cell first q st)) =
    match Mon.observe names project r cell first q with | None | Some (_,_) -> () in
  lift prov k (fun i cell _ #av #cap q st -> signed i cell q st) mark one

let rec fits_append (n:nat) (xs ys:list Atlas.KeySchedule.ActiveCut.stamped)
  : Lemma (requires R.fits n xs /\ R.fits n ys)
    (ensures R.fits n (L.append xs ys)) (decreases xs) =
  match xs with | [] -> () | (_,_,_)::tl -> fits_append n tl ys

private let drives (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c)
  (w u:N.world s) (st next:U.state n c) (i:N.sid) (cell:N.cell s) (#av #cap:nat)
  (q:N.quantum s cell.side av cap)
  : Lemma (requires exact prov (w,st) /\ delta prov i cell q st next /\ u.exposed == w.exposed /\
    u.signatures == L.append w.signatures (batch i cell q))
    (ensures exact prov (u,next)) =
  let xs = batch i cell q in
  fits_append n w.signatures xs;
  let one (j:P.index c) : Lemma (let p = (prov.cred j).verification_point in
    (next j).seen == R.seen n p u.signatures [] /\ (next j).exposed == L.mem p u.exposed) =
    H.append n (prov.cred j).verification_point w.signatures xs [] in
  FStar.Classical.forall_intro one

let round (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (bs:list (A.binding prov))
  (k:N.kernel s) (b:N.limits) (init:S.initializers s) (mark:C.update s n c{local prov k mark})
  (w:N.world s) (st:U.state n c{exact prov (w,st)}) (a:N.action) : Lemma
  (let r = S.dispatch b (L.map (S.publish prov) bs) init w a in
   D.supported (C.round prov k mark w st r) (exact prov)) =
  S.journals prov bs b init w a;
  match S.dispatch b (L.map (S.publish prov) bs) init w a with
  | S.Next _ | S.Leak _ _ -> ()
  | S.Run i cell bytes cap fuel next ->
    let first = None? (w.first_keys i) in
    let st' q = mark i cell first q st in
    let d = k.drive cell.side cell.local w.rng bytes cap fuel in
    let good q = delta prov i cell q st (st' q) in
    let ok q = exact prov (next q,st' q) in
    let one (q:N.quantum s cell.side (B.length bytes) cap) : Lemma (good q ==> ok q) =
      if good q then (
        FStar.List.Tot.Properties.append_l_nil w.signatures;
        (match cell.side,cell.intended with | N.Server,Some _ -> () | _,_ -> ());
        drives prov w (next q) st (st' q) i cell q) in
    FStar.Classical.forall_intro one;
    eliminate forall id (x:N.cell s) f hist data budget (count:pos) (u:U.state n c).
      D.supported (k.drive x.side x.local hist data budget count)
        (fun q -> delta prov id x q u (mark id x f q u))
      with i cell first w.rng bytes cap fuel st;
    D.supported_mono d (fun q -> delta prov i cell q st (mark i cell first q st))
      (fun q -> exact prov (next q,mark i cell (None? (w.first_keys i)) q st));
    C.support_drive prov k mark w st i cell bytes cap fuel next (exact prov)

let rec invariant (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (bs:list (A.binding prov))
  (k:N.kernel s) (b:N.limits) (init:S.initializers s) (mark:C.update s n c{local prov k mark})
  (a:N.strategy) (steps:nat) (pair:(N.world s & U.state n c){exact prov pair})
  : Lemma (D.supported (C.interact prov k b (L.map (S.publish prov) bs) init mark a steps pair) (exact prov))
    (decreases steps) =
  let w,st = pair in
  if steps = 0 then () else (
    let names = L.map (S.publish prov) bs in
    let next = C.interact prov k b names init mark a (steps-1) in
    let ok = exact #s #n prov in
    let follow = C.follow prov k b names init mark w st next in
    let one (act:option N.action) : Lemma (D.supported (follow act) ok) =
      match act with
      | None -> ()
      | Some op ->
        round prov bs k b init mark w st op;
        let d = C.round prov k mark w st (S.dispatch b names init w op) in
        let sub u : Lemma (ok u ==> D.supported (next u) ok) =
          if ok u then invariant prov bs k b init mark a (steps-1) u in
        FStar.Classical.forall_intro sub;
        D.supported_mono d ok (fun u -> D.supported (next u) ok);
        D.supported_bind d next ok in
    FStar.Classical.forall_intro one;
    D.supported_all (a w.public_log) (fun act -> D.supported (follow act) ok);
    D.supported_bind (a w.public_log) follow ok;
    assert_norm (C.interact prov k b names init mark a steps pair == D.bind (a w.public_log) follow))

let experiment (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (bs:list (A.binding prov))
  (k:N.kernel s) (b:N.limits) (init:S.initializers s) (mark:C.update s n c{local prov k mark})
  (a:N.strategy) : Lemma
  (D.supported (C.interact prov k b (L.map (S.publish prov) bs) init mark a b.actions
    (N.initial b,U.initial)) (exact prov)) =
  invariant prov bs k b init mark a b.actions (N.initial b,U.initial)
