module Atlas.KeySchedule.ActivePairInterleaving

module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module B = TLS13.Bytes
open Atlas.KeySchedule.ActiveHandshake
open FStar.Real

// Local state is unknown only at the two selected IDs. In particular,
// even their live bits, input queues and intended identities still agree.
let slot (#s:Type0) (hidden:bool) (x y:option (N.cell s)) = match x,y with
  | None,None -> True
  | Some c,Some d -> {c with local=d.local} == d /\ (not hidden ==> c.local == d.local)
  | _ -> False

let agrees (#s:Type0) (mask:N.sid -> bool) (w u:N.world s) =
  {w with at=u.at; first_keys=u.first_keys} == u /\
  (forall i. w.first_keys i == u.first_keys i /\ slot (mask i) (w.at i) (u.at i))

let records (#s:Type0) (mask:N.sid -> bool) (w u:N.world s) (i:N.sid) (point:option N.point)
  (#r:N.role) (e:N.milestone r) :
  Lemma (requires agrees mask w u)
    (ensures agrees mask (N.record w i point (Some e)) (N.record u i point (Some e))) =
  match e with | N.VerifiedServerFinished _ | N.VerifiedOutsideProfile _ | N.ProducedServerFinished _ | N.VerifiedClientFinished -> ()

let rec recorded (#s:Type0) (mask:N.sid -> bool) (w u:N.world s) (i:N.sid) (point:option N.point)
  (#r:N.role) (es:list (N.milestone r)) :
  Lemma (requires agrees mask w u)
    (ensures agrees mask (N.record_many w i point es) (N.record_many u i point es)) (decreases es) =
  match es with | [] -> () | e::tl ->
    records mask w u i point e;
    recorded mask (N.record w i point (Some e)) (N.record u i point (Some e)) i point tl

let drive (#s:Type0) (mask:N.sid -> bool) (w u:N.world s) (i:N.sid) (c:N.cell s)
  (n:nat{n <= B.length c.pending}) (cap:nat{cap <= w.output_left /\ cap <= u.output_left})
  (fuel:nat{fuel <= w.work_left /\ fuel <= u.work_left}) (q:N.quantum s c.side n cap) :
  Lemma (requires agrees mask w u)
    (ensures agrees mask (N.finish_drive w i c n cap fuel q) (N.finish_drive u i c n cap fuel q)) =
  let sigs = match c.side,c.intended with | N.Server,Some p ->
    FStar.List.Tot.append w.signatures (N.tag_attempts i p q.attempts) | _ -> w.signatures in
  let prep (z:N.world s{z.work_left >= fuel /\ z.output_left >= cap}) =
    {z with output_left=z.output_left-cap; work_left=z.work_left-fuel; signatures=sigs;
      rng=FStar.List.Tot.append z.rng q.draws} in
  recorded mask (prep w) (prep u) i c.intended q.milestones;
  match c.side,c.intended with | N.Server,Some _ | _ -> ()

let target (#s:Type0) (mask:N.sid -> bool) (w:N.world s) (act:N.action) : bool =
  match act with | N.Drive i _ cap -> mask i && (match w.at i with
    | Some c -> c.live && cap <= w.output_left && w.work_left > 0 | None -> false)
  | _ -> false

let tests (#s:Type0) (mask:N.sid -> bool) (left right:N.world s -> GTot real) =
  forall w u. agrees mask w u ==> left w == right u

let log (#s:Type0) (act:N.action) (z:N.world s) (reply:N.reply) = {z with public_log=(act,reply)::z.public_log}

let put (#s:Type0) (mask:N.sid -> bool) (w u:N.world s) (i:N.sid) (c d:N.cell s) :
  Lemma (requires agrees mask w u /\ slot (mask i) (Some c) (Some d))
    (ensures agrees mask (N.put w i c) (N.put u i d)) = ()

let ordinary (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s) (w u:N.world s)
  (act:N.action) (l r:N.world s -> GTot real) :
  Lemma (requires agrees mask w u /\ not (target mask w act) /\ tests mask l r)
    (ensures not (target mask u act) /\ G.expect (N.step b k w act) l == G.expect (N.step b k u act) r) =
  let finish (x y:N.world s{agrees mask x y}) (reply:N.reply) : Lemma
    (l (log act x reply) == r (log act y reply)) =
    assert (agrees mask (log act x reply) (log act y reply));
    eliminate forall w u. agrees mask w u ==> l w == r u with (log act x reply) (log act y reply) in
  finish w u N.Refused;
  match act with
  | N.Start side name ->
    if w.next < b.sessions then (
      let start (side:N.role) (pt:option N.point{side == N.Server ==> Some? pt}) (local:s) : Lemma
        (let c:N.cell s = {side;intended=pt;local;live=true;pending=B.empty} in
         l (log act (N.put {w with next=w.next+1} w.next c) (N.Started w.next)) ==
         r (log act (N.put {u with next=u.next+1} u.next c) (N.Started u.next))) =
        let c:N.cell s = {side;intended=pt;local;live=true;pending=B.empty} in
        let x = {w with next=w.next+1} in let y = {u with next=u.next+1} in
        put mask x y w.next c c; finish (N.put x w.next c) (N.put y u.next c) (N.Started w.next) in
      match side,N.lookup name k.credentials with
      | N.Client,None -> start side None (k.init_client name)
      | N.Client,Some cr -> start side (Some cr.verification_point) (k.init_client name)
      | N.Server,Some cr -> start side (Some cr.verification_point) (k.init_server name cr)
      | N.Server,None -> ())
  | N.CorruptSigningKey name -> (match N.lookup name k.credentials with | None -> () | Some cr ->
    finish {w with exposed=cr.verification_point::w.exposed} {u with exposed=cr.verification_point::u.exposed} (N.Disclosed cr.scalar))
  | N.Feed i bytes -> (match w.at i,u.at i with | Some c,Some d ->
    if c.live && B.length bytes <= w.input_left then (
      let x = {w with input_left=w.input_left-B.length bytes} in let y = {u with input_left=u.input_left-B.length bytes} in
      let c = {c with pending=B.append c.pending bytes} in let d = {d with pending=B.append d.pending bytes} in
      put mask x y i c d; finish (N.put x i c) (N.put y i d) N.Ok)
    | _,_ -> ())

  | N.Disconnect i -> (match w.at i,u.at i with | Some c,Some d ->
    if c.live then (let c = {c with live=false} in let d = {d with live=false} in
      put mask w u i c d; finish (N.put w i c) (N.put u i d) N.Ok)
    | _,_ -> ())
  | N.Drive i offered cap -> (match w.at i,u.at i with | Some c,Some d ->
    if c.live && cap <= w.output_left && w.work_left > 0 then (
      assert (c == d);
      let n = min offered (B.length c.pending) in let fuel = min b.per_drive w.work_left in
      let law = k.drive c.side c.local w.rng (B.take n c.pending) cap fuel in
      let a = N.drive_answer w i c n cap fuel act in let a' = N.drive_answer u i c n cap fuel act in
      N.scheduled_drive b k w i c offered cap; N.scheduled_drive b k u i c offered cap;
      let rec same (dist:D.dist (N.quantum s c.side n cap)) :
        Lemma (G.expect (D.bind dist a) l == G.expect (D.bind dist a') r) (decreases dist) =
        match dist with | D.Abort -> () | D.Choice x y | D.Weighted _ x y -> same x; same y
        | D.Return q -> drive mask w u i c n cap fuel q;
          finish (N.finish_drive w i c n cap fuel q) (N.finish_drive u i c n cap fuel q) (N.Output q.emitted q.outcome) in
      same law)
    | _,_ -> ())

noeq type boundary (s:Type0) =
  | Ended : N.world s -> boundary s
  | DriveAt : N.world s -> i:N.sid -> offered:nat -> cap:nat -> remaining:nat -> boundary s

let advance (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s)
  (w:N.world s) (fuel:nat) (next:N.world s -> D.dist (boundary s)) (choice:option N.action) =
  match choice with | None -> D.Return (Ended w) | Some act ->
    match act with | N.Drive i offered cap -> if target mask w act then D.Return (DriveAt w i offered cap fuel)
      else D.bind (N.step b k w act) next
    | _ -> D.bind (N.step b k w act) next

let rec until (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (fuel:nat) (w:N.world s) : Tot (D.dist (boundary s)) (decreases fuel) =
  if fuel = 0 then D.Return (Ended w) else
    D.bind (a w.public_log) (advance mask b k w (fuel-1) (until mask b k a (fuel-1)))

let resume (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (x:boundary s) =
  match x with | Ended w -> D.Return w | DriveAt w i offered cap fuel ->
    N.follow b k w (N.interact b k a fuel) (Some (N.Drive i offered cap))

let unfold_until (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s) (a:N.strategy) (fuel:pos) (w:N.world s) :
  Lemma (until mask b k a fuel w == D.bind (a w.public_log) (advance mask b k w (fuel-1) (until mask b k a (fuel-1)))) =
  assert_norm (until mask b k a fuel w == (if fuel = 0 then D.Return (Ended w) else
    D.bind (a w.public_log) (advance mask b k w (fuel-1) (until mask b k a (fuel-1)))))

let rec exact (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s) (a:N.strategy) (fuel:nat) (w:N.world s) :
  Lemma (D.bind (until mask b k a fuel w) (resume b k a) == N.interact b k a fuel w) (decreases fuel) =
  if fuel > 0 then (
    N.scheduled_round b k a fuel w;
    let choices = a w.public_log in let next = until mask b k a (fuel-1) in
    let at = advance mask b k w (fuel-1) next in let run = N.interact b k a (fuel-1) in
    let continue = resume b k a in
    unfold_until mask b k a fuel w;
    let one (choice:option N.action) : Lemma (D.bind (at choice) continue == N.follow b k w run choice) =
      match choice with | None -> () | Some act ->
      if target mask w act then (match act with | N.Drive _ _ _ -> () | _ -> false_elim ()) else (
        let d = N.step b k w act in
        (match act with | N.Drive _ _ _ | _ -> assert (at choice == D.bind d next));
        FStar.Classical.forall_intro (exact mask b k a (fuel-1));
        D.bind_assoc d next continue;
        D.bind_ext d (fun u -> D.bind (next u) continue) run) in
    FStar.Classical.forall_intro one;
    D.bind_assoc choices at continue;
    D.bind_ext choices (fun choice -> D.bind (at choice) continue) (N.follow b k w run))

let aligned (#s:Type0) (mask:N.sid -> bool) (x y:boundary s) =
  match x,y with | Ended w,Ended u -> agrees mask w u
  | DriveAt w i o c f,DriveAt u j p d g -> agrees mask w u /\ i == j /\ o == p /\ c == d /\ f == g
  | _ -> False

private let rec same_expect (#s:Type0) (d:D.dist s) (l r:s -> GTot real) :
  Lemma (requires forall x. l x == r x) (ensures G.expect d l == G.expect d r) (decreases d) =
  match d with | D.Weighted _ x y | D.Choice x y -> same_expect x l r; same_expect y l r | _ -> ()

let rec masked (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (fuel:nat) (w u:N.world s) (l r:boundary s -> GTot real) :
  Lemma (requires agrees mask w u /\ (forall x y. aligned mask x y ==> l x == r y))
    (ensures G.expect (until mask b k a fuel w) l == G.expect (until mask b k a fuel u) r) (decreases fuel) =
  if fuel = 0 then assert (aligned mask (Ended w) (Ended u)) else (
    let next = until mask b k a (fuel-1) in let choices = a w.public_log in
    let x = advance mask b k w (fuel-1) next in let y = advance mask b k u (fuel-1) next in
    let left ch = G.expect (x ch) l in let right ch = G.expect (y ch) r in
    let f v = G.expect (next v) l in let g v = G.expect (next v) r in
    let ih v z : Lemma (agrees mask v z ==> f v == g z) =
      if agrees mask v z then masked mask b k a (fuel-1) v z l r in
    FStar.Classical.forall_intro_2 ih;
    let one (ch:option N.action) : Lemma (left ch == right ch) =
      match ch with | None -> assert (aligned mask (Ended w) (Ended u)) | Some act ->
      (match act with | N.Drive i o c -> (match w.at i,u.at i with | Some _,Some _ | _,_ -> ())
       | _ -> ());
      if target mask w act then (match act with | N.Drive i o c ->
        assert (aligned mask (DriveAt w i o c (fuel-1)) (DriveAt u i o c (fuel-1))) | _ -> false_elim ())
      else (
        ordinary mask b k w u act f g;
        G.bind (N.step b k w act) next l; G.bind (N.step b k u act) next r;
        match act with | N.Drive _ _ _ | _ -> ()) in
    FStar.Classical.forall_intro one;
    G.bind choices x l; G.bind choices y r;
    same_expect choices left right;
    unfold_until mask b k a fuel w; unfold_until mask b k a fuel u)
