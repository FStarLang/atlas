module Atlas.KeySchedule.ActivePairMonitorErase

module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActivePairInterleaving
module S = Atlas.KeySchedule.ActivePairFlightSuffix
module G = Atlas.KeySchedule.ActiveGhostScore
module B = TLS13.Bytes
module D = SSProve.Distribution
open Atlas.KeySchedule.ActiveHandshake
open FStar.Real

#set-options "--z3rlimit 10"

// The first-acceptance monitor contains application and handshake keys.
// Scheduler decisions and the endpoint kernel do not consult it.
let erase (#s:Type0) (w:N.world s) : N.world s =
  {w with events=[]; first_keys=(fun _ -> None); eligible=[]; server_accepts=[]; bad=false}

private let rec records (#s:Type0) (#role:N.role) (w:N.world s) (i:N.sid) (p:option N.point)
  (es:list (N.milestone role)) :
  Lemma (erase (N.record_many w i p es) == erase w) (decreases es) =
  match es with | [] -> () | e::tl ->
    (match e with | N.ProducedServerFinished _ | N.VerifiedServerFinished _ | N.VerifiedOutsideProfile _ | N.VerifiedClientFinished -> ());
    records (N.record w i p (Some e)) i p tl

let put (#s:Type0) (w:N.world s) (i:N.sid) (c:N.cell s) :
  Lemma (erase (N.put w i c) == N.put (erase w) i c) =
  assert (erase (N.put w i c) == N.put (erase w) i c) by (FStar.Tactics.trefl ())

let drive (#s:Type0) (w:N.world s) (u:N.world s{erase w == erase u}) (i:N.sid) (c:N.cell s)
  (n:nat{n <= B.length c.pending}) (cap:nat{cap <= w.output_left}) (work:nat{work <= w.work_left})
  (q:N.quantum s c.side n cap) :
  Lemma (erase (N.finish_drive w i c n cap work q) == erase (N.finish_drive u i c n cap work q)) =
  let sigs = match c.side,c.intended with | N.Server,Some pt ->
    FStar.List.Tot.append w.signatures (N.tag_attempts i pt q.attempts) | _ -> w.signatures in
  let pre (z:N.world s{cap <= z.output_left /\ work <= z.work_left}) =
    {z with work_left=z.work_left-work;output_left=z.output_left-cap;signatures=sigs;rng=FStar.List.Tot.append z.rng q.draws} in
  records (pre w) i c.intended q.milestones; records (pre u) i c.intended q.milestones;
  let cell = {c with local=q.local';live=q.outcome = N.Running;pending=B.drop q.consumed c.pending} in
  put (N.record_many (pre w) i c.intended q.milestones) i cell;
  put (N.record_many (pre u) i c.intended q.milestones) i cell;
  match c.side,c.intended with | N.Server,Some _ | _ -> ()

let ignore_events (#s:Type0) (w:N.world s) (i:N.sid) (c:N.cell s)
  (n:nat{n <= B.length c.pending}) (cap:nat{cap <= w.output_left}) (work:nat{work <= w.work_left})
  (q:N.quantum s c.side n cap) :
  Lemma (erase (N.finish_drive w i c n cap work q) == erase (N.finish_drive w i c n cap work {q with milestones=[]})) =
  let sigs = match c.side,c.intended with | N.Server,Some pt ->
    FStar.List.Tot.append w.signatures (N.tag_attempts i pt q.attempts) | _ -> w.signatures in
  let pre = {w with work_left=w.work_left-work;output_left=w.output_left-cap;signatures=sigs;rng=FStar.List.Tot.append w.rng q.draws} in
  let cell = {c with local=q.local';live=q.outcome = N.Running;pending=B.drop q.consumed c.pending} in
  records pre i c.intended q.milestones;
  put (N.record_many pre i c.intended q.milestones) i cell; put pre i cell;
  match c.side,c.intended with | N.Server,Some _ | _ -> ()

let compatible (#s:Type0) (l r:N.world s -> GTot real) =
  forall w u. erase w == erase u ==> l w == r u

let step (#s:Type0) (b:N.limits) (k:N.kernel s) (w:N.world s) (u:N.world s{erase w == erase u})
  (act:N.action) (l r:N.world s -> GTot real) :
  Lemma (requires compatible l r) (ensures G.expect (N.step b k w act) l == G.expect (N.step b k u act) r) =
  let reply (x:N.world s) (y:N.world s{erase x == erase y}) (v:N.reply) :
    Lemma (l (I.log act x v) == r (I.log act y v)) =
    eliminate forall w u. erase w == erase u ==> l w == r u with (I.log act x v) (I.log act y v) in
  reply w u N.Refused;
  match act with
  | N.Start side name ->
    if w.next < b.sessions then (
      let start (side:N.role) (p:option N.point{side == N.Server ==> Some? p}) (local:s) : Lemma
        (let c:N.cell s = {side;intended=p;local;live=true;pending=B.empty} in
          l (I.log act (N.put {w with next=w.next+1} w.next c) (N.Started w.next)) ==
          r (I.log act (N.put {u with next=u.next+1} u.next c) (N.Started u.next))) =
        let c:N.cell s = {side;intended=p;local;live=true;pending=B.empty} in
        put {w with next=w.next+1} w.next c; put {u with next=u.next+1} u.next c;
        reply (N.put {w with next=w.next+1} w.next c) (N.put {u with next=u.next+1} u.next c) (N.Started w.next) in
      match side,N.lookup name k.credentials with
      | N.Client,None -> start side None (k.init_client name)
      | N.Client,Some c -> start side (Some c.verification_point) (k.init_client name)
      | N.Server,Some c -> start side (Some c.verification_point) (k.init_server name c)
      | N.Server,None -> ())
  | N.CorruptSigningKey name -> (match N.lookup name k.credentials with | None -> () | Some c ->
    reply {w with exposed=c.verification_point::w.exposed} {u with exposed=c.verification_point::u.exposed} (N.Disclosed c.scalar))
  | N.Feed i bytes -> (match w.at i with | None -> () | Some c ->
    if c.live && B.length bytes <= w.input_left then (
      let c = {c with pending=B.append c.pending bytes} in
      put {w with input_left=w.input_left-B.length bytes} i c; put {u with input_left=u.input_left-B.length bytes} i c;
      reply (N.put {w with input_left=w.input_left-B.length bytes} i c) (N.put {u with input_left=u.input_left-B.length bytes} i c) N.Ok))
  | N.Disconnect i -> (match w.at i with | None -> () | Some c ->
    if c.live then (put w i {c with live=false}; put u i {c with live=false};
      reply (N.put w i {c with live=false}) (N.put u i {c with live=false}) N.Ok))
  | N.Drive i offered cap -> (match w.at i with | None -> () | Some c ->
    if c.live && cap <= w.output_left && w.work_left > 0 then (
      let work = min b.per_drive w.work_left in let n = min offered (B.length c.pending) in
      N.scheduled_drive b k w i c offered cap; N.scheduled_drive b k u i c offered cap;
      let d = k.drive c.side c.local w.rng (B.take n c.pending) cap work in
      let f = N.drive_answer w i c n cap work act in let g = N.drive_answer u i c n cap work act in
      let rec same (ds:D.dist (N.quantum s c.side n cap)) :
        Lemma (G.expect (D.bind ds f) l == G.expect (D.bind ds g) r) (decreases ds) =
        match ds with | D.Weighted _ a b | D.Choice a b -> same a; same b | D.Abort -> ()
        | D.Return q -> drive w u i c n cap work q;
          reply (N.finish_drive w i c n cap work q) (N.finish_drive u i c n cap work q) (N.Output q.emitted q.outcome) in
      same d))

let boundary (#s:Type0) (z:I.boundary s) = match z with
  | I.Ended w -> I.Ended (erase w)
  | I.DriveAt w i offered cap remaining -> I.DriveAt (erase w) i offered cap remaining

private let table (#s:Type0) (client server:N.sid) (blank:s) (w:N.world s) (u:N.world s{erase w == erase u}) :
  Lemma (erase (S.table client server blank w) == erase (S.table client server blank u)) =
  let x = S.shadow client server blank w in let y = S.shadow client server blank u in
  let each (i:N.sid) : Lemma (x.at i == y.at i) = assert (w.at i == u.at i); match w.at i with | Some _ | None -> () in
  FStar.Classical.forall_intro each;
  FStar.FunctionalExtensionality.extensionality N.sid (fun _ -> option (N.cell s)) x.at y.at

let redacted (#s:Type0) (client server:N.sid) (blank:s) (z:I.boundary s) (t:I.boundary s{boundary z == boundary t}) :
  Lemma (boundary (S.redact client server blank z) == boundary (S.redact client server blank t)) =
  match z,t with | I.Ended w,I.Ended u | I.DriveAt w _ _ _ _,I.DriveAt u _ _ _ _ -> table client server blank w u
  | _ -> false_elim ()

private let rec pointwise (#s:Type0) (d:D.dist s) (l r:s -> GTot real) :
  Lemma (requires forall z. l z == r z) (ensures G.expect d l == G.expect d r) (decreases d) =
  match d with | D.Weighted _ a b | D.Choice a b -> pointwise a l r; pointwise b l r | _ -> ()

let rec until (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (fuel:nat) (w:N.world s) (u:N.world s{erase w == erase u}) (l r:I.boundary s -> GTot real) :
  Lemma (requires forall x y. boundary x == boundary y ==> l x == r y)
    (ensures G.expect (I.until mask b k a fuel w) l == G.expect (I.until mask b k a fuel u) r) (decreases fuel) =
  if fuel = 0 then assert (boundary (I.Ended w) == boundary (I.Ended u)) else
  let next = I.until mask b k a (fuel-1) in let choices = a w.public_log in
  let x = I.advance mask b k w (fuel-1) next in let y = I.advance mask b k u (fuel-1) next in
  let left ch = G.expect (x ch) l in let right ch = G.expect (y ch) r in
  let f v = G.expect (next v) l in let g v = G.expect (next v) r in
  let ih (v z:N.world s) : Lemma (erase v == erase z ==> f v == g z) =
    if erase v == erase z then until mask b k a (fuel-1) v z l r in
  FStar.Classical.forall_intro_2 ih;
  let one (ch:option N.action) : Lemma (left ch == right ch) =
    match ch with | None -> assert (boundary (I.Ended w) == boundary (I.Ended u)) | Some act ->
    if I.target mask w act then (match act with | N.Drive i o c ->
      assert (boundary (I.DriveAt w i o c (fuel-1)) == boundary (I.DriveAt u i o c (fuel-1)))) else (
      step b k w u act f g;
      G.bind (N.step b k w act) next l; G.bind (N.step b k u act) next r;
      match act with | N.Drive _ _ _ | _ -> ()) in
  FStar.Classical.forall_intro one;
  G.bind choices x l; G.bind choices y r;
  pointwise choices left right;
  I.unfold_until mask b k a fuel w; I.unfold_until mask b k a fuel u
