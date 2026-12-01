module Atlas.KeySchedule.ActiveAppApartStore

// The Core-side store of apart server sessions (P-256 or hybrid key
// exchange, outside the X25519 reduction): for each such session it keeps the
// endpoint state and the undelivered input, exactly as the native cell holds
// them, so the Core can run the verified kernel on that session itself. The
// store evolves from public actions and replies alone; `sound` is a decidable
// agreement with the native world, and every native step that does not drive a
// stored session preserves it.

module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module AS = Atlas.KeySchedule.ActiveServerApartStable
module D = SSProve.Distribution
module B = TLS13.Bytes
module L = FStar.List.Tot

type held = Ep.local & B.bytes
type store = list (N.sid & held)

let rec lookup (i:N.sid) (st:store) : Tot (option held) (decreases st) =
  match st with | [] -> None | (j,v)::rest -> if i = j then Some v else lookup i rest

let rec remove (i:N.sid) (st:store) : Tot store (decreases st) =
  match st with | [] -> [] | (j,v)::rest -> if i = j then remove i rest else (j,v)::remove i rest

let rec extend (i:N.sid) (bytes:B.bytes) (st:store) : Tot store (decreases st) =
  match st with | [] -> []
  | (j,(l,p))::rest -> (j,(if i = j then (l,B.append p bytes) else (l,p)))::extend i bytes rest

let same_local (a b:Ep.local) : r:bool{r <==> a == b} =
  a.Ep.conn = b.Ep.conn && a.Ep.pc = b.Ep.pc && a.Ep.ahead = b.Ep.ahead && a.Ep.physical = b.Ep.physical

let fits (c:option (N.cell Ep.local)) (v:held) : bool =
  match c with | None -> false | Some c ->
    c.N.live && c.N.side = N.Server && same_local c.N.local (fst v) && c.N.pending = snd v && AS.apart (fst v).Ep.conn

let rec sound (w:N.world Ep.local) (st:store) : Tot bool (decreases st) =
  match st with | [] -> true | (i,v)::rest -> fits (w.N.at i) v && sound w rest

let rec has (i:N.sid) (st:store) : Tot bool (decreases st) =
  match st with | [] -> false | (j,_)::rest -> i = j || has i rest

let rec found (w:N.world Ep.local) (st:store) (i:N.sid) :
  Lemma (requires sound w st) (ensures (match lookup i st with None -> True | Some v -> fits (w.N.at i) v))
    (decreases st) =
  match st with | [] -> () | (j,_)::rest -> if i <> j then found w rest i

let rec absent (st:store) (i:N.sid) : Lemma (ensures None? (lookup i st) <==> not (has i st)) (decreases st) =
  match st with | [] -> () | (j,_)::rest -> if i <> j then absent rest i

let rec frame (w u:N.world Ep.local) (st:store) :
  Lemma (requires sound w st /\ (forall j. has j st ==> u.N.at j == w.N.at j)) (ensures sound u st) (decreases st) =
  match st with | [] -> () | (_,_)::rest -> frame w u rest

let rec removed (w u:N.world Ep.local) (i:N.sid) (st:store) :
  Lemma (requires sound w st /\ (forall j. j <> i ==> u.N.at j == w.N.at j)) (ensures sound u (remove i st))
    (decreases st) =
  match st with | [] -> () | (_,_)::rest -> removed w u i rest

let rec extended (w u:N.world Ep.local) (i:N.sid) (bytes:B.bytes) (st:store) :
  Lemma (requires sound w st /\ (forall j. j <> i ==> u.N.at j == w.N.at j) /\
      (match w.N.at i with | None -> True | Some c -> u.N.at i == Some ({c with N.pending=B.append c.N.pending bytes})))
    (ensures sound u (extend i bytes st)) (decreases st) =
  match st with | [] -> () | (_,_)::rest -> extended w u i bytes rest

// Public evolution on actions that do not drive a stored session.
let evolve (st:store) (a:N.action) (r:N.reply) : store =
  match a,r with
  | N.Feed i bytes,N.Ok -> extend i bytes st
  | N.Disconnect i,_ -> remove i st
  | N.Start _ _,N.Started i -> remove i st
  | _,_ -> st

let after (st:store) (a:N.action) (log:N.history) : store =
  match log with | (_,r)::_ -> evolve st a r | [] -> st

private let rec recorded (#r:N.role) (w:N.world Ep.local) (i:N.sid) (p:option N.point) (es:list (N.milestone r)) :
  Lemma (ensures (N.record_many w i p es).N.at == w.N.at) (decreases es) =
  match es with | [] -> () | e::tl -> recorded (N.record w i p (Some e)) i p tl

let finished (w:N.world Ep.local) (i:N.sid) (c:N.cell Ep.local)
  (n:nat{n <= B.length c.N.pending}) (cap:nat{cap <= w.N.output_left}) (fuel:nat{fuel <= w.N.work_left})
  (q:N.quantum Ep.local c.N.side n cap) (j:N.sid) :
  Lemma ((N.finish_drive w i c n cap fuel q).N.at j ==
    (if j = i then Some ({c with N.local=q.N.local'; live=(q.N.outcome = N.Running); pending=B.drop q.N.consumed c.N.pending})
     else w.N.at j)) =
  let signatures = match c.N.side,c.N.intended with
    | N.Server,Some p -> L.append w.N.signatures (N.tag_attempts i p q.N.attempts)
    | _ -> w.N.signatures in
  recorded ({w with N.output_left=w.N.output_left-cap; work_left=w.N.work_left-fuel;
    signatures=signatures; rng=L.append w.N.rng q.N.draws}) i c.N.intended q.N.milestones

// Every native step that does not run an enabled drive on a stored session
// keeps the store, evolved by the logged reply, in agreement with the world.
let world_step (b:N.limits) (k:N.kernel Ep.local) (w:N.world Ep.local) (st:store) (a:N.action) :
  Lemma (requires sound w st /\ (match a with | N.Drive i _ _ -> T.enabled b w a ==> not (has i st) | _ -> True))
    (ensures D.supported (N.step b k w a) (fun u -> sound u (after st a u.N.public_log))) =
  match a with
  | N.Start r name ->
    if w.N.next >= b.N.sessions then frame w ({w with N.public_log=(a,N.Refused)::w.N.public_log}) st
    else (match r,N.lookup name k.N.credentials with
      | N.Server,None -> frame w ({w with N.public_log=(a,N.Refused)::w.N.public_log}) st
      | N.Client,None | N.Client,Some _ | N.Server,Some _ ->
        let u = N.step b k w a in
        let D.Return x = u in removed w x w.N.next st)
  | N.CorruptSigningKey name -> (match N.lookup name k.N.credentials with
    | None -> frame w ({w with N.public_log=(a,N.Refused)::w.N.public_log}) st
    | Some cred -> let D.Return x = N.step b k w a in frame w x st)
  | N.Feed i bytes -> (match w.N.at i with
    | Some c -> if c.N.live && B.length bytes <= w.N.input_left then
        (let D.Return x = N.step b k w a in extended w x i bytes st)
      else frame w ({w with N.public_log=(a,N.Refused)::w.N.public_log}) st
    | None -> frame w ({w with N.public_log=(a,N.Refused)::w.N.public_log}) st)
  | N.Disconnect i -> (match w.N.at i with
    | Some c -> let D.Return x = N.step b k w a in removed w x i st
    | None -> removed w ({w with N.public_log=(a,N.Refused)::w.N.public_log}) i st)
  | N.Drive i offered cap -> (match w.N.at i with
    | Some c -> if c.N.live && cap <= w.N.output_left && w.N.work_left > 0 then (
        let n = min offered (B.length c.N.pending) in let fuel = min b.N.per_drive w.N.work_left in
        let input = B.take n c.N.pending in
        let d = k.N.drive c.N.side c.N.local w.N.rng input cap fuel in
        N.scheduled_drive b k w i c offered cap;
        let each (q:N.quantum Ep.local c.N.side n cap) :
          Lemma (D.supported (N.drive_answer w i c n cap fuel a q) (fun u -> sound u (after st a u.N.public_log))) =
          let u = N.finish_drive w i c n cap fuel q in
          FStar.Classical.forall_intro (finished w i c n cap fuel q);
          frame w ({u with N.public_log=(a,N.Output q.N.emitted q.N.outcome)::u.N.public_log}) st in
        FStar.Classical.forall_intro each;
        D.supported_all d (fun q -> D.supported (N.drive_answer w i c n cap fuel a q) (fun u -> sound u (after st a u.N.public_log)));
        D.supported_bind d (N.drive_answer w i c n cap fuel a) (fun u -> sound u (after st a u.N.public_log)))
      else frame w ({w with N.public_log=(a,N.Refused)::w.N.public_log}) st
    | None -> frame w ({w with N.public_log=(a,N.Refused)::w.N.public_log}) st)

// The same on the native chronology.
let step (b:N.limits) (k:N.kernel Ep.local) (x:T.state Ep.local) (st:store) (a:N.action) :
  Lemma (requires sound x.T.world st /\ (match a with | N.Drive i _ _ -> T.enabled b x.T.world a ==> not (has i st) | _ -> True))
    (ensures D.supported (T.step b k x a) (fun u -> sound u.T.world (after st a u.T.world.N.public_log))) =
  world_step b k x.T.world st a;
  Atlas.KeySchedule.ActivePairStartupResidual.pull (T.step b k x a) (fun u -> u.T.world)
    (fun u -> sound u (after st a u.N.public_log))

// Every native step logs exactly one entry, for the action taken.
let logs (a:N.action) (w u:N.world Ep.local) : prop =
  Cons? u.N.public_log /\ fst (L.hd u.N.public_log) == a /\ L.tl u.N.public_log == w.N.public_log

private let rec recorded_log (#r:N.role) (w:N.world Ep.local) (i:N.sid) (p:option N.point) (es:list (N.milestone r)) :
  Lemma (ensures (N.record_many w i p es).N.public_log == w.N.public_log) (decreases es) =
  match es with | [] -> () | e::tl -> recorded_log (N.record w i p (Some e)) i p tl

let world_logs (b:N.limits) (k:N.kernel Ep.local) (w:N.world Ep.local) (a:N.action) :
  Lemma (D.supported (N.step b k w a) (logs a w)) =
  match a with
  | N.Drive i offered cap -> (match w.N.at i with
    | Some c -> if c.N.live && cap <= w.N.output_left && w.N.work_left > 0 then (
        let n = min offered (B.length c.N.pending) in let fuel = min b.N.per_drive w.N.work_left in
        let input = B.take n c.N.pending in
        let d = k.N.drive c.N.side c.N.local w.N.rng input cap fuel in
        N.scheduled_drive b k w i c offered cap;
        let each (q:N.quantum Ep.local c.N.side n cap) : Lemma (D.supported (N.drive_answer w i c n cap fuel a q) (logs a w)) =
          let signatures = match c.N.side,c.N.intended with
            | N.Server,Some p -> L.append w.N.signatures (N.tag_attempts i p q.N.attempts)
            | _ -> w.N.signatures in
          recorded_log ({w with N.output_left=w.N.output_left-cap; work_left=w.N.work_left-fuel;
            signatures=signatures; rng=L.append w.N.rng q.N.draws}) i c.N.intended q.N.milestones in
        FStar.Classical.forall_intro each;
        D.supported_all d (fun q -> D.supported (N.drive_answer w i c n cap fuel a q) (logs a w));
        D.supported_bind d (N.drive_answer w i c n cap fuel a) (logs a w))
      else ()
    | None -> ())
  | N.Start r name -> (match r,N.lookup name k.N.credentials with
    | N.Client,None | N.Client,Some _ | N.Server,None | N.Server,Some _ -> ())
  | N.CorruptSigningKey name -> (match N.lookup name k.N.credentials with | None | Some _ -> ())
  | N.Feed i _ | N.Disconnect i -> (match w.N.at i with | None | Some _ -> ())

let step_logs (b:N.limits) (k:N.kernel Ep.local) (x:T.state Ep.local) (a:N.action) :
  Lemma (D.supported (T.step b k x a) (fun u -> logs a x.T.world u.T.world)) =
  world_logs b k x.T.world a;
  Atlas.KeySchedule.ActivePairStartupResidual.pull (T.step b k x a) (fun u -> u.T.world) (logs a x.T.world)

let rec has_removed (i:N.sid) (st:store) : Lemma (ensures not (has i (remove i st))) (decreases st) =
  match st with | [] -> () | (_,_)::rest -> has_removed i rest
