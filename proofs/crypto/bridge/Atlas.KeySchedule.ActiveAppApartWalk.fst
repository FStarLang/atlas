module Atlas.KeySchedule.ActiveAppApartWalk

// Wraps a backed walk so that the Core runs every apart server session
// (P-256 or hybrid key exchange) itself, with the verified kernel, instead of
// charging it to the bad branch. The Core state carries a store of apart
// sessions (ActiveAppApartStore), filled from a public `known` image of early
// apart sessions; a drive on a stored or known session samples the kernel
// drive on exactly the native cell contents, produces no Finished (by
// `silence`) and is coupled exactly, at cost 0. All other actions run the
// wrapped walk unchanged and only evolve the store by the public reply.

open FStar.Real
module BW = Atlas.KeySchedule.ActiveAppBackedWalk
module St = Atlas.KeySchedule.ActiveAppApartStore
module AP = Atlas.KeySchedule.ActiveAppApartState
module AD = Atlas.KeySchedule.ActiveServerApartDrive
module AS = Atlas.KeySchedule.ActiveServerApartStable
module Ag = Atlas.KeySchedule.ActiveAppWriterAgreement
module Fin = Atlas.KeySchedule.ActiveAppOriginFinished
module Back = Atlas.KeySchedule.ActiveAppBackedController
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module W = Atlas.KeySchedule.ActiveAppPrefixWalk
module Sch = Atlas.KeySchedule.ActiveAppScheduler
module Q = Atlas.KeySchedule.ActiveAppQuiet
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module DB = TLS.Components
module B = TLS13.Bytes

private let rec zero (#a:Type0) (d:D.dist a) : Lemma (ensures D.expect d (fun _ -> 0.0R) == 0.0R) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> zero l; zero r | _ -> ()

private let rec restrict (#a #b:Type0) (keep:a -> Tot bool) (f:(x:a{keep x} -> Tot b)) (d:D.dist a) :
  Tot (D.dist b) (decreases d) =
  match d with | D.Abort -> D.Abort | D.Return x -> if keep x then D.Return (f x) else D.Abort
  | D.Choice l r -> D.Choice (restrict keep f l) (restrict keep f r)
  | D.Weighted w l r -> D.Weighted w (restrict keep f l) (restrict keep f r)

private let rec exact (#a #b:Type0) (keep:a -> Tot bool) (f:(x:a{keep x} -> Tot b)) (d:D.dist a)
  (old:a -> Tot real) (test:b -> Tot real) (bad:a -> Tot bool{forall x. bad x == not (keep x)}) :
  Lemma (requires D.probability d bad == 0.0R /\ (forall (x:a{keep x}). test (f x) == old x))
    (ensures D.expect (restrict keep f d) test == D.expect d old) (decreases d) =
  match d with | D.Abort | D.Return _ -> ()
  | D.Choice l r -> D.probability_bounds l bad; D.probability_bounds r bad;
    exact keep f l old test bad; exact keep f r old test bad
  | D.Weighted w l r ->
    D.probability_bounds l bad; D.probability_bounds r bad;
    if w.numerator > 0 then exact keep f l old test bad;
    if w.numerator < w.denominator then exact keep f r old test bad

private let rec unbind (#a #b:Type0) (d:D.dist a) (k:a -> D.dist b) (p:b -> prop) :
  Lemma (requires D.supported (D.bind d k) p) (ensures D.supported d (fun x -> D.supported (k x) p)) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> unbind l k p; unbind r k p | _ -> ()

private let never (#a:Type0) (d:D.dist a) (keep:a -> prop) (bad:a -> Tot bool) :
  Lemma (requires D.supported d keep /\ (forall x. keep x ==> bad x == false)) (ensures D.probability d bad == 0.0R) =
  D.supported_mono d keep (fun x -> D.indicator bad x == 0.0R);
  D.expect_supported_ext d (D.indicator bad) (fun _ -> 0.0R); zero d

private let null (#a:Type0) (d:D.dist a) (keep:a -> prop) (f:a -> Tot real) :
  Lemma (requires D.supported d keep /\ (forall x. keep x ==> f x == 0.0R)) (ensures D.expect d f == 0.0R) =
  D.supported_mono d keep (fun x -> f x == 0.0R);
  D.expect_supported_ext d f (fun _ -> 0.0R); zero d

private let squeeze (#a:Type0) (d:D.dist a) (bad:a -> Tot bool) (f:a -> Tot real) :
  Lemma (requires D.expect d f == 0.0R /\ (forall x. D.indicator bad x <=. f x)) (ensures D.probability d bad == 0.0R) =
  D.supported_all d (fun x -> D.indicator bad x <=. f x);
  D.expect_mono d (D.indicator bad) f; D.probability_bounds d bad

let lift_out (#a #b #s:Type0) (g:a -> b) (out:E.result (a & s)) : E.result (b & s) =
  match out with | E.Win -> E.Win | E.Normal (x,db) -> E.Normal (g x,db)

private let rec mapped (#q #a #b #s:Type0) (#r:q -> Type0) (c:O.code q r a) (g:a -> b) (step:E.handler q r s) (db:s)
  (p:E.result (b & s) -> prop) :
  Lemma (requires D.supported (E.run c step db) (fun out -> p (lift_out g out)))
    (ensures D.supported (E.run (O.bind c (fun x -> O.Ret (g x))) step db) p) (decreases c) =
  match c with
  | O.Ret _ | O.Fail -> ()
  | O.Flip c1 c2 | O.Choose _ c1 c2 -> mapped c1 g step db p; mapped c2 g step db p
  | O.Call x k ->
    [@@FStar.Attributes.inline_let_vc] let pre (out:E.result (a & s)) : prop = p (lift_out g out) in
    let next (ys:r x & s) = E.run (k (fst ys)) step (snd ys) in
    let next' (ys:r x & s) = E.run (O.bind (k (fst ys)) (fun v -> O.Ret (g v))) step (snd ys) in
    assert (E.run (O.Call x k) step db == D.bind (step x db) (E.finish (fun (ys:r x & s) -> E.run (k (fst ys)) step (snd ys)))) by (FStar.Tactics.trefl ());
    assert (E.run (O.bind (O.Call x k) (fun v -> O.Ret (g v))) step db ==
      D.bind (step x db) (E.finish (fun (ys:r x & s) -> E.run (O.bind (k (fst ys)) (fun v -> O.Ret (g v))) step (snd ys)))) by (FStar.Tactics.trefl ());
    unbind (step x db) (E.finish next) pre;
    let each (y:E.result (r x & s)) : Lemma (D.supported (E.finish next y) pre ==> D.supported (E.finish next' y) p) =
      match y with | E.Win -> () | E.Normal ys ->
        introduce D.supported (next ys) pre ==> D.supported (next' ys) p with mapped (k (fst ys)) g step (snd ys) p in
    FStar.Classical.forall_intro each;
    D.supported_mono (step x db) (fun y -> D.supported (E.finish next y) pre) (fun y -> D.supported (E.finish next' y) p);
    D.supported_bind (step x db) (E.finish next') p

private let mapped_expect (#q #a #b #s:Type0) (#r:q -> Type0) (c:O.code q r a) (g:a -> b) (step:E.handler q r s) (db:s)
  (test:E.result (b & s) -> Tot real) :
  Lemma (D.expect (E.run (O.bind c (fun x -> O.Ret (g x))) step db) test == D.expect (E.run c step db) (fun out -> test (lift_out g out))) =
  E.run_bind c (fun x -> O.Ret (g x)) step db test;
  E.expect_bind (E.run c step db) (fun xs -> E.run (O.Ret #q #r (g (fst xs))) step (snd xs)) test;
  D.expect_ext (E.run c step db)
    (fun x -> match x with | E.Win -> test E.Win | E.Normal v -> D.expect (E.run (O.Ret #q #r (g (fst v))) step (snd v)) test)
    (fun out -> test (lift_out g out))

private let mapped_mass (#q #a #b #s:Type0) (#r:q -> Type0) (c:O.code q r a) (g:a -> b) (step:E.handler q r s) (db:s) :
  Lemma (D.mass (E.run (O.bind c (fun x -> O.Ret (g x))) step db) == D.mass (E.run c step db)) =
  mapped_expect c g step db (fun _ -> 1.0R);
  D.expect_ext (E.run c step db) (fun out -> (fun (_:E.result (b & s)) -> 1.0R) (lift_out g out)) (fun _ -> 1.0R)

private let rec sampled (#q #a #b #s:Type0) (#r:q -> Type0) (d:D.dist a) (f:a -> b) (step:E.handler q r s) (db:s) :
  Lemma (ensures E.run (O.bind (O.sample #q #r d) (fun x -> O.Ret (f x))) step db == D.map (fun x -> E.Normal (f x,db)) d)
    (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> sampled l f step db; sampled r f step db | _ -> ()

(* The store and the interception rule *)

unfold type core = F.state & St.store

let pick (known:F.state -> N.sid -> option St.held) (pc:F.state) (st:St.store) (i:N.sid) : option St.held =
  match St.lookup i st with | Some v -> Some v | None -> known pc i

let intercept (e:C.setup) (known:F.state -> N.sid -> option St.held) (pc:core) (a:N.action) : option St.held =
  match a with | N.Drive i _ _ -> if CW.enabled e (fst pc) a then pick known (fst pc) (snd pc) i else None | _ -> None

let cell (l:Ep.local) (p:B.bytes) : N.cell Ep.local =
  {N.side=N.Server;intended=Some (B.zeros 64);local=l;pending=p;live=true}

let work (e:C.setup) (s:F.state) = min e.limits.N.per_drive (Q.replay e.limits s.F.base.C.log).Q.work

let settle (e:C.setup) (s:F.state) (st:St.store) (i offered cap:nat) (l:Ep.local) (p:B.bytes)
  (q:N.quantum Ep.local N.Server (min offered (B.length p)) cap) : core =
  let av = min offered (B.length p) in
  AP.record e.index s i offered cap (work e s) (cell l p) (B.take av p) q,
  (if q.N.outcome = N.Running && AS.apart q.N.local'.Ep.conn then (i,(q.N.local',B.drop q.N.consumed p))::St.remove i st
   else St.remove i st)

let draw (e:C.setup) (s:F.state) (l:Ep.local) (p:B.bytes) (offered cap:nat) :
  N.law (N.quantum Ep.local N.Server (min offered (B.length p)) cap) =
  e.kernel.N.drive N.Server l s.F.base.C.rng (B.take (min offered (B.length p)) p) cap (work e s)

let after_tick (st:St.store) (a:N.action) (s:F.state) : core = s,St.after st a s.F.base.C.log

let plain (e:C.setup) (go:CW.drive e) (pc:core) (a:N.action) : Sch.code core =
  O.bind (CW.tick e go (fst pc) a) (fun s -> O.Ret (after_tick (snd pc) a s))

let sampled_tick (e:C.setup) (pc:core) (i offered cap:nat) (v:St.held) : Sch.code core =
  O.bind (O.sample (draw e (fst pc) (fst v) (snd v) offered cap)) (fun q -> O.Ret (settle e (fst pc) (snd pc) i offered cap (fst v) (snd v) q))

let tick (e:C.setup) (go:CW.drive e) (known:F.state -> N.sid -> option St.held) (pc:core) (a:N.action) : Sch.code core =
  match a with
  | N.Drive i offered cap -> (match intercept e known pc a with
    | Some v -> sampled_tick e pc i offered cap v
    | None -> plain e go pc a)
  | _ -> plain e go pc a

let tick_plain (e:C.setup) (go:CW.drive e) (known:F.state -> N.sid -> option St.held) (pc:core) (a:N.action) :
  Lemma (requires None? (intercept e known pc a)) (ensures tick e go known pc a == plain e go pc a) =
  match a with | N.Drive _ _ _ -> () | _ -> ()

let tick_drive (e:C.setup) (go:CW.drive e) (known:F.state -> N.sid -> option St.held) (pc:core) (i offered cap:nat)
  (v:St.held) :
  Lemma (requires intercept e known pc (N.Drive i offered cap) == Some v)
    (ensures tick e go known pc (N.Drive i offered cap) == sampled_tick e pc i offered cap v) = ()

let inv (e:C.setup) (pc:core) (db:DB.state) = Back.inv e (fst pc) db

private let recorded (e:C.setup) (s:F.state) (db:DB.state{Back.inv e s db}) (i offered cap work:nat) (c:N.cell Ep.local)
  (#n:nat) (input:B.bytes{B.length input == n}) (q:N.quantum Ep.local c.N.side n cap) :
  Lemma (Back.inv e (AP.record e.index s i offered cap work c input q) db) =
  let s' = AP.record e.index s i offered cap work c input q in
  let one (id:N.sid) (v:F.entry) : Lemma (F.lookup id s'.F.flights == Some v ==>
    Some? (Atlas.KeySchedule.ActiveSharedSchedule.key db (Atlas.KeySchedule.Plan.address (F.nodes v).master))) =
    if id <> i then assert (F.lookup id s'.F.flights == F.lookup id s.F.flights) in
  FStar.Classical.forall_intro_2 one

let normal (e:C.setup) (go:CW.drive e) (norm:Back.normalized e go) (known:F.state -> N.sid -> option St.held)
  (pc:core) (a:N.action) (db:DB.state) :
  Lemma (requires inv e pc db) (ensures (let d = E.run (tick e go known pc a) (C.step e) db in
    D.mass #(E.result (core & DB.state)) d == 1.0R /\ D.supported d (Sch.live (inv e)))) =
  match intercept e known pc a with
  | None ->
    tick_plain e go known pc a;
    Back.tick e go norm (fst pc) a db;
    D.supported_mono (E.run (CW.tick e go (fst pc) a) (C.step e) db) (Sch.live (Back.inv e))
      (fun out -> Sch.live (inv e) (lift_out (after_tick (snd pc) a) out));
    mapped (CW.tick e go (fst pc) a) (after_tick (snd pc) a) (C.step e) db (Sch.live (inv e));
    mapped_mass (CW.tick e go (fst pc) a) (after_tick (snd pc) a) (C.step e) db
  | Some v ->
    let N.Drive i offered cap = a in
    tick_drive e go known pc i offered cap v;
    [@@FStar.Attributes.inline_let_vc] let k = draw e (fst pc) (fst v) (snd v) offered cap in
    [@@FStar.Attributes.inline_let_vc] let f = settle e (fst pc) (snd pc) i offered cap (fst v) (snd v) in
    sampled #TLS.Core.request #(N.quantum Ep.local N.Server (min offered (B.length (snd v))) cap) #core #DB.state #TLS.Core.response
      (draw e (fst pc) (fst v) (snd v) offered cap) (settle e (fst pc) (snd pc) i offered cap (fst v) (snd v)) (C.step e) db;
    assert (tick e go known pc a == sampled_tick e pc i offered cap v);
    assert (E.run (sampled_tick e pc i offered cap v) (C.step e) db == D.map (fun x -> E.Normal (f x,db)) k);
    assert (E.run (tick e go known pc a) (C.step e) db == D.map (fun x -> E.Normal (f x,db)) k);
    [@@FStar.Attributes.inline_let_vc] let out (q:N.quantum Ep.local N.Server (min offered (B.length (snd v))) cap) : E.result (core & DB.state) = E.Normal (f q,db) in
    D.expect_map k out (fun _ -> 1.0R);
    let each (q:N.quantum Ep.local N.Server (min offered (B.length (snd v))) cap) : Lemma (Sch.live (inv e) (out q)) =
      recorded e (fst pc) db i offered cap (work e (fst pc)) (cell (fst v) (snd v)) (B.take (min offered (B.length (snd v))) (snd v)) q in
    FStar.Classical.forall_intro each;
    D.supported_all k (fun q -> Sch.live (inv e) (out q));
    D.supported_map k out (Sch.live (inv e))

(* Turns *)

// Every stored session carries the domain's `tag` in the public log.
let rec tagged (tag:N.history -> N.sid -> Tot bool) (log:N.history) (st:St.store) : Tot bool (decreases st) =
  match st with | [] -> true | (j,_)::rest -> tag log j && tagged tag log rest

let rec tagged_has (tag:N.history -> N.sid -> Tot bool) (log:N.history) (st:St.store) (j:N.sid) :
  Lemma (requires tagged tag log st /\ St.has j st) (ensures tag log j) (decreases st) =
  match st with | [] -> () | (i,_)::rest -> if i = j then () else tagged_has tag log rest j

let rec tagged_lookup (tag:N.history -> N.sid -> Tot bool) (log:N.history) (st:St.store) (j:N.sid) :
  Lemma (requires tagged tag log st /\ Some? (St.lookup j st)) (ensures tag log j) (decreases st) =
  match st with | [] -> () | (i,_)::rest -> if i = j then () else tagged_lookup tag log rest j

let rec tagged_remove (tag:N.history -> N.sid -> Tot bool) (log:N.history) (i:N.sid) (st:St.store) :
  Lemma (requires tagged tag log st) (ensures tagged tag log (St.remove i st)) (decreases st) =
  match st with | [] -> () | (_,_)::rest -> tagged_remove tag log i rest

let rec tagged_extend (tag:N.history -> N.sid -> Tot bool) (log:N.history) (i:N.sid) (bytes:B.bytes) (st:St.store) :
  Lemma (requires tagged tag log st) (ensures tagged tag log (St.extend i bytes st)) (decreases st) =
  match st with | [] -> () | (_,(_,_))::rest -> tagged_extend tag log i bytes rest

let rec tagged_step (e:C.setup) (dom:BW.domain e) (log:N.history) (a:N.action) (r:N.reply) (st:St.store) :
  Lemma (requires tagged dom.BW.tag log st /\ (match a,r with | N.Start _ _,N.Started i -> not (St.has i st) | _ -> True))
    (ensures tagged dom.BW.tag ((a,r)::log) st) (decreases st) =
  match st with | [] -> () | (j,_)::rest -> dom.BW.tag_step log j a r; tagged_step e dom log a r rest

let tagged_after (e:C.setup) (dom:BW.domain e) (log:N.history) (a:N.action) (r:N.reply) (st:St.store) :
  Lemma (requires tagged dom.BW.tag log st) (ensures tagged dom.BW.tag ((a,r)::log) (St.after st a ((a,r)::log))) =
  match a,r with
  | N.Feed i bytes,N.Ok -> tagged_step e dom log a r st; tagged_extend dom.BW.tag ((a,r)::log) i bytes st
  | N.Disconnect i,_ -> tagged_remove dom.BW.tag log i st; tagged_step e dom log a r (St.remove i st)
  | N.Start _ _,N.Started i -> tagged_remove dom.BW.tag log i st; St.has_removed i st; tagged_step e dom log a r (St.remove i st)
  | _,_ -> tagged_step e dom log a r st

let tagged_native (e:C.setup) (dom:BW.domain e) (x:T.state Ep.local) (st:St.store) (a:N.action) :
  Lemma (requires tagged dom.BW.tag x.T.world.N.public_log st)
    (ensures D.supported (T.step e.limits e.kernel x a)
      (fun u -> tagged dom.BW.tag u.T.world.N.public_log (St.after st a u.T.world.N.public_log))) =
  St.step_logs e.limits e.kernel x a;
  let each (u:T.state Ep.local) : Lemma (St.logs a x.T.world u.T.world ==>
      tagged dom.BW.tag u.T.world.N.public_log (St.after st a u.T.world.N.public_log)) =
    introduce St.logs a x.T.world u.T.world ==> tagged dom.BW.tag u.T.world.N.public_log (St.after st a u.T.world.N.public_log)
    with (match u.T.world.N.public_log with | (_,r)::_ -> tagged_after e dom x.T.world.N.public_log a r st | [] -> ()) in
  FStar.Classical.forall_intro each;
  D.supported_mono (T.step e.limits e.kernel x a) (fun u -> St.logs a x.T.world u.T.world)
    (fun u -> tagged dom.BW.tag u.T.world.N.public_log (St.after st a u.T.world.N.public_log))

// The store after an intercepted drive of session i.
let regrab (st:St.store) (i:N.sid) (c:N.cell Ep.local) (#offered #cap:nat)
  (q:N.quantum Ep.local N.Server (min offered (B.length c.N.pending)) cap) : St.store =
  if q.N.outcome = N.Running && AS.apart q.N.local'.Ep.conn then (i,(q.N.local',B.drop q.N.consumed c.N.pending))::St.remove i st
  else St.remove i st

// The domain's completeness invariant after a plain (non-intercepted) step.
let fulfilled (#e:C.setup) (dom:BW.domain e) (store:St.store) (a:N.action) (u:T.state Ep.local) : prop =
  b2t (dom.BW.full u.T.world (St.after store a u.T.world.N.public_log))

// `tag_grab` marks a session at the drive that enters it into the store;
// `hold_grab` keeps the domain's control invariant across an intercepted
// drive, which logs the drive and clears the session's flight slot.
noeq type apart (e:C.setup) (dom:BW.domain e) = {
  known:F.state -> N.sid -> option St.held;
  tag_grab:s:F.state -> i:N.sid -> offered:nat -> cap:nat -> out:B.bytes ->
    Lemma (requires Some? (known s i) \/ dom.BW.tag s.F.base.C.log i)
      (ensures dom.BW.tag ((N.Drive i offered cap,N.Output out N.Running)::s.F.base.C.log) i);
  hold_grab:s:F.state -> i:N.sid -> offered:nat -> cap:nat -> work:nat -> c:N.cell Ep.local -> n:nat ->
    input:B.bytes{B.length input == n} -> q:N.quantum Ep.local c.N.side n cap ->
    Lemma (requires dom.BW.hold s /\ (Some? (known s i) \/ dom.BW.tag s.F.base.C.log i))
      (ensures dom.BW.hold (AP.record e.index s i offered cap work c input q));
  sound:z:BW.state e dom -> i:N.sid -> Lemma (match known (F.control e z) i with
    | None -> True | Some v -> St.fits ((fst (fst z)).T.world.N.at i) v);
  silence:z:BW.state e dom -> i:N.sid -> c:N.cell Ep.local{(fst (fst z)).T.world.N.at i == Some c /\ c.N.live /\
      c.N.side == N.Server /\ AS.apart c.N.local.Ep.conn} -> h:N.rng_history -> input:B.bytes -> cap:nat -> fuel:pos ->
    Lemma (D.supported (e.kernel.N.drive N.Server c.N.local h input cap fuel) AD.result);
  full_plain:z:BW.state e dom -> st:St.store{St.sound (fst (fst z)).T.world st /\
      tagged dom.BW.tag (fst (fst z)).T.world.N.public_log st /\ dom.BW.full (fst (fst z)).T.world st} ->
    a:N.action{None? (intercept e known (F.control e z,st) a)} ->
    Lemma (D.supported (T.step e.limits e.kernel (fst (fst z)) a) (fulfilled dom st a));
  full_grab:z:BW.state e dom -> st:St.store{St.sound (fst (fst z)).T.world st /\
      tagged dom.BW.tag (fst (fst z)).T.world.N.public_log st /\ dom.BW.full (fst (fst z)).T.world st} ->
    i:N.sid -> offered:nat -> cap:nat ->
    c:N.cell Ep.local{let w = (fst (fst z)).T.world in w.N.at i == Some c /\ c.N.live /\ c.N.side == N.Server /\
      cap <= w.N.output_left /\ w.N.work_left > 0 /\ Some? (pick known (F.control e z) st i)} ->
    q:N.quantum Ep.local c.N.side (min offered (B.length c.N.pending)) cap{let st0 = fst (fst z) in
      AS.quiet q.N.milestones /\ (q.N.outcome = N.Running ==> AS.apart q.N.local'.Ep.conn) /\
      dom.BW.accepts st0 (N.Drive i offered cap)
        (T.driven e.kernel st0 i c (min offered (B.length c.N.pending)) cap (min e.limits.N.per_drive st0.T.world.N.work_left) (N.Drive i offered cap) q)} ->
    Lemma (dom.BW.full (T.driven e.kernel (fst (fst z)) i c (min offered (B.length c.N.pending)) cap
      (min e.limits.N.per_drive (fst (fst z)).T.world.N.work_left) (N.Drive i offered cap) q).T.world (regrab st i c q))
}

unfold type state (e:C.setup) (dom:BW.domain e) =
  x:(BW.state e dom & St.store){St.sound (fst (fst (fst x))).T.world (snd x) /\
    tagged dom.BW.tag (fst (fst (fst x))).T.world.N.public_log (snd x) /\ dom.BW.full (fst (fst (fst x))).T.world (snd x)}
let control (e:C.setup) (#dom:BW.domain e) (x:state e dom) : core = F.control e (fst x),snd x
unfold type branch (e:C.setup) (dom:BW.domain e) =
  either (state e dom) (b:W.boundary Ep.local core{Sch.live (inv e) (snd b)})
let boundary (e:C.setup) (#dom:BW.domain e) (b:branch e dom) : W.boundary Ep.local core =
  match b with | Inl x -> fst (fst (fst x)),E.Normal (control e x,snd (fst (fst x))) | Inr y -> y

let coupled (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (ap:apart e dom) (x:state e dom) (a:N.action)
  (bound:real) (d:D.dist (branch e dom)) =
  (forall l. D.expect d (fun b -> l (fst (boundary e #dom b))) == D.expect (T.step e.limits e.kernel (fst (fst (fst x))) a) l) /\
  (forall r. D.expect d (fun b -> r (snd (boundary e #dom b))) ==
    D.expect (E.run (tick e go ap.known (control e x) a) (C.step e) (snd (fst (fst x)))) r) /\
  D.probability d Inr? <=. bound

let located (e:C.setup) (dom:BW.domain e) (ap:apart e dom) (x:state e dom) (i:N.sid) :
  Lemma (match pick ap.known (F.control e (fst x)) (snd x) i with
    | None -> True | Some v -> St.fits ((fst (fst (fst x))).T.world.N.at i) v) =
  St.found (fst (fst (fst x))).T.world (snd x) i; ap.sound (fst x) i

// The successor of an intercepted drive: the backed state moves by the
// aligned apart successor, the store drops or refreshes the session.
let settled (e:C.setup) (dom:BW.domain e) (ap:apart e dom) (x:state e dom) (i offered cap:nat)
  (c:N.cell Ep.local{let w = (fst (fst (fst x))).T.world in w.N.at i == Some c /\ c.N.live /\ c.N.side == N.Server /\
    cap <= w.N.output_left /\ w.N.work_left > 0 /\
    (Some? (ap.known (F.control e (fst x)) i) \/ dom.BW.tag w.N.public_log i) /\
    Some? (pick ap.known (F.control e (fst x)) (snd x) i)})
  (q:N.quantum Ep.local c.N.side (min offered (B.length c.N.pending)) cap{let st = fst (fst (fst x)) in
    AS.quiet q.N.milestones /\ (q.N.outcome = N.Running ==> AS.apart q.N.local'.Ep.conn) /\ dom.BW.accepts st (N.Drive i offered cap)
      (T.driven e.kernel st i c (min offered (B.length c.N.pending)) cap (min e.limits.N.per_drive st.T.world.N.work_left) (N.Drive i offered cap) q)}) :
  Tot (y:state e dom{let st = fst (fst (fst x)) in let av = min offered (B.length c.N.pending) in
    let fuel = min e.limits.N.per_drive st.T.world.N.work_left in
    fst (fst (fst y)) == T.driven e.kernel st i c av cap fuel (N.Drive i offered cap) q /\
    snd (fst (fst y)) == snd (fst (fst x)) /\
    F.control e (fst y) == AP.record e.index (F.control e (fst x)) i offered cap fuel c (B.take av c.N.pending) q /\
    snd y == (if q.N.outcome = N.Running && AS.apart q.N.local'.Ep.conn then (i,(q.N.local',B.drop q.N.consumed c.N.pending))::St.remove i (snd x)
      else St.remove i (snd x))}) =
  let z = fst x in let st = fst (fst z) in let w = st.T.world in
  let av = min offered (B.length c.N.pending) in let fuel = min e.limits.N.per_drive w.N.work_left in
  AD.quiet_silent q;
  let pc = F.control e z in
  assert (pc.F.base.C.log == w.N.public_log);
  ap.hold_grab pc i offered cap fuel c av (B.take av c.N.pending) q;
  let u = AP.next e z i offered cap c q in
  assert ((F.control e u).F.base.C.log == (N.Drive i offered cap,N.Output q.N.emitted q.N.outcome)::w.N.public_log);
  Ag.server_frame e z i offered cap c q u;
  let n = T.driven e.kernel st i c av cap fuel (N.Drive i offered cap) q in
  let _ = dom.BW.accepts st (N.Drive i offered cap) n in
  let rest = St.remove i (snd x) in
  FStar.Classical.forall_intro (St.finished w i c av cap fuel q);
  St.removed w n.T.world i (snd x);
  let st' = if q.N.outcome = N.Running && AS.apart q.N.local'.Ep.conn then (i,(q.N.local',B.drop q.N.consumed c.N.pending))::rest
    else rest in
  assert (St.sound n.T.world st');
  let log' = (N.Drive i offered cap,N.Output q.N.emitted q.N.outcome)::w.N.public_log in
  tagged_remove dom.BW.tag w.N.public_log i (snd x);
  tagged_step e dom w.N.public_log (N.Drive i offered cap) (N.Output q.N.emitted q.N.outcome) rest;
  (if q.N.outcome = N.Running then ap.tag_grab pc i offered cap q.N.emitted);
  assert (tagged dom.BW.tag log' st');
  assert (n.T.world.N.public_log == log');
  ap.full_grab z (snd x) i offered cap c q;
  assert (st' == regrab (snd x) i c q);
  ((u <: BW.state e dom),st')

let same_record (j:nat) (s:F.state) (i offered cap work:nat) (c1 c2:N.cell Ep.local)
  (#n:nat) (input:B.bytes{B.length input == n}) (q:N.quantum Ep.local N.Server n cap) :
  Lemma (requires c1.N.side == N.Server /\ c2.N.side == N.Server /\ c1.N.local == c2.N.local)
    (ensures AP.record j s i offered cap work c1 input q == AP.record j s i offered cap work c2 input q) =
  assert (AP.arrival i c1 input cap work q == AP.arrival i c2 input cap work q)

let sampled_expect (e:C.setup) (pc:core) (i offered cap:nat) (v:St.held) (db:DB.state)
  (r:E.result (core & DB.state) -> Tot real) :
  Lemma (D.expect (E.run (sampled_tick e pc i offered cap v) (C.step e) db) r ==
    D.expect (draw e (fst pc) (fst v) (snd v) offered cap)
      (fun q -> r (E.Normal (settle e (fst pc) (snd pc) i offered cap (fst v) (snd v) q,db)))) =
  assert (sampled_tick e pc i offered cap v ==
    O.bind (O.sample #TLS.Core.request #TLS.Core.response (draw e (fst pc) (fst v) (snd v) offered cap))
      (fun q -> O.Ret (settle e (fst pc) (snd pc) i offered cap (fst v) (snd v) q))) by (FStar.Tactics.trefl ());
  sampled #TLS.Core.request #_ #core #DB.state #TLS.Core.response (draw e (fst pc) (fst v) (snd v) offered cap)
    (settle e (fst pc) (snd pc) i offered cap (fst v) (snd v)) (C.step e) db;
  D.expect_map_as (draw e (fst pc) (fst v) (snd v) offered cap)
    (fun x -> E.Normal (settle e (fst pc) (snd pc) i offered cap (fst v) (snd v) x,db)) r
    (fun q -> r (E.Normal (settle e (fst pc) (snd pc) i offered cap (fst v) (snd v) q,db)))

let grab (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (ap:apart e dom) (x:state e dom) (i offered cap:nat)
  (v:St.held{intercept e ap.known (control e x) (N.Drive i offered cap) == Some v}) :
  Tot (d:D.dist (branch e dom){coupled e dom go ap x (N.Drive i offered cap) 0.0R d}) =
  let z = fst x in let st = fst (fst z) in let db = snd (fst z) in let w = st.T.world in
  let pc = F.control e z in let a = N.Drive i offered cap in
  located e dom ap x i;
  (match St.lookup i (snd x) with | Some _ -> tagged_lookup dom.BW.tag w.N.public_log (snd x) i | None -> ());
  let Some c = w.N.at i in
  Q.decide e.limits e.kernel w (Q.replay e.limits w.N.public_log) a;
  let av = min offered (B.length c.N.pending) in let fuel = min e.limits.N.per_drive w.N.work_left in
  assert (work e pc == fuel /\ fst v == c.N.local /\ snd v == c.N.pending /\ pc.F.base.C.rng == w.N.rng);
  let input = B.take av c.N.pending in
  [@@FStar.Attributes.inline_let_vc] let k = draw e pc (fst v) (snd v) offered cap in
  let native = e.kernel.N.drive c.N.side c.N.local w.N.rng input cap fuel in
  assert (k == native);
  T.driven_step e.limits e.kernel st i offered cap c;
  [@@FStar.Attributes.inline_let_vc] let finish = T.drive_result e.kernel st i c av cap fuel a in
  [@@FStar.Attributes.inline_let_vc] let next (q:N.quantum Ep.local N.Server (min offered (B.length (snd v))) cap) =
    T.driven e.kernel st i c av cap fuel a q in
  ap.silence z i c w.N.rng input cap fuel;
  dom.BW.round st a;
  assert (T.step e.limits e.kernel st a == D.bind k finish);
  unbind k finish (fun u -> dom.BW.accepts st a u);
  [@@FStar.Attributes.inline_let_vc] let keep (q:N.quantum Ep.local N.Server (min offered (B.length (snd v))) cap) : bool =
    AS.quiet q.N.milestones && (q.N.outcome <> N.Running || AS.apart q.N.local'.Ep.conn) && dom.BW.accepts st a (next q) in
  [@@FStar.Attributes.inline_let_vc] let bad (q:N.quantum Ep.local N.Server (min offered (B.length (snd v))) cap) : bool = not (keep q) in
  [@@FStar.Attributes.inline_let_vc] let follows (q:N.quantum Ep.local N.Server (min offered (B.length (snd v))) cap) : prop =
    D.supported (finish q) (fun u -> dom.BW.accepts st a u) in
  [@@FStar.Attributes.inline_let_vc] let both (q:N.quantum Ep.local N.Server (min offered (B.length (snd v))) cap) : prop =
    AD.result q /\ follows q in
  D.supported_conj k AD.result follows;
  never k both bad;
  [@@FStar.Attributes.inline_let_vc] let f = settle e pc (snd x) i offered cap (fst v) (snd v) in
  let mk (q:N.quantum Ep.local N.Server (min offered (B.length (snd v))) cap{keep q}) :
    b:branch e dom{fst (boundary e #dom b) == next q /\ snd (boundary e #dom b) == E.Normal (f q,db) /\ Inl? b} =
    let y = settled e dom ap x i offered cap c q in
    same_record e.index pc i offered cap fuel c (cell (fst v) (snd v)) input q;
    Inl y in
  let law = restrict keep mk k in
  let left (l:T.state Ep.local -> Tot real) :
    Lemma (D.expect law (fun b -> l (fst (boundary e #dom b))) == D.expect (T.step e.limits e.kernel st a) l) =
    exact keep mk k (fun q -> l (next q)) (fun b -> l (fst (boundary e #dom b))) bad;
    D.expect_bind k finish l;
    D.expect_ext k (fun q -> D.expect (finish q) l) (fun q -> l (next q)) in
  let right (r:E.result (core & DB.state) -> Tot real) :
    Lemma (D.expect law (fun b -> r (snd (boundary e #dom b))) ==
      D.expect (E.run (tick e go ap.known (control e x) a) (C.step e) db) r) =
    exact keep mk k (fun q -> r (E.Normal (f q,db))) (fun b -> r (snd (boundary e #dom b))) bad;
    tick_drive e go ap.known (control e x) i offered cap v;
    sampled_expect e (control e x) i offered cap v db r;
    D.expect_ext k (fun q -> r (E.Normal (f q,db)))
      (fun q -> r (E.Normal (settle e (fst (control e x)) (snd (control e x)) i offered cap (fst v) (snd v) q,db))) in
  FStar.Classical.forall_intro left; FStar.Classical.forall_intro right;
  exact keep mk k (fun _ -> 0.0R) (D.indicator Inr?) bad; zero k;
  law

let plain_expect (e:C.setup) (go:CW.drive e) (s:F.state) (store:St.store) (a:N.action) (db:DB.state)
  (r:E.result (core & DB.state) -> Tot real) :
  Lemma (D.expect (E.run (plain e go (s,store) a) (C.step e) db) r ==
    D.expect (E.run (CW.tick e go s a) (C.step e) db) (fun out -> r (lift_out (after_tick store a) out))) =
  assert (plain e go (s,store) a == O.bind (CW.tick e go s a) (fun s' -> O.Ret (after_tick store a s'))) by (FStar.Tactics.trefl ());
  mapped_expect (CW.tick e go s a) (after_tick store a) (C.step e) db r

// The wrapped walk's own turn, with its two marginals in boundary form.
let inner (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:BW.costs e dom)
  (run:BW.turns e dom go cost) (z:BW.state e dom) (a:N.action) :
  Tot (d:D.dist (BW.branch e dom){
    (forall l. D.expect d (fun b -> l (fst (BW.boundary e #dom b))) == D.expect (T.step e.limits e.kernel (fst (fst z)) a) l) /\
    (forall r. D.expect d (fun b -> r (snd (BW.boundary e #dom b))) ==
      D.expect (E.run (CW.tick e go (F.control e z) a) (C.step e) (snd (fst z))) r) /\
    D.probability d Inr? <=. BW.risk e dom cost z a}) =
  if CW.enabled e (F.control e z) a then BW.lift e dom go norm z a (cost z a) (run z a)
  else (Ag.administrative e z a; let u = BW.quiet e dom z a in D.Return (Inl u))

let unsound (#e:C.setup) (dom:BW.domain e) (store:St.store) (a:N.action) (u:T.state Ep.local) : real =
  if St.sound u.T.world (St.after store a u.T.world.N.public_log) &&
    tagged dom.BW.tag u.T.world.N.public_log (St.after store a u.T.world.N.public_log) &&
    dom.BW.full u.T.world (St.after store a u.T.world.N.public_log) then 0.0R else 1.0R
let kept (e:C.setup) (dom:BW.domain e) (store:St.store) (a:N.action) (b:BW.branch e dom) : bool =
  match b with | Inl u -> St.sound (fst (fst u)).T.world (St.after store a (F.control e u).F.base.C.log) &&
    tagged dom.BW.tag (F.control e u).F.base.C.log (St.after store a (F.control e u).F.base.C.log) &&
    dom.BW.full (fst (fst u)).T.world (St.after store a (F.control e u).F.base.C.log) | Inr _ -> true
let dropped (e:C.setup) (dom:BW.domain e) (store:St.store) (a:N.action) (b:BW.branch e dom) : bool = not (kept e dom store a b)
let unsound_at (e:C.setup) (dom:BW.domain e) (store:St.store) (a:N.action) (b:BW.branch e dom) : real =
  unsound dom store a (fst (BW.boundary e #dom b))

let wrap (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:BW.costs e dom)
  (run:BW.turns e dom go cost) (ap:apart e dom) (x:state e dom) (a:N.action{None? (intercept e ap.known (control e x) a)}) :
  Tot (d:D.dist (branch e dom){coupled e dom go ap x a (BW.risk e dom cost (fst x) a) d}) =
  let z = fst x in let st = fst (fst z) in let db = snd (fst z) in let w = st.T.world in
  let pc = F.control e z in let store = snd x in
  let d0 = inner e dom go norm cost run z a in
  begin match a with
  | N.Drive i _ _ ->
    St.absent store i; Q.decide e.limits e.kernel w (Q.replay e.limits w.N.public_log) a
  | _ -> () end;
  St.step e.limits e.kernel st store a;
  tagged_native e dom st store a;
  ap.full_plain z store a;
  let native = T.step e.limits e.kernel st a in
  D.supported_conj native (fun u -> St.sound u.T.world (St.after store a u.T.world.N.public_log))
    (fun u -> tagged dom.BW.tag u.T.world.N.public_log (St.after store a u.T.world.N.public_log));
  D.supported_conj native (fun u -> St.sound u.T.world (St.after store a u.T.world.N.public_log) /\
    tagged dom.BW.tag u.T.world.N.public_log (St.after store a u.T.world.N.public_log)) (fulfilled dom store a);
  null native (fun u -> (St.sound u.T.world (St.after store a u.T.world.N.public_log) /\
    tagged dom.BW.tag u.T.world.N.public_log (St.after store a u.T.world.N.public_log)) /\ fulfilled dom store a u) (unsound dom store a);
  [@@FStar.Attributes.inline_let_vc] let keep = kept e dom store a in
  [@@FStar.Attributes.inline_let_vc] let bad = dropped e dom store a in
  let mk (b:BW.branch e dom{keep b}) : y:branch e dom{
      fst (boundary e #dom y) == fst (BW.boundary e #dom b) /\
      snd (boundary e #dom y) == lift_out (after_tick store a) (snd (BW.boundary e #dom b)) /\ Inr? y == Inr? b} =
    match b with
    | Inl u -> Inl ((u,St.after store a (F.control e u).F.base.C.log) <: state e dom)
    | Inr (n,out) -> Inr (n,lift_out (after_tick store a) out) in
  eliminate forall l. D.expect d0 (fun b -> l (fst (BW.boundary e #dom b))) == D.expect native l with (unsound dom store a);
  D.expect_ext d0 (fun b -> unsound dom store a (fst (BW.boundary e #dom b))) (unsound_at e dom store a);
  assert (D.expect d0 (unsound_at e dom store a) == 0.0R);
  let below (b:BW.branch e dom) : Lemma (D.indicator bad b <=. unsound_at e dom store a b) =
    match b with | Inl u -> () | Inr _ -> () in
  FStar.Classical.forall_intro below;
  squeeze d0 bad (unsound_at e dom store a);
  let law = restrict keep mk d0 in
  let left (l:T.state Ep.local -> Tot real) :
    Lemma (D.expect law (fun b -> l (fst (boundary e #dom b))) == D.expect native l) =
    exact keep mk d0 (fun b -> l (fst (BW.boundary e #dom b))) (fun b -> l (fst (boundary e #dom b))) bad in
  let right (r:E.result (core & DB.state) -> Tot real) :
    Lemma (D.expect law (fun b -> r (snd (boundary e #dom b))) ==
      D.expect (E.run (tick e go ap.known (control e x) a) (C.step e) db) r) =
    exact keep mk d0 (fun b -> r (lift_out (after_tick store a) (snd (BW.boundary e #dom b))))
      (fun b -> r (snd (boundary e #dom b))) bad;
    tick_plain e go ap.known (control e x) a;
    plain_expect e go pc store a db r;
    [@@FStar.Attributes.inline_let_vc] let r' (out:E.result (F.state & DB.state)) = r (lift_out (after_tick store a) out) in
    eliminate forall r. D.expect d0 (fun b -> r (snd (BW.boundary e #dom b))) ==
      D.expect (E.run (CW.tick e go pc a) (C.step e) db) r with r';
    D.expect_ext d0 (fun b -> r' (snd (BW.boundary e #dom b)))
      (fun b -> r (lift_out (after_tick store a) (snd (BW.boundary e #dom b))));
    assert (D.expect law (fun b -> r (snd (boundary e #dom b))) ==
      D.expect d0 (fun b -> r (lift_out (after_tick store a) (snd (BW.boundary e #dom b)))));
    assert (D.expect (E.run (tick e go ap.known (control e x) a) (C.step e) db) r ==
      D.expect (E.run (CW.tick e go pc a) (C.step e) db) r') in
  FStar.Classical.forall_intro left; FStar.Classical.forall_intro right;
  exact keep mk d0 (D.indicator Inr?) (D.indicator Inr?) bad;
  law

let turn (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:BW.costs e dom)
  (run:BW.turns e dom go cost) (ap:apart e dom) (x:state e dom) (a:N.action) : D.dist (branch e dom) =
  match a with
  | N.Drive i offered cap -> (match intercept e ap.known (control e x) a with
    | Some v -> grab e dom go ap x i offered cap v
    | None -> wrap e dom go norm cost run ap x a)
  | _ -> wrap e dom go norm cost run ap x a

let risk (e:C.setup) (dom:BW.domain e) (ap:apart e dom) (cost:BW.costs e dom) (x:state e dom) (a:N.action) : real =
  if Some? (intercept e ap.known (control e x) a) then 0.0R else BW.risk e dom cost (fst x) a

let turned (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:BW.costs e dom)
  (run:BW.turns e dom go cost) (ap:apart e dom) (x:state e dom) (a:N.action) :
  Lemma (coupled e dom go ap x a (risk e dom ap cost x a) (turn e dom go norm cost run ap x a)) =
  match a with
  | N.Drive i offered cap -> (match intercept e ap.known (control e x) a with | Some v -> () | None -> ())
  | _ -> ()

let model (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:BW.costs e dom)
  (run:BW.turns e dom go cost) (ap:apart e dom) : W.model Ep.local core (state e dom) =
  {W.b=e.limits;k=e.kernel;a=e.strategy;history=(fun (pc:core) -> F.history (fst pc));tick=tick e go ap.known;step=C.step e;
   native=(fun (x:state e dom) -> fst (fst (fst x)));pc=(fun x -> control e x);db=(fun x -> snd (fst (fst x)));
   synced=(fun _ -> ());inv=inv e;normal=(fun pc a db -> normal e go norm ap.known pc a db);
   turn=turn e dom go norm cost run ap}

private let local_intro (#s #v #z:Type0) (m:W.model s v z) (u:z) (a:N.action) (d:D.dist (W.branch m){m.turn u a == d})
  (l:T.state s -> Tot real) (r:E.result (v & DB.state) -> Tot real)
  (_:unit{D.expect d (fun b -> l (W.native_of m b)) == D.expect (T.step m.b m.k (m.native u) a) l /\
          D.expect d (fun b -> r (W.core_of m b)) == D.expect (E.run (m.tick (m.pc u) a) m.step (m.db u)) r}) :
  Lemma (W.local_law m u a l r) = ()

let local (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:BW.costs e dom)
  (run:BW.turns e dom go cost) (ap:apart e dom) (x:state e dom) (a:N.action)
  (l:T.state Ep.local -> Tot real) (r:E.result (core & DB.state) -> Tot real) :
  Lemma (let m = model e dom go norm cost run ap in W.local_law m x a l r /\
    D.probability (m.turn x a) Inr? <=. risk e dom ap cost x a) =
  [@@FStar.Attributes.inline_let_vc] let m = model e dom go norm cost run ap in
  let d = turn e dom go norm cost run ap x a in
  turned e dom go norm cost run ap x a;
  assert (m.turn x a == turn e dom go norm cost run ap x a) by (FStar.Tactics.norm [delta_only [`%model];iota;zeta]; FStar.Tactics.trefl ());
  let each (b:branch e dom) : Lemma (W.boundary_of m b == boundary e #dom b) = match b with | Inl _ | Inr _ -> () in
  FStar.Classical.forall_intro each;
  D.expect_ext d (fun b -> l (W.native_of m b)) (fun b -> l (fst (boundary e #dom b)));
  D.expect_ext d (fun b -> r (W.core_of m b)) (fun b -> r (snd (boundary e #dom b)));
  eliminate forall f. D.expect d (fun b -> f (fst (boundary e #dom b))) == D.expect (T.step e.limits e.kernel (fst (fst (fst x))) a) f with l;
  eliminate forall f. D.expect d (fun b -> f (snd (boundary e #dom b))) ==
    D.expect (E.run (tick e go ap.known (control e x) a) (C.step e) (snd (fst (fst x)))) f with r;
  assert (m.tick (m.pc x) a == tick e go ap.known (control e x) a);
  assert (D.expect #(W.branch m) d (fun b -> l (W.native_of m b)) ==
    D.expect #(branch e dom) d (fun b -> l (W.native_of m b))) by (FStar.Tactics.trefl ());
  assert (D.expect #(W.branch m) d (fun b -> r (W.core_of m b)) ==
    D.expect #(branch e dom) d (fun b -> r (W.core_of m b))) by (FStar.Tactics.trefl ());
  assert (D.probability #(W.branch m) d Inr? == D.probability #(branch e dom) d Inr?) by (FStar.Tactics.trefl ());
  local_intro m x a d l r ()

module Test = Atlas.KeySchedule.ActiveAppPrefixTest
module Core = Atlas.KeySchedule.ActiveAppCoreTest
module Index = Atlas.KeySchedule.ActiveAppAcceptanceIndex
module Policy = Atlas.KeySchedule.ActiveAppShareOrigin
module Unread = Atlas.KeySchedule.ActiveAppUnread
module QB = SSProve.QueryBound

let view (pc:core) = CW.view (fst pc)
let initial (e:C.setup) (dom:BW.domain e) : state e dom = dom.BW.full_start (); BW.initial e dom,[]

let tick_reads (e:C.setup) (go:CW.drive e) (known:F.state -> N.sid -> option St.held)
  (reads:(s:F.state -> a:N.action -> Lemma (Core.unread (CW.tick e go s a)))) (pc:core) (a:N.action) :
  Lemma (Core.unread (tick e go known pc a)) =
  let viaplain () : Lemma (Core.unread (plain e go pc a)) =
    reads (fst pc) a;
    assert (Core.unread (plain e go pc a)) by (
      FStar.Tactics.norm [delta_only [`%plain]]; FStar.Tactics.apply_lemma (`Unread.bind); FStar.Tactics.iterAll FStar.Tactics.smt) in
  match a with
  | N.Drive i offered cap -> (match intercept e known pc a with
    | Some v ->
      Unread.sample (draw e (fst pc) (fst v) (snd v) offered cap);
      tick_drive e go known pc i offered cap v;
      assert (Core.unread (sampled_tick e pc i offered cap v)) by (
        FStar.Tactics.norm [delta_only [`%sampled_tick]];
        FStar.Tactics.apply_lemma (`Unread.bind); FStar.Tactics.split ();
        FStar.Tactics.apply_lemma (`Unread.sample);
        let _ = FStar.Tactics.forall_intro () in FStar.Tactics.compute (); FStar.Tactics.trivial ())
    | None -> viaplain ())
  | _ -> viaplain ()

let tick_calls (e:C.setup) (go:CW.drive e) (known:F.state -> N.sid -> option St.held) (calls:nat)
  (bound:(s:F.state -> a:N.action -> Lemma (QB.bounded (CW.tick e go s a) calls))) (pc:core) (a:N.action) :
  Lemma (QB.bounded (tick e go known pc a) calls) =
  let viaplain () : Lemma (QB.bounded (plain e go pc a) calls) =
    bound (fst pc) a;
    assert (plain e go pc a == O.bind (CW.tick e go (fst pc) a) (fun s -> O.Ret (after_tick (snd pc) a s))) by (FStar.Tactics.trefl ());
    FStar.Classical.forall_intro (fun s -> QB.ret #TLS.Core.request #_ #TLS.Core.response (after_tick (snd pc) a s) 0);
    QB.bind (CW.tick e go (fst pc) a) (fun s -> O.Ret #TLS.Core.request #TLS.Core.response (after_tick (snd pc) a s)) calls 0 in
  match a with
  | N.Drive i offered cap -> (match intercept e known pc a with
    | Some v ->
      Atlas.KeySchedule.ActiveTrafficFinished.no_calls #TLS.Core.request #TLS.Core.response (draw e (fst pc) (fst v) (snd v) offered cap);
      assert (sampled_tick e pc i offered cap v ==
        O.bind (O.sample #TLS.Core.request #TLS.Core.response (draw e (fst pc) (fst v) (snd v) offered cap))
          (fun q -> O.Ret (settle e (fst pc) (snd pc) i offered cap (fst v) (snd v) q))) by (FStar.Tactics.trefl ());
      FStar.Classical.forall_intro (fun q -> QB.ret #TLS.Core.request #_ #TLS.Core.response
        (settle e (fst pc) (snd pc) i offered cap (fst v) (snd v) q) 0);
      QB.bind (O.sample #TLS.Core.request #TLS.Core.response (draw e (fst pc) (fst v) (snd v) offered cap))
        (fun q -> O.Ret #TLS.Core.request #TLS.Core.response (settle e (fst pc) (snd pc) i offered cap (fst v) (snd v) q)) 0 0;
      QB.monotone (sampled_tick e pc i offered cap v) 0 calls
    | None -> viaplain ())
  | _ -> viaplain ()

private let widen (p q k x y:real) : Lemma
  (requires SSProve.Game.gap_le p q (k +. 2.0R *. x) /\ x <=. y)
  (ensures SSProve.Game.gap_le p q (k +. 2.0R *. y)) = ()

let clean (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:BW.costs e dom)
  (run:BW.turns e dom go cost) (ap:apart e dom) (x:state e dom) :
  Lemma (Test.ready (Policy.policy Ep.project) e.index view (W.aligned (model e dom go norm cost run ap) x)) =
  CW.ready e (fst x);
  assert (W.aligned (model e dom go norm cost run ap) x == (fst (fst (fst x)),E.Normal (control e x,snd (fst (fst x)))))

let application (#t:Type0) (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:BW.costs e dom)
  (run:BW.turns e dom go cost) (ap:apart e dom)
  (reads:(s:F.state -> a:N.action -> Lemma (Core.unread (CW.tick e go s a))))
  (red:Core.reduction t{BW.primitive red /\ red.pr == e.pr /\ red.parse == e.parse /\
    red.dh == Atlas.KeySchedule.DH.completion e.dh /\ red.adversary.act == e.strategy /\ red.reveals == e.limits.actions /\
    SSProve.Oracle.bind red.before red.after == Test.program (model e dom go norm cost run ap) red.adversary view e.limits.actions (initial e dom)}) :
  Lemma (let m = model e dom go norm cost run ap in let play = T.experiment e.limits e.kernel e.strategy in
    let track = Policy.policy Ep.project in let fuel = e.limits.actions in let z = initial e dom in
    SSProve.Game.gap_le (Index.part play red.adversary false e.index) (Index.part play red.adversary true e.index)
      (Core.cost red +. 2.0R *. (W.budget m (risk e dom ap cost) fuel z +.
        D.expect (W.walk m fuel z) (Test.remainder track fuel red.adversary e.index view)))) =
  [@@FStar.Attributes.inline_let_vc] let m = model e dom go norm cost run ap in
  [@@FStar.Attributes.inline_let_vc] let track = Policy.policy Ep.project in let fuel = e.limits.actions in let z = initial e dom in
  let law (u:state e dom) (a:N.action) (l:T.state Ep.local -> Tot real) (r:E.result (core & DB.state) -> Tot real) :
    Lemma (W.local_law m u a l r) = local e dom go norm cost run ap u a l r in
  let bound (u:state e dom) (a:N.action) : Lemma (D.probability (m.turn u a) Inr? <=. risk e dom ap cost u a) =
    local e dom go norm cost run ap u a (fun _ -> 0.0R) (fun _ -> 0.0R) in
  let ready (u:state e dom) : Lemma (Test.ready track e.index view (W.aligned m u)) = clean e dom go norm cost run ap u in
  let tick (pc:core) (act:N.action) : Lemma (Core.unread (m.tick pc act)) = tick_reads e go ap.known reads pc act in
  FStar.Classical.forall_intro_2 tick; Unread.program m red.adversary view fuel z; BW.certify red;
  Test.application m red track e.index view fuel z law ready;
  Test.charge_bound m track fuel red.adversary e.index view (risk e dom ap cost) bound fuel z;
  let play = T.run m.b m.k m.a fuel (m.native z) in
  assert (play == T.experiment e.limits e.kernel e.strategy);
  [@@FStar.Attributes.inline_let_vc] let d = W.walk m fuel z in
  let x = D.expect #(W.marked Ep.local core) d (Test.charge track fuel red.adversary e.index view) in
  let y = W.budget m (risk e dom ap cost) fuel z +. D.expect #(W.marked Ep.local core) d (Test.remainder track fuel red.adversary e.index view) in
  widen (Index.part play red.adversary false e.index) (Index.part play red.adversary true e.index) (Core.cost red) x y

private let unused_pair : Atlas.KeySchedule.ActiveAppFreshPair.client & Atlas.KeySchedule.ActiveAppFreshPair.server =
  let r = Atlas.KeySchedule.NoPSKExecution.make_nodes 0 0 [] [] in
  Atlas.KeySchedule.Plan.address r.Atlas.KeySchedule.NoPSKExecution.client_application,
  Atlas.KeySchedule.Plan.address r.Atlas.KeySchedule.NoPSKExecution.server_application

let reduction (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:BW.costs e dom)
  (run:BW.turns e dom go cost) (ap:apart e dom)
  (calls:nat) (bound:(s:F.state -> a:N.action -> Lemma (QB.bounded (CW.tick e go s a) calls)))
  (pr:TLS.Crypto.primitives) (limit:nat{2*(e.limits.actions*calls+(2+2*e.limits.actions)) <= limit})
  (adv:N.adversary{adv.act == e.strategy}) (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early outputs:real) : Core.reduction unit =
  let m = model e dom go norm cost run ap in let fuel = e.limits.actions in let z = initial e dom in
  let tick (pc:core) (act:N.action) : Lemma (QB.bounded (m.tick pc act) calls) = tick_calls e go ap.known calls bound pc act in
  FStar.Classical.forall_intro_2 tick; Test.program_budget m adv view fuel calls z;
  {Core.pr=e.pr;dh=Atlas.KeySchedule.DH.completion e.dh;limit;parse=e.parse;
   before=SSProve.Oracle.Ret ();after=(fun () -> Test.program m adv view fuel z);reveals=fuel;queries=fuel*calls;
   pair=(fun _ -> unused_pair);fuel=(fun _ -> 0);
   adversary=adv;preprocess;entry;sodh;xtr;xpd;hash;endpoint_hash;early;outputs}

let secure (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:BW.costs e dom)
  (run:BW.turns e dom go cost) (ap:apart e dom)
  (calls:nat) (bound:(s:F.state -> a:N.action -> Lemma (QB.bounded (CW.tick e go s a) calls)))
  (pr:TLS.Crypto.primitives) (limit:nat{2*(e.limits.actions*calls+(2+2*e.limits.actions)) <= limit})
  (adv:N.adversary{adv.act == e.strategy}) (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early outputs:real) : prop =
  let red = reduction e dom go norm cost run ap calls bound pr limit adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs in
  let m = model e dom go norm cost run ap in let play = T.experiment e.limits e.kernel e.strategy in
  let track = Policy.policy Ep.project in let fuel = e.limits.actions in let z = initial e dom in
  SSProve.Game.gap_le (Index.part play adv false e.index) (Index.part play adv true e.index)
    (Core.cost red +. 2.0R *. (W.budget m (risk e dom ap cost) fuel z +.
      D.expect (W.walk m fuel z) (Test.remainder track fuel adv e.index view)))

let closed (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:BW.costs e dom)
  (run:BW.turns e dom go cost) (ap:apart e dom)
  (reads:(s:F.state -> a:N.action -> Lemma (Core.unread (CW.tick e go s a))))
  (calls:nat) (bound:(s:F.state -> a:N.action -> Lemma (QB.bounded (CW.tick e go s a) calls)))
  (pr:TLS.Crypto.primitives{pr == e.pr}) (limit:nat{2*(e.limits.actions*calls+(2+2*e.limits.actions)) <= limit})
  (adv:N.adversary{adv.act == e.strategy}) (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early outputs:real) :
  Lemma (requires BW.primitive (reduction e dom go norm cost run ap calls bound pr limit adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs))
    (ensures secure e dom go norm cost run ap calls bound pr limit adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs) =
  let red = reduction e dom go norm cost run ap calls bound pr limit adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs in
  assert (SSProve.Oracle.bind red.before red.after == Test.program (model e dom go norm cost run ap) adv view e.limits.actions (initial e dom));
  application e dom go norm cost run ap reads red

let remainder_bound (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:BW.costs e dom)
  (run:BW.turns e dom go cost) (ap:apart e dom) (adv:N.adversary) :
  Lemma (D.expect (W.walk (model e dom go norm cost run ap) e.limits.actions (initial e dom))
      (Test.remainder (Policy.policy Ep.project) e.limits.actions adv e.index view) <=.
    D.probability (T.experiment e.limits e.kernel e.strategy)
      (Atlas.KeySchedule.ActiveAppNominationJoint.excluded (Policy.policy Ep.project) e.limits.actions e.index)) =
  [@@FStar.Attributes.inline_let_vc] let m = model e dom go norm cost run ap in
  let law (u:state e dom) (a:N.action) (l:T.state Ep.local -> Tot real) (r:E.result (core & DB.state) -> Tot real) :
    Lemma (W.local_law m u a l r) = local e dom go norm cost run ap u a l r in
  Test.remainder_bound m (Policy.policy Ep.project) e.limits.actions adv e.index view law e.limits.actions (initial e dom);
  assert (T.run m.b m.k m.a e.limits.actions (m.native (initial e dom)) == T.experiment e.limits e.kernel e.strategy)
