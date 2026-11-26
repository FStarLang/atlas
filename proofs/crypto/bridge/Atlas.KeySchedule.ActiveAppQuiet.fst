module Atlas.KeySchedule.ActiveAppQuiet

module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module C = Atlas.KeySchedule.ActiveCut
module J = Atlas.KeySchedule.ActiveAppNominationJoint
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module B = TLS.Components
module Core = TLS.Core
module Byte = TLS13.Bytes

// The only private directory operation here is the requested disclosure.
let reply (b:N.limits) (next ingress:nat) (live:N.sid -> bool)
  (registered:TLS13.Types.hostname -> bool) (leak:TLS13.Types.hostname -> option TLS13.Crypto.Spec.p256_private)
  (a:N.action) : N.reply =
  match a with
  | N.Start r name -> if next < b.sessions && (r = N.Client || registered name) then N.Started next else N.Refused
  | N.Feed i bytes -> if live i && Byte.length bytes <= ingress then N.Ok else N.Refused
  | N.Disconnect i -> if live i then N.Ok else N.Refused
  | N.CorruptSigningKey name -> (match leak name with | None -> N.Refused | Some sk -> N.Disclosed sk)
  | N.Drive _ _ _ -> N.Refused

let live (#s:Type0) (w:N.world s) (i:N.sid) = match w.at i with | Some c -> c.live | None -> false
let registered (d:N.directory) name = Some? (N.lookup name d)
let disclose (d:N.directory) name = match N.lookup name d with | Some c -> Some c.scalar | None -> None

let observed (#s:Type0) (b:N.limits) (k:N.kernel s) (w:N.world s) (a:N.action) =
  reply b w.next w.input_left (live w) (registered k.credentials) (disclose k.credentials) a

private let one_reply (#s:Type0) (b:N.limits) (k:N.kernel s) (w:N.world s) (a:N.action{not (T.enabled b w a)}) :
  Lemma (exists (u:N.world s). N.step b k w a == D.Return u /\ u.public_log == (a,observed b k w a)::w.public_log) =
  match a with
  | N.Start r name -> (match r,N.lookup name k.credentials with
    | N.Client,None | N.Client,Some _ | N.Server,None | N.Server,Some _ -> ())
  | N.CorruptSigningKey name -> (match N.lookup name k.credentials with | None | Some _ -> ())
  | N.Disconnect i | N.Feed i _ | N.Drive i _ _ -> (match w.at i with | None | Some _ -> ())

let update (j:nat) (h:N.history) (m:J.monitor) (a:N.action) (r:N.reply) (p:option N.point) =
  (a,r)::h,J.advance_ticket j m (match p with | None -> J.Idle | Some p -> J.Disclosure p)

let program (j:nat) (h:N.history) (m:J.monitor) (a:N.action) (r:N.reply) (p:option N.point)
  : O.code Core.request Core.response (N.history & J.monitor) = O.Ret (update j h m a r p)

private let singleton (#a #b:Type0) (f:a -> Tot b) (d:D.dist a) (y:b{D.map f d == D.Return y}) :
  Lemma (exists x. d == D.Return x /\ f x == y) =
  match d with | D.Return _ -> () | _ -> false_elim ()

let paired (#s:Type0) (j:nat) (b:N.limits) (k:N.kernel s) (st:T.state s) (a:N.action{not (T.enabled b st.world a)})
  (db:B.state) (handler:E.handler Core.request Core.response B.state) :
  Lemma (let r = observed b k st.world a in let p = T.disclosure k a in
    let cmd = program j st.world.public_log (J.monitor_at j st.past) a r p in
    exists (next:T.state s). T.step b k st a == D.Return next /\ next.past == C.Quiet p::st.past /\
      E.run cmd handler db == D.Return (E.Normal ((next.world.public_log,J.monitor_at j next.past),db))) =
  let w = st.world in let p = T.disclosure k a in let r = observed b k w a in
  let tick:C.tick s = C.Quiet p in let d = T.quiet b k st a in
  one_reply b k w a;
  eliminate exists (u:N.world s). N.step b k w a == D.Return u /\ u.public_log == (a,r)::w.public_log with (
    singleton (fun (x:T.state s) -> x.world) d u;
    eliminate exists (x:T.state s). d == D.Return x /\ x.world == u with (
      assert (x.past == tick::st.past);
      match p with | None | Some _ -> ()))

// Reconstruct the scheduler's resource counters from replies, not from
// endpoint state. Drive reserves its cap even when it emits fewer bytes.
noeq type counters = { next:nat; ingress:nat; egress:nat; work:nat; alive:N.sid -> bool }

let start (b:N.limits) : counters =
  {next=0;ingress=b.ingress;egress=b.egress;work=b.work;alive=(fun _ -> false)}

let set (t:counters) (i:N.sid) (on:bool) =
  {t with alive=(fun j -> if j = i then on else t.alive j)}

let account (b:N.limits) (t:counters) (a:N.action) (r:N.reply) : counters =
  match a,r with
  | N.Start _ _,N.Started i -> set {t with next=t.next+1} i true
  | N.Feed _ bytes,N.Ok -> {t with ingress=t.ingress - min t.ingress (Byte.length bytes)}
  | N.Disconnect i,N.Ok -> set t i false
  | N.Drive i _ cap,N.Output _ status ->
    set {t with egress=t.egress-min cap t.egress;work=t.work-min b.per_drive t.work} i (status = N.Running)
  | _ -> t

let rec replay (b:N.limits) (h:N.history) : Tot counters (decreases h) =
  match h with | [] -> start b | (a,r)::prior -> account b (replay b prior) a r

let tracks (#s:Type0) (t:counters) (w:N.world s) =
  t.next == w.next /\ t.ingress == w.input_left /\ t.egress == w.output_left /\ t.work == w.work_left /\
  (forall i. t.alive i == live w i)

let eligible (t:counters) (a:N.action) =
  match a with | N.Drive i _ cap -> t.alive i && cap <= t.egress && t.work > 0 | _ -> false

let initial (#s:Type0) (b:N.limits) : Lemma (tracks (start b) (N.initial #s b)) = ()

let decide (#s:Type0) (b:N.limits) (k:N.kernel s) (w:N.world s) (t:counters{tracks t w}) (a:N.action) :
  Lemma (eligible t a == T.enabled b w a /\
    reply b t.next t.ingress t.alive (registered k.credentials) (disclose k.credentials) a == observed b k w a) =
  match a with
  | N.Drive i _ _ | N.Feed i _ | N.Disconnect i -> (match w.at i with | None | Some _ -> ())
  | _ -> ()

let quiet_counters (#s:Type0) (b:N.limits) (k:N.kernel s) (w:N.world s) (t:counters{tracks t w})
  (a:N.action{not (T.enabled b w a)}) :
  Lemma (D.supported (N.step b k w a) (tracks (account b t a (observed b k w a)))) =
  match a with
  | N.Start r name -> (match r,N.lookup name k.credentials with
    | N.Client,None | N.Client,Some _ | N.Server,None | N.Server,Some _ -> ())
  | N.CorruptSigningKey name -> (match N.lookup name k.credentials with | None | Some _ -> ())
  | N.Feed i _ | N.Disconnect i | N.Drive i _ _ -> (match w.at i with | None | Some _ -> ())

let rec unchanged (#s:Type0) (w:N.world s) (i:N.sid) (p:option N.point) (#r:N.role)
  (ms:list (N.milestone r)) : Lemma (ensures (let u = N.record_many w i p ms in
    u.at == w.at /\ u.next == w.next /\ u.input_left == w.input_left /\ u.output_left == w.output_left /\
    u.work_left == w.work_left /\ u.public_log == w.public_log)) (decreases ms) =
  match ms with | [] -> () | m::tl ->
    match m with | N.ProducedServerFinished _ | N.VerifiedClientFinished | N.VerifiedServerFinished _ | N.VerifiedOutsideProfile _ ->
      unchanged (N.record w i p (Some m)) i p tl

let drive_counters (#s:Type0) (j:nat) (b:N.limits) (k:N.kernel s) (st:T.state s)
  (t:counters{tracks t st.world}) (i:N.sid) (c:N.cell s{st.world.at i == Some c /\ c.live})
  (offered cap:nat{cap <= st.world.output_left /\ st.world.work_left > 0})
  (q:N.quantum s c.side (min offered (Byte.length c.pending)) cap) :
  Lemma (let n = min offered (Byte.length c.pending) in let fuel = min b.per_drive st.world.work_left in
    let a = N.Drive i offered cap in let r = N.Output q.emitted q.outcome in
    let next = T.driven k st i c n cap fuel a q in
    tracks (account b t a r) next.world /\ next.world.public_log == (a,r)::st.world.public_log /\
    J.monitor_at j next.past == J.advance_ticket j (J.monitor_at j st.past)
      (J.event_of (C.Ran i c (Byte.take n c.pending) cap fuel q))) =
  let w = st.world in let fuel = min b.per_drive w.work_left in
  let sigs = match c.side,c.intended with
    | N.Server,Some p -> FStar.List.Tot.append w.signatures (N.tag_attempts i p q.attempts)
    | _ -> w.signatures in
  unchanged {w with output_left=w.output_left-cap;work_left=w.work_left-fuel;signatures=sigs;
    rng=FStar.List.Tot.append w.rng q.draws} i c.intended q.milestones

let synchronized (#s:Type0) (b:N.limits) (st:T.state s) =
  tracks (replay b st.world.public_log) st.world

let round (#s:Type0) (b:N.limits) (k:N.kernel s) (st:T.state s{synchronized b st}) (a:N.action) :
  Lemma (D.supported (T.step b k st a) (synchronized b)) =
  let w = st.world in let t = replay b w.public_log in
  if not (T.enabled b w a) then (
    let r = observed b k w a in let d = T.quiet b k st a in
    quiet_counters b k w t a; one_reply b k w a;
    eliminate exists (u:N.world s). N.step b k w a == D.Return u /\ u.public_log == (a,r)::w.public_log with (
      singleton (fun (x:T.state s) -> x.world) d u;
      eliminate exists (x:T.state s). d == D.Return x /\ x.world == u with (
        assert (tracks (account b t a r) u);
        assert (replay b u.public_log == account b t a r);
        assert (synchronized b x))))
  else match a with
    | N.Drive i offered cap ->
      let Some c = w.at i in let n = min offered (Byte.length c.pending) in let fuel = min b.per_drive w.work_left in
      let choices = k.drive c.side c.local w.rng (Byte.take n c.pending) cap fuel in
      let finish = T.drive_result k st i c n cap fuel a in
      let one (q:N.quantum s c.side n cap) : Lemma (D.supported (finish q) (synchronized b)) =
        drive_counters 0 b k st t i c offered cap q in
      FStar.Classical.forall_intro one; D.supported_all choices (fun q -> D.supported (finish q) (synchronized b));
      D.supported_bind choices finish (synchronized b); T.driven_step b k st i offered cap c
    | _ -> false_elim ()

let rec play (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (fuel:nat) (st:T.state s{synchronized b st}) :
  Lemma (ensures D.supported (T.run b k a fuel st) (synchronized b)) (decreases fuel) =
  if fuel > 0 then (
    let next = T.run b k a (fuel-1) in let cont = T.follow b k st next in let ok = synchronized #s b in
    let one choice : Lemma (D.supported (cont choice) ok) =
      match choice with | None -> () | Some act ->
        let d = T.step b k st act in round b k st act;
        let sub (u:T.state s) : Lemma (ok u ==> D.supported (next u) ok) =
          if ok u then play b k a (fuel-1) u in
        FStar.Classical.forall_intro sub; D.supported_mono d ok (fun u -> D.supported (next u) ok);
        D.supported_bind d next ok in
    FStar.Classical.forall_intro one;
    let choices = a st.world.public_log in D.supported_all choices (fun choice -> D.supported (cont choice) ok);
    D.supported_bind choices cont ok; T.unfold_run b k a fuel st)

let public_accounting (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) :
  Lemma (D.supported (T.experiment b k a) (synchronized b)) =
  initial #s b; play b k a b.actions {T.world=N.initial b;T.past=[]}

module Client = Atlas.KeySchedule.ActiveClientAcceptanceLaw
type certificates = list (TLS13.Types.hostname & Byte.bytes)

let rec largest (cs:certificates) : Tot nat (decreases cs) =
  match cs with | [] -> 0 | (_,leaf)::tl -> let n = largest tl in if Byte.length leaf > n then Byte.length leaf else n

let rec route (#n:nat) (decode:Client.decoder n) (cs:certificates{largest cs <= n}) (name:TLS13.Types.hostname) :
  Tot (option N.point) (decreases cs) =
  match cs with | [] -> None | (nm,leaf)::tl -> if name = nm then decode leaf else route decode tl name

let rec route_exact (#n:nat) (decode:Client.decoder n) (d:N.directory{largest (N.public_directory d) <= n})
  (name:TLS13.Types.hostname) :
  Lemma (ensures route decode (N.public_directory d) name ==
    (match N.lookup name d with | None -> None | Some c -> Some c.verification_point)) (decreases d) =
  match d with | [] -> () | (nm,c)::tl -> if nm = name then () else route_exact decode tl name

let administrative (#n:nat) (decode:Client.decoder n) (cs:certificates{largest cs <= n})
  (leak:TLS13.Types.hostname -> option TLS13.Crypto.Spec.p256_private) (j:nat) (b:N.limits)
  (h:N.history) (m:J.monitor) (a:N.action) =
  let t = replay b h in let pt = route decode cs in
  let r = reply b t.next t.ingress t.alive (fun name -> Some? (pt name)) leak a in
  program j h m a r (match a with | N.CorruptSigningKey name -> pt name | _ -> None)

let public_turn (#s:Type0) (b:N.limits) (pub:N.public_setup)
  (k:N.kernel s{pub.certificates == N.public_directory k.credentials}) (decode:Client.decoder (largest pub.certificates))
  (j:nat) (st:T.state s{synchronized b st}) (a:N.action{not (eligible (replay b st.world.public_log) a)})
  (db:B.state) (handler:E.handler Core.request Core.response B.state) :
  Lemma (let cmd = administrative decode pub.certificates (disclose k.credentials) j b st.world.public_log (J.monitor_at j st.past) a in
    exists (next:T.state s). T.step b k st a == D.Return next /\ next.past == C.Quiet (T.disclosure k a)::st.past /\
      E.run cmd handler db == D.Return (E.Normal ((next.world.public_log,J.monitor_at j next.past),db))) =
  let w = st.world in let t = replay b w.public_log in decide b k w t a;
  paired j b k st a db handler;
  match a with | N.Start _ name | N.CorruptSigningKey name -> route_exact decode k.credentials name;
    (match N.lookup name k.credentials with | None | Some _ -> ())
  | N.Feed _ _ | N.Disconnect _ | N.Drive _ _ _ -> ()
