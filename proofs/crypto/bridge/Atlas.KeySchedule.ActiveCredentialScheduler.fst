module Atlas.KeySchedule.ActiveCredentialScheduler

module N = Atlas.KeySchedule.ActiveHandshake
module P = Atlas.KeySchedule.ActiveCredentialProjection
module U = Atlas.KeySchedule.ActiveCredentialUnion
module I = Atlas.KeySchedule.ActiveCredentialProgram
module A = Atlas.KeySchedule.ActiveAliases
module B = TLS13.Bytes
module TLS = TLS13.Types
module D = SSProve.Distribution
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module L = FStar.List.Tot
module Coins = Atlas.KeySchedule.ActiveRefreshProgram
module Prefix = Atlas.KeySchedule.ActivePrefix
module V = Atlas.KeySchedule.ClientSignature
open FStar.Real

type published (c:pos) = {name:TLS.hostname; slot:P.index c; point:N.point; leaf:B.bytes}
let publish (#c:pos) (s:U.provisioning c) (b:A.binding s) : published c =
  {name=b.name;slot=b.slot;point=(s.cred b.slot).verification_point;leaf=b.leaf}

let rec resolve (#c:pos) (name:TLS.hostname) (xs:list (published c)) : Tot (option (published c)) (decreases xs) =
  match xs with | [] -> None | x::tl -> if x.name = name then Some x else resolve name tl

let rec lookup (#c:pos) (s:U.provisioning c) (name:TLS.hostname) (bs:list (A.binding s))
  : Lemma (match resolve name (L.map (publish s) bs),N.lookup name (A.directory bs) with
    | None,None -> True | Some x,Some cr -> x.leaf == cr.N.identity /\ x.point == cr.N.verification_point /\
       U.key s x.slot == cr.N.scalar | _,_ -> False) (decreases bs) =
  match bs with | [] -> () | _::tl -> lookup s name tl

noeq type initializers (state:Type0) = {
  client:TLS.hostname -> state;
  server:TLS.hostname -> B.bytes -> N.point -> state
}

// A scheduler round is either deterministic, a single disclosure call, or
// a native drive. Neither construction nor dispatch requires a signing key.
noeq type round (s:Type0) (c:pos) =
  | Next : N.world s -> round s c
  | Leak : P.index c -> (TLS13.Crypto.Spec.p256_private -> N.world s) -> round s c
  | Run : i:N.sid -> cell:N.cell s -> input:B.bytes -> cap:nat -> fuel:pos ->
      (N.quantum s cell.side (B.length input) cap -> N.world s) -> round s c

private let rec records (#s:Type0) (w:N.world s) (i:N.sid) (p:option N.point)
  (#r:N.role) (es:list (N.milestone r)) : Lemma
  (let u = N.record_many w i p es in
   u.work_left == w.work_left /\ u.signatures == w.signatures /\ u.exposed == w.exposed) (decreases es) =
  match es with
  | [] -> ()
  | e::tl -> (match e with
    | N.ProducedServerFinished _ | N.VerifiedServerFinished _ | N.VerifiedOutsideProfile _ | N.VerifiedClientFinished ->
      records (N.record w i p (Some e)) i p tl)

let commit (#s:Type0) (w:N.world s) (a:N.action) (i:N.sid) (cell:N.cell s)
  (n:nat{n <= B.length cell.pending}) (cap:nat{cap <= w.output_left}) (fuel:nat{fuel <= w.work_left})
  (q:N.quantum s cell.side n cap) : u:N.world s{u.work_left == w.work_left-fuel /\
    (let v = N.finish_drive w i cell n cap fuel q in u == {v with public_log=(a,N.Output q.emitted q.outcome)::v.public_log}) /\
    u.exposed == w.exposed /\ u.signatures == (match cell.side,cell.intended with
    | N.Server,Some p -> L.append w.signatures (N.tag_attempts i p q.attempts)
    | _ -> w.signatures)} =
  let sigs = match cell.side,cell.intended with
    | N.Server,Some p -> L.append w.signatures (N.tag_attempts i p q.attempts)
    | _ -> w.signatures in
  records {w with output_left=w.output_left-cap;work_left=w.work_left-fuel;
    signatures=sigs;rng=L.append w.rng q.draws} i cell.intended q.milestones;
  let u = N.finish_drive w i cell n cap fuel q in
  {u with public_log=(a,N.Output q.emitted q.outcome)::u.public_log}

private let reserved (#s:Type0) (#c:pos) (r:round s c) (work:nat) : prop =
  match r with
  | Next u -> u.N.work_left <= work
  | Leak _ k -> forall sk. (k sk).N.work_left <= work
  | Run _ _ _ _ fuel k -> fuel <= work /\ (forall q. (k q).N.work_left <= work-fuel)

let dispatch (#s:Type0) (#c:pos) (b:N.limits) (names:list (published c)) (init:initializers s)
  (w:N.world s) (a:N.action) : r:round s c{reserved r w.work_left} =
  let log (u:N.world s) (res:N.reply) = {u with public_log=(a,res)::u.public_log} in
  let reject = Next (log w N.Refused) in
  match a with
  | N.Start r name ->
    if w.next >= b.sessions then reject else
    let start (p:option N.point{r == N.Server ==> Some? p}) (st:s) =
      let cell:N.cell s = {side=r;intended=p;local=st;pending=B.empty;live=true} in
      Next (log (N.put {w with next=w.next+1} w.next cell) (N.Started w.next)) in
    (match r,resolve name names with
     | N.Client,None -> start None (init.client name)
     | N.Client,Some x -> start (Some x.point) (init.client name)
     | N.Server,None -> reject
     | N.Server,Some x -> start (Some x.point) (init.server name x.leaf x.point))
  | N.CorruptSigningKey name -> (match resolve name names with
    | None -> reject
    | Some x -> Leak x.slot (fun sk -> log {w with exposed=x.point::w.exposed} (N.Disclosed sk)))
  | N.Feed i bytes -> (match w.at i with
    | Some cell -> if cell.live && B.length bytes <= w.input_left then
      Next (log (N.put {w with input_left=w.input_left-B.length bytes} i
        {cell with pending=B.append cell.pending bytes}) N.Ok) else reject
    | _ -> reject)
  | N.Disconnect i -> (match w.at i with
    | Some cell -> if cell.live then Next (log (N.put w i {cell with live=false}) N.Ok) else reject
    | _ -> reject)
  | N.Drive i n cap -> (match w.at i with
    | Some cell -> if cell.live && cap <= w.output_left && w.work_left > 0 then
      let n = min n (B.length cell.pending) in let fuel = min b.per_drive w.work_left in
      Run i cell (B.take n cell.pending) cap fuel (commit w a i cell n cap fuel) else reject
    | _ -> reject)

let execute (#s:Type0) (#c:pos) (prov:U.provisioning c) (k:N.kernel s) (hist:N.rng_history) (r:round s c)
  : D.dist (N.world s) =
  match r with
  | Next w -> D.Return w
  | Leak i next -> D.Return (next (U.key prov i))
  | Run _ cell input cap fuel next -> D.map next (k.drive cell.side cell.local hist input cap fuel)

let initializes (#s:Type0) (k:N.kernel s) (init:initializers s) =
  (forall name. init.client name == k.init_client name) /\
  (forall name cred. N.lookup name k.credentials == Some cred ==>
    init.server name cred.N.identity cred.N.verification_point == k.init_server name cred)

let rec published_point (#c:pos) (prov:U.provisioning c) (bs:list (A.binding prov)) (name:TLS.hostname)
  : Lemma (match resolve name (L.map (publish prov) bs) with
    | Some x -> x.point == (prov.cred x.slot).verification_point | _ -> True) (decreases bs) =
  match bs with | [] -> () | _::tl -> published_point prov tl name

let journals (#s:Type0) (#c:pos) (prov:U.provisioning c) (bs:list (A.binding prov))
  (b:N.limits) (init:initializers s) (w:N.world s) (a:N.action) : Lemma
  (match dispatch b (L.map (publish prov) bs) init w a with
   | Next u -> u.signatures == w.signatures /\ u.exposed == w.exposed
   | Leak j next -> forall sk. (next sk).signatures == w.signatures /\
       (next sk).exposed == (prov.cred j).verification_point::w.exposed
   | Run i cell bytes cap _ next -> forall (q:N.quantum s cell.side (B.length bytes) cap). (next q).exposed == w.exposed /\
       (next q).signatures == (match cell.side,cell.intended with
        | N.Server,Some p -> L.append w.signatures (N.tag_attempts i p q.attempts)
        | _ -> w.signatures)) =
  let names = L.map (publish prov) bs in
  match a with
  | N.Start side name -> (match side,resolve name names with
    | N.Client,None | N.Client,Some _ | N.Server,None | N.Server,Some _ -> ())
  | N.CorruptSigningKey name -> published_point prov bs name;
    (match resolve name names with | None | Some _ -> ())
  | N.Feed i _ | N.Disconnect i | N.Drive i _ _ ->
    (match w.at i with | None | Some _ -> ())

private let run_eq (#s:Type0) (#c:pos) (prov:U.provisioning c) (k:N.kernel s)
  (hist:N.rng_history) (i:N.sid) (cell:N.cell s) (input:B.bytes) (cap:nat) (fuel:pos)
  (next:N.quantum s cell.side (B.length input) cap -> N.world s) : Lemma
  (execute prov k hist (Run i cell input cap fuel next) ==
    D.map next (k.drive cell.side cell.local hist input cap fuel)) =
  _ by (FStar.Tactics.trefl ())

let exact (#s:Type0) (#c:pos) (prov:U.provisioning c) (bs:list (A.binding prov)) (b:N.limits)
  (k:N.kernel s{k.credentials == A.directory bs}) (init:initializers s{initializes k init})
  (w:N.world s) (a:N.action) : Lemma
  (execute prov k w.rng (dispatch b (L.map (publish prov) bs) init w a) == N.step b k w a) =
  match a with
  | N.Start r name ->
    lookup prov name bs;
    (match r,resolve name (L.map (publish prov) bs),N.lookup name k.credentials with
     | N.Client,None,None | N.Server,None,None -> ()
     | N.Client,Some _,Some cr | N.Server,Some _,Some cr ->
       eliminate forall nm cred. N.lookup nm k.credentials == Some cred ==>
         init.server nm cred.N.identity cred.N.verification_point == k.init_server nm cred with name cr
     | _,_,_ -> false_elim ())
  | N.CorruptSigningKey name -> lookup prov name bs;
    (match resolve name (L.map (publish prov) bs),N.lookup name k.credentials with
     | None,None | Some _,Some _ -> () | _,_ -> false_elim ())
  | N.Feed i _ | N.Disconnect i -> (match w.at i with | None | Some _ -> ())
  | N.Drive i n cap -> match w.at i with
    | None -> ()
    | Some cell -> if cell.live && cap <= w.output_left && w.work_left > 0 then (
      let len = min n (B.length cell.pending) in let fuel = min b.per_drive w.work_left in
      let next : N.quantum s cell.side len cap -> N.world s = commit w a i cell len cap fuel in
      let input = B.take len cell.pending in
      let d = k.drive cell.side cell.local w.rng input cap fuel in
      assert (dispatch b (L.map (publish prov) bs) init w a == Run i cell input cap fuel next);
      run_eq prov k w.rng i cell input cap fuel next;
      N.scheduled_drive b k w i cell n cap;
      D.bind_ext d (fun q -> D.Return (next q)) (N.drive_answer w i cell len cap fuel a))

unfold type bounded (n:nat) (c:pos) (q:nat) = p:I.program n c{Q.bounded p q}

// The drive may spend its reserved fuel on signing attempts and one extra
// query on a first-acceptance report. This contract covers every oracle reply.
type drive_program (s:Type0) (n:nat) (c:pos) =
  N.sid -> cell:N.cell s -> first:bool -> N.rng_history -> input:B.bytes -> cap:nat -> fuel:pos ->
    budget:nat -> (N.quantum s cell.side (B.length input) cap -> bounded n c budget) ->
    Tot (bounded n c (budget+fuel+1))

private let widen (#n:nat) (#c:pos) (#q:nat) (p:bounded n c q) (m:nat{q <= m})
  : bounded n c m = Q.monotone p q m; p

let continue_drive (#s:Type0) (#n:nat) (#c:pos) (#a:Type0) (steps:pos) (work:nat) (fuel:pos{fuel <= work})
  (next:(a -> N.world s){forall q. (next q).work_left <= work-fuel})
  (resume:(u:N.world s) -> bounded n c (steps-1+u.work_left)) (q:a)
  : p:bounded n c (steps-1+work-fuel){p == resume (next q)} =
  let u = next q in widen #n #c #(steps-1+u.work_left) (resume u) (steps-1+work-fuel)

let choose (#s:Type0) (#n:nat) (#c:pos) (b:N.limits) (names:list (published c))
  (init:initializers s) (drive:drive_program s n c) (steps:pos) (w:N.world s)
  (resume:(u:N.world s) -> bounded n c (steps-1+u.work_left)) (act:option N.action)
  : bounded n c (steps+w.work_left) =
  match act with
    | None -> O.Ret ()
    | Some act -> match dispatch b names init w act with
      | Next u -> widen #n #c #(steps-1+u.work_left) (resume u) (steps+w.work_left)
      | Leak i k -> O.Call (I.Leak i) (fun sk ->
        let u = k sk in widen #n #c #(steps-1+u.work_left) (resume u) (steps-1+w.work_left))
      | Run i cell input cap fuel k ->
        drive i cell (None? (w.first_keys i)) w.rng input cap fuel (steps-1+w.work_left-fuel)
          (continue_drive steps w.work_left fuel k resume)

let rec online (#s:Type0) (#n:nat) (#c:pos) (b:N.limits) (names:list (published c))
  (init:initializers s) (drive:drive_program s n c) (a:N.strategy) (steps:nat) (w:N.world s)
  : Tot (bounded n c (steps+w.work_left)) (decreases steps) =
  if steps = 0 then O.Ret () else
  let next = choose b names init drive steps w (online b names init drive a (steps-1)) in
  Coins.cost (a w.public_log) next (steps+w.work_left);
  Coins.coins (a w.public_log) next

let unfold_online (#s:Type0) (#n:nat) (#c:pos) (b:N.limits) (names:list (published c))
  (init:initializers s) (drive:drive_program s n c) (a:N.strategy) (steps:pos) (w:N.world s)
  : Lemma (online b names init drive a steps w == Coins.coins (a w.public_log)
    (choose b names init drive steps w (online b names init drive a (steps-1)))) =
  assert (online b names init drive a steps w == (if steps = 0 then O.Ret () else
    Coins.coins (a w.public_log) (choose b names init drive steps w (online b names init drive a (steps-1)))))
    by (FStar.Tactics.trefl ())

let experiment (#s #tape:Type0) (#n:nat) (#c:pos) (b:N.limits) (names:list (published c))
  (init:initializers s) (drive:drive_program s n c) (pub:N.public_setup) (coins:N.law tape)
  (strategy_for:N.public_setup -> tape -> N.adversary) : bounded n c (b.actions+b.work) =
  let start (rho:tape) : bounded n c (b.actions+b.work) =
    online b names init drive (strategy_for pub rho).N.act b.actions (N.initial b) in
  Coins.cost coins start (b.actions+b.work);
  Coins.coins coins start

let experiment_bound (#s #tape:Type0) (#n:nat) (#c:pos) (b:N.limits) (names:list (published c))
  (init:initializers s) (drive:drive_program s n c) (pub:N.public_setup) (coins:N.law tape)
  (strategy_for:N.public_setup -> tape -> N.adversary) (prov:U.provisioning c)
  (input:Prefix.cv_input n{forall t. input t == Prefix.input_spec t})
  (v:V.verifier{forall (i:P.index c). V.realizes (B.length (U.public prov i)) 130 Prefix.signature_limit v})
  : Lemma (let p = experiment b names init drive pub coins strategy_for in
    D.expect coins (fun rho -> D.probability (I.play prov input v
      (online b names init drive (strategy_for pub rho).N.act b.actions (N.initial b)) U.initial) (U.any c)) <=.
    U.sum (U.primitive_cost (U.oracle prov) (U.key prov) input (U.public prov) v (I.compile p)) c) =
  let start (rho:tape) : bounded n c (b.actions+b.work) =
    online b names init drive (strategy_for pub rho).N.act b.actions (N.initial b) in
  let p = experiment b names init drive pub coins strategy_for in
  assert (p == Coins.coins coins start) by (FStar.Tactics.norm [delta_only [`%experiment]; zeta]; FStar.Tactics.smt ());
  let test = D.indicator (U.any #n #c c) in
  Coins.score_with_abort prov input v U.initial test coins start;
  D.expect_ext coins (fun rho -> D.expect (I.play prov input v (start rho) U.initial) test)
    (fun rho -> D.probability (I.play prov input v
      (online b names init drive (strategy_for pub rho).N.act b.actions (N.initial b)) U.initial) (U.any c));
  I.security prov input v p (b.actions+b.work)
