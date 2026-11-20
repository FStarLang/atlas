module Atlas.KeySchedule.ActiveHandshake

open FStar.Real
module D = SSProve.Distribution
module L = FStar.List.Tot
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module T = TLS13.Types

type role = | Client | Server
type status = | Running | Success | Failure
type sid = nat
type point = B.bytes_of_len 64
type credential = {
  scalar:C.p256_private;
  verification_point:p:point{C.p256_public_from_private scalar == B.append (B.singleton 4uy) p};
  identity:b:B.bytes{C.certificate_raw_public_key b == Some (TLS13.Crypto.RawKey.RawP256 verification_point)}
}
type directory = list (T.hostname & credential)
let rec lookup (name:T.hostname) (d:directory) : Tot (option credential) (decreases d) =
  match d with
  | [] -> None
  | (n,c)::tl -> if name = n then Some c else lookup name tl
type action =
  | Start : role -> T.hostname -> action
  | CorruptSigningKey : T.hostname -> action
  | Feed : sid -> B.bytes -> action
  | Drive : sid -> read_cap:nat -> write_cap:nat -> action
  | Disconnect : sid -> action
type reply = | Started : sid -> reply | Ok | Output : B.bytes -> status -> reply | Refused
           | Disclosed : C.p256_private -> reply
type history = list (action & reply) // most recent first
type law (a:Type0) = d:D.dist a{D.mass d == 1.0R}

private let bind (#a #b:Type0) (d:law a) (k:a -> law b) : law b =
  D.expect_bind d k (fun _ -> 1.0R);
  D.expect_ext d (fun x -> D.mass (k x)) (fun _ -> 1.0R);
  D.bind d k

type app_keys = { client_app:C.secret; server_app:C.secret }
type agreement = {
  leaf_point:B.bytes_of_len 64;
  suite:T.cipher_suite;
  client_share:C.x25519_public;
  server_share:C.x25519_public;
  through_finished:B.bytes;
  client_hs:C.secret;
  server_hs:C.secret;
  app:app_keys
}
type milestone : role -> Type =
  | VerifiedServerFinished : agreement -> milestone Client
  | VerifiedOutsideProfile : app_keys -> milestone Client
  | ProducedServerFinished : agreement -> milestone Server
  | VerifiedClientFinished : milestone Server
type audit = list (sid & role & agreement)

let rec found (r:role) (v:agreement) (events:audit) : Tot bool (decreases events) =
  match events with
  | [] -> false
  | (_,r',v')::rest -> (r = r' && v = v') || found r v rest

type signing_attempt = { transcript:B.bytes; result:option B.bytes }
type rng_history = list (nat & bool)
type cell (s:Type0) = { side:role; intended:p:option point{side = Server ==> Some? p};
  local:s; pending:B.bytes; live:bool }
noeq type world (s:Type0) = {
  next:sid;
  at:sid -> option (cell s);
  input_left:nat;
  output_left:nat;
  work_left:nat;
  public_log:history;
  rng:rng_history;
  signatures:list (sid & point & signing_attempt);
  events:audit;
  first_keys:sid -> option app_keys;
  exposed:list point;
  eligible:list sid;
  server_accepts:list sid;
  bad:bool
}

noeq type quantum (s:Type0) (r:role) (available budget:nat) = {
  local':s;
  consumed:n:nat{n <= available};
  emitted:b:B.bytes{B.length b <= budget};
  outcome:status;
  draws:rng_history;
  attempts:xs:list signing_attempt{r = Client ==> xs == []};
  milestones:list (milestone r)
}
noeq type kernel (s:Type0) = {
  credentials:directory;
  init_client:T.hostname -> s;
  init_server:T.hostname -> credential -> s;
  drive:r:role -> s -> rng_history -> input:B.bytes -> cap:nat -> work_cap:nat -> law (quantum s r (B.length input) cap)
}
type limits = { sessions:nat; actions:nat; ingress:nat; egress:nat; work:nat; per_drive:pos }

let initial (#s:Type0) (b:limits) : world s = {
  next=0; at=(fun _ -> None); input_left=b.ingress; output_left=b.egress;
  work_left=b.work; public_log=[]; rng=[]; signatures=[]; events=[]; first_keys=(fun _ -> None);
  exposed=[]; eligible=[]; server_accepts=[]; bad=false
}

let put (#s:Type0) (w:world s) (i:sid) (c:cell s) : world s =
  {w with at=(fun j -> if j = i then Some c else w.at j)}

let record (#s:Type0) (w:world s) (i:sid) (intended:option point)
  (#r:role) (e:option (milestone r)) : world s =
  let accept keys events matched =
    if Some? (w.first_keys i) then w else
    let fresh = match intended with
      | None -> false | Some p -> not (L.mem p w.exposed) in
    {w with events=events; first_keys=(fun j -> if j = i then Some keys else w.first_keys j);
      eligible=(if fresh then i::w.eligible else w.eligible); bad=w.bad || (fresh && not matched)} in
  match e with
  | Some (ProducedServerFinished v) -> {w with events=(i,Server,v)::w.events}
  | Some (VerifiedServerFinished v) ->
    accept v.app ((i,Client,v)::w.events) (intended = Some v.leaf_point && found Server v w.events)
  | Some (VerifiedOutsideProfile keys) -> accept keys w.events false
  | Some VerifiedClientFinished -> {w with server_accepts=i::w.server_accepts}
  | None -> w

let rec record_many (#s:Type0) (w:world s) (i:sid) (intended:option point)
  (#r:role) (es:list (milestone r)) : Tot (world s) (decreases es) =
  match es with
  | [] -> w
  | e::tl -> record_many (record w i intended (Some e)) i intended tl

let finish_drive (#s:Type0) (w:world s) (i:sid) (c:cell s)
  (n:nat{n <= B.length c.pending}) (cap:nat{cap <= w.output_left}) (fuel:nat{fuel <= w.work_left})
  (q:quantum s c.side n cap) : world s =
  let c' = {c with local=q.local'; live=(q.outcome = Running); pending=B.drop q.consumed c.pending} in
  let signatures = match c.side,c.intended with
    | Server,Some p -> L.append w.signatures (L.map (fun x -> i,p,x) q.attempts)
    | _ -> w.signatures in
  put (record_many {w with output_left=w.output_left-cap; work_left=w.work_left-fuel;
    signatures=signatures; rng=L.append w.rng q.draws} i c.intended q.milestones) i c'

let step (#s:Type0) (b:limits) (k:kernel s) (w:world s) (a:action) : law (world s) =
  let log (w:world s) (o:reply) = {w with public_log=(a,o)::w.public_log} in
  let reject = D.Return (log w Refused) in
  match a with
  | Start r name ->
    if w.next >= b.sessions then reject else
    let start (intended:option point{r = Server ==> Some? intended}) local =
      let c = {side=r; intended=intended; local=local; pending=B.empty; live=true} in
      D.Return (log (put {w with next=w.next+1} w.next c) (Started w.next)) in
    (match r,lookup name k.credentials with
     | Client, None -> start None (k.init_client name)
     | Client, Some cred -> start (Some cred.verification_point) (k.init_client name)
     | Server, None -> reject
     | Server, Some cred -> start (Some cred.verification_point) (k.init_server name cred))
  | CorruptSigningKey name -> (match lookup name k.credentials with
    | None -> reject
    | Some cred ->
      D.Return (log {w with exposed=cred.verification_point::w.exposed} (Disclosed cred.scalar)))
  | Feed i bytes -> (match w.at i with
    | Some c -> if c.live && B.length bytes <= w.input_left then
      D.Return (log (put {w with input_left=w.input_left - B.length bytes} i
        {c with pending=B.append c.pending bytes}) Ok)
      else reject
    | _ -> reject)
  | Disconnect i -> (match w.at i with
    | Some c -> if c.live then D.Return (log (put w i {c with live=false}) Ok) else reject
    | _ -> reject)
  | Drive i n cap -> (match w.at i with
    | Some c -> if c.live && cap <= w.output_left && w.work_left > 0 then
      let n = min n (B.length c.pending) in
      let input = B.take n c.pending in
      let fuel = min b.per_drive w.work_left in
      let finish (q:quantum s c.side (B.length input) cap) =
        log (finish_drive w i c n cap fuel q) (Output q.emitted q.outcome) in
      bind (k.drive c.side c.local w.rng input cap fuel) (fun q -> D.Return (finish q))
      else reject
    | _ -> reject)

type strategy = history -> law (option action)

let rec interact (#s:Type0) (b:limits) (k:kernel s) (a:strategy) (fuel:nat) (w:world s)
  : Tot (law (world s)) (decreases fuel) =
  if fuel = 0 then D.Return w else
  bind (a w.public_log) (fun choice -> match choice with
    | None -> D.Return w
    | Some act -> bind (step b k w act) (interact b k a (fuel-1)))

let real (#s:Type0) (b:limits) (k:kernel s) (a:strategy) =
  interact b k a b.actions (initial b)

let auth_probability (#s:Type0) (b:limits) (k:kernel s) (a:strategy) =
  D.probability (real b k a) (fun w -> w.bad)

let challenge (#s:Type0) (b:limits) (k:kernel s) (a:strategy)
  (choose:history -> law sid) (test:history -> sid -> option app_keys -> law bool)
  (ideal:bool) : law bool =
  Atlas.KeySchedule.Entropy.normalized 32;
  bind (real b k a) (fun w ->
    bind (choose w.public_log) (fun i ->
      match (if L.mem i w.eligible then w.first_keys i else None) with
      | Some keys -> if ideal then bind (Atlas.KeySchedule.Entropy.sample 32)
          (fun c -> bind (Atlas.KeySchedule.Entropy.sample 32)
            (fun s -> test w.public_log i (Some {client_app=c; server_app=s})))
        else test w.public_log i (Some keys)
      | None -> test w.public_log i None))

type public_setup = {
  trust_anchors:B.bytes;
  validation_time:nat;
  certificates:list (T.hostname & B.bytes)
}
let public_directory (d:directory) : list (T.hostname & B.bytes) =
  L.map (fun (n,c) -> n,c.identity) d

type setup (s:Type0) =
  pub:public_setup & k:kernel s{pub.certificates == public_directory k.credentials}
noeq type adversary = {
  act:strategy;
  nominate:history -> law sid;
  distinguish:history -> sid -> option app_keys -> law bool
}
type game = | Authentication | App0Real | App0Random

// Draw private setup ONCE, share its kernel across sessions; draw attacker
// coins independently. Only the public projection is passed to the strategy.
let experiments (#s #tape:Type0) (b:limits) (setup_law:law (setup s))
  (coins:law tape) (strategy_for:public_setup -> tape -> adversary) (g:game) : law bool =
  bind setup_law (fun (|pub,k|) -> bind coins (fun rho ->
    let a = strategy_for pub rho in
    match g with
    | Authentication -> bind (real b k a.act) (fun w -> D.Return w.bad)
    | App0Real | App0Random -> challenge b k a.act a.nominate a.distinguish (g = App0Random)))

// Security definition, not an axiom or a theorem about an arbitrary kernel.
let meets_budget (#s #tape:Type0) (b:limits) (setup_law:law (setup s))
  (coins:law tape) (a:public_setup -> tape -> adversary) (eps_auth eps_app0:FStar.Real.real) : prop =
  let win mode = D.probability (experiments b setup_law coins a mode) (fun x -> x) in
  win Authentication <=. eps_auth /\ SSProve.Game.gap_le (win App0Real) (win App0Random) eps_app0
