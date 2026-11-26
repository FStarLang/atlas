module Atlas.KeySchedule.ActiveCredentialCoupling

open FStar.Real
module S = Atlas.KeySchedule.ActiveCredentialScheduler
module U = Atlas.KeySchedule.ActiveCredentialUnion
module I = Atlas.KeySchedule.ActiveCredentialProgram
module N = Atlas.KeySchedule.ActiveHandshake
module D = SSProve.Distribution
module A = Atlas.KeySchedule.ActivePrefix
module V = Atlas.KeySchedule.ClientSignature
module Alias = Atlas.KeySchedule.ActiveAliases
module Coins = Atlas.KeySchedule.ActiveRefreshProgram
module B = TLS13.Bytes
module L = FStar.List.Tot
module Live = Atlas.KeySchedule.ActiveLiveBinding

private let normalized (#a:Type0) (d:N.law a) : Lemma (D.mass #a d == 1.0R) = ()

// The extra state is private bookkeeping. It never determines a TLS action,
// reply, resource allowance or quantum distribution.
type update (s:Type0) (n:nat) (c:pos) = N.sid -> cell:N.cell s -> bool ->
  #available:nat -> #cap:nat -> N.quantum s cell.side available cap -> U.state n c -> U.state n c

let commit (#s:Type0) (#n:nat) (#c:pos) (mark:update s n c) (w:N.world s)
  (audit:U.state n c) (i:N.sid) (cell:N.cell s) (#av #cap:nat)
  (next:N.quantum s cell.side av cap -> N.world s) (q:N.quantum s cell.side av cap) =
  next q,mark i cell (None? (w.first_keys i)) q audit

let round (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (k:N.kernel s)
  (mark:update s n c) (w:N.world s) (audit:U.state n c) (r:S.round s c)
  : D.dist (N.world s & U.state n c) =
  match r with
  | S.Next u -> D.Return (u,audit)
  | S.Leak i next -> D.Return (next (U.key prov i),U.put audit i {(audit i) with exposed=true})
  | S.Run i cell bytes cap fuel next ->
    D.map (commit mark w audit i cell next)
      (k.drive cell.side cell.local w.rng bytes cap fuel)

let drive_eq (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (k:N.kernel s)
  (mark:update s n c) (w:N.world s) (audit:U.state n c) (i:N.sid) (cell:N.cell s) (bytes:B.bytes)
  (cap:nat) (fuel:pos) (next:N.quantum s cell.side (B.length bytes) cap -> N.world s) : Lemma
  (let d = k.drive cell.side cell.local w.rng bytes cap fuel in
   let r : S.round s c = S.Run i cell bytes cap fuel next in
   round prov k mark w audit r == D.map (commit mark w audit i cell next) d /\
   S.execute prov k w.rng r == D.map next d) =
  _ by (FStar.Tactics.norm [delta_only [`%round;`%S.execute]; iota; zeta]; FStar.Tactics.smt ())

let support_drive (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (k:N.kernel s)
  (mark:update s n c) (w:N.world s) (audit:U.state n c) (i:N.sid) (cell:N.cell s) (bytes:B.bytes)
  (cap:nat) (fuel:pos) (next:N.quantum s cell.side (B.length bytes) cap -> N.world s)
  (test:(N.world s & U.state n c) -> prop) : Lemma
  (requires D.supported (k.drive cell.side cell.local w.rng bytes cap fuel)
    (fun q -> test (next q,mark i cell (None? (w.first_keys i)) q audit)))
  (ensures D.supported (round prov k mark w audit (S.Run i cell bytes cap fuel next)) test) =
  drive_eq prov k mark w audit i cell bytes cap fuel next;
  let d = k.drive cell.side cell.local w.rng bytes cap fuel in
  let pre q = test (next q,mark i cell (None? (w.first_keys i)) q audit) in
  let post q = test (commit mark w audit i cell next q) in
  FStar.Classical.forall_intro (fun q -> (() <: Lemma (pre q ==> post q)));
  D.supported_mono d pre post;
  D.supported_map (k.drive cell.side cell.local w.rng bytes cap fuel) (commit mark w audit i cell next) test

let one (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (k:N.kernel s)
  (mark:update s n c) (w:N.world s) (audit:U.state n c) (r:S.round s c) (test:N.world s -> Tot real)
  : Lemma (D.expect (round prov k mark w audit r) (fun pair -> test (fst pair)) ==
    D.expect (S.execute prov k w.rng r) test) =
  match r with
  | S.Next _ | S.Leak _ _ -> ()
  | S.Run i cell bytes cap fuel next ->
    let d = k.drive cell.side cell.local w.rng bytes cap fuel in
    drive_eq prov k mark w audit i cell bytes cap fuel next;
    D.expect_map_as d (commit mark w audit i cell next) (fun p -> test (fst p)) (fun x -> test (next x));
    D.expect_map_as d next test (fun x -> test (next x))

let follow (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (k:N.kernel s) (b:N.limits)
  (names:list (S.published c)) (init:S.initializers s) (mark:update s n c)
  (w:N.world s) (audit:U.state n c)
  (next:(N.world s & U.state n c) -> D.dist (N.world s & U.state n c)) (act:option N.action) =
  match act with | None -> D.Return (w,audit)
  | Some a -> D.bind (round prov k mark w audit (S.dispatch b names init w a)) next

let rec interact (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (k:N.kernel s) (b:N.limits)
  (names:list (S.published c)) (init:S.initializers s) (mark:update s n c) (a:N.strategy)
  (steps:nat) (state:N.world s & U.state n c) : Tot (D.dist (N.world s & U.state n c)) (decreases steps) =
  let w,audit = state in
  if steps = 0 then D.Return state else
  D.bind (a w.public_log) (follow prov k b names init mark w audit (interact prov k b names init mark a (steps-1)))

private let follow_eq (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (bs:list (Alias.binding prov))
  (k:N.kernel s{k.credentials == Alias.directory bs}) (b:N.limits) (init:S.initializers s{S.initializes k init})
  (mark:update s n c) (w:N.world s) (audit:U.state n c)
  (next:(N.world s & U.state n c) -> D.dist (N.world s & U.state n c)) (orig:N.world s -> N.law (N.world s))
  (test:N.world s -> Tot real) (act:option N.action)
  : Lemma (requires forall u. D.expect (next u) (fun p -> test (fst p)) == D.expect (orig (fst u)) test)
    (ensures D.expect (follow prov k b (L.map (S.publish prov) bs) init mark w audit next act) (fun p -> test (fst p)) ==
      D.expect (N.follow b k w orig act) test) =
  match act with
  | None -> ()
  | Some a ->
    let r = S.dispatch b (L.map (S.publish prov) bs) init w a in
    let joint = round prov k mark w audit r in let tls = N.step b k w a in
    let t p = test (fst p) in
    D.expect_bind joint next t; D.expect_bind tls orig test;
    D.expect_ext joint (fun u -> D.expect (next u) t) (fun u -> D.expect (orig (fst u)) test);
    one prov k mark w audit r (fun u -> D.expect (orig u) test);
    S.exact prov bs b k init w a

let rec marginal (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (bs:list (Alias.binding prov))
  (k:N.kernel s{k.credentials == Alias.directory bs}) (b:N.limits) (init:S.initializers s{S.initializes k init})
  (mark:update s n c) (a:N.strategy) (steps:nat) (state:N.world s & U.state n c) (test:N.world s -> Tot real)
  : Lemma (D.expect (interact prov k b (L.map (S.publish prov) bs) init mark a steps state) (fun p -> test (fst p)) ==
    D.expect (N.interact b k a steps (fst state)) test) (decreases steps) =
  let w,audit = state in
  if steps = 0 then () else (
    let names = L.map (S.publish prov) bs in
    let next = interact prov k b names init mark a (steps-1) in let orig = N.interact b k a (steps-1) in
    let choices : N.law (option N.action) = a w.public_log in
    let run = follow prov k b names init mark w audit next in let old = N.follow b k w orig in
    let t p = test (fst p) in
    assert_norm (interact prov k b names init mark a steps state == D.bind choices run);
    N.scheduled_round b k a steps w;
    FStar.Classical.forall_intro (fun u -> marginal prov bs k b init mark a (steps-1) u test);
    FStar.Classical.forall_intro (follow_eq prov bs k b init mark w audit next orig test);
    D.expect_bind choices run t; D.expect_bind choices old test;
    D.expect_ext choices (fun act -> D.expect (run act) t) (fun act -> D.expect (old act) test))

unfold let local_law (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (k:N.kernel s)
  (input:A.cv_input n) (v:V.verifier) (mark:update s n c) (drive:S.drive_program s n c) =
  forall i (cell:N.cell s) first hist bytes cap (fuel:pos) budget
    (resume:N.quantum s cell.side (B.length bytes) cap -> S.bounded n c budget) (st:U.state n c) test.
    D.expect (I.play prov input v (drive i cell first hist bytes cap fuel budget resume) st) test ==
    D.expect (k.drive cell.side cell.local hist bytes cap fuel)
      (fun q -> D.expect (I.play prov input v (resume q) (mark i cell first q st)) test)

unfold let guarded_law (#s:Type0) (#n:nat) (#c:pos) (guard:Live.binding s) (prov:U.provisioning c) (k:N.kernel s)
  (input:A.cv_input n) (v:V.verifier) (mark:update s n c) (drive:S.drive_program s n c) =
  forall i (cell:N.cell s) first hist bytes cap (fuel:pos) budget
    (resume:N.quantum s cell.side (B.length bytes) cap -> S.bounded n c budget) (st:U.state n c) test.
    guard cell.side cell.intended cell.local ==>
    D.expect (I.play prov input v (drive i cell first hist bytes cap fuel budget resume) st) test ==
    D.expect (k.drive cell.side cell.local hist bytes cap fuel)
      (fun q -> D.expect (I.play prov input v (resume q) (mark i cell first q st)) test)

private let resume_score (#s:Type0) (#n:nat) (#c:pos) (guard:Live.binding s)
  (prov:U.provisioning c) (k:N.kernel s{Live.preserved guard k})
  (input:A.cv_input n) (v:V.verifier) (mark:update s n c)
  (drive:S.drive_program s n c{guarded_law guard prov k input v mark drive})
  (b:N.limits) (names:list (S.published c)) (init:S.initializers s{Live.initialized guard names init}) (steps:pos)
  (w:N.world s{Live.live guard w})
  (resume:(u:N.world s) -> S.bounded n c (steps-1+u.work_left)) (audit:U.state n c) (test:U.state n c -> Tot real)
  (a:N.action) : Lemma (
    D.expect (I.play prov input v (S.choose b names init drive steps w resume (Some a)) audit) test ==
    D.expect (round prov k mark w audit (S.dispatch b names init w a))
      (fun pair -> D.expect (I.play prov input v (resume (fst pair)) (snd pair)) test)) =
  let r = S.dispatch b names init w a in
  let reward (pair:N.world s & U.state n c) = D.expect (I.play prov input v (resume (fst pair)) (snd pair)) test in
  match r with
  | S.Next u -> ()
  | S.Leak i next -> ()
  | S.Run i cell bytes cap fuel next ->
    Live.dispatch guard k b names init w a;
    let first = None? (w.first_keys i) in
    let budget = steps-1+w.work_left-fuel in
    let go = S.continue_drive steps w.work_left fuel next resume in
    eliminate forall j (x:N.cell s) fresh hist bs cap (f:pos) cost
        (cont:N.quantum s x.side (B.length bs) cap -> S.bounded n c cost) (st:U.state n c) t.
      guard x.side x.intended x.local ==>
      D.expect (I.play prov input v (drive j x fresh hist bs cap f cost cont) st) t ==
      D.expect (k.drive x.side x.local hist bs cap f)
        (fun q -> D.expect (I.play prov input v (cont q) (mark j x fresh q st)) t)
      with i cell first w.rng bytes cap fuel budget go audit test;
    drive_eq prov k mark w audit i cell bytes cap fuel next;
    D.expect_map_as (k.drive cell.side cell.local w.rng bytes cap fuel) (commit mark w audit i cell next) reward
      (fun q -> D.expect (I.play prov input v (go q) (mark i cell first q audit)) test)

private let choose_score (#s:Type0) (#n:nat) (#c:pos) (guard:Live.binding s)
  (prov:U.provisioning c) (k:N.kernel s{Live.preserved guard k})
  (input:A.cv_input n) (v:V.verifier) (mark:update s n c)
  (drive:S.drive_program s n c{guarded_law guard prov k input v mark drive})
  (b:N.limits) (names:list (S.published c)) (init:S.initializers s{Live.initialized guard names init}) (steps:pos)
  (w:N.world s{Live.live guard w})
  (resume:(u:N.world s) -> S.bounded n c (steps-1+u.work_left))
  (next:(N.world s & U.state n c) -> D.dist (N.world s & U.state n c))
  (audit:U.state n c) (test:U.state n c -> Tot real) (act:option N.action)
  : Lemma (requires forall u. Live.live guard (fst u) ==> D.expect (I.play prov input v (resume (fst u)) (snd u)) test ==
      D.expect (next u) (fun p -> test (snd p)))
    (ensures D.expect (I.play prov input v (S.choose b names init drive steps w resume act) audit) test ==
      D.expect (follow prov k b names init mark w audit next act) (fun p -> test (snd p))) =
  match act with | None -> () | Some a ->
    resume_score guard prov k input v mark drive b names init steps w resume audit test a;
    let r = S.dispatch b names init w a in
    let d = round prov k mark w audit r in
    let t (p:N.world s & U.state n c) = test (snd p) in
    let safe (p:N.world s & U.state n c) = Live.live guard (fst p) in
    Live.dispatch guard k b names init w a;
    (match r with | S.Next _ | S.Leak _ _ -> ()
     | S.Run i cell bytes cap fuel next ->
       let draws = k.drive cell.side cell.local w.rng bytes cap fuel in
       let post q = safe (next q,mark i cell (None? (w.first_keys i)) q audit) in
       D.supported_mono draws (Live.after guard next) post;
       support_drive prov k mark w audit i cell bytes cap fuel next safe);
    assert (D.supported d safe);
    D.expect_bind d next t;
    D.supported_mono d safe (fun u -> D.expect (I.play prov input v (resume (fst u)) (snd u)) test == D.expect (next u) t);
    D.expect_supported_ext d (fun u -> D.expect (I.play prov input v (resume (fst u)) (snd u)) test)
      (fun u -> D.expect (next u) t)

let rec guarded_simulation (#s:Type0) (#n:nat) (#c:pos) (guard:Live.binding s)
  (prov:U.provisioning c) (k:N.kernel s{Live.preserved guard k})
  (input:A.cv_input n) (v:V.verifier) (mark:update s n c)
  (drive:S.drive_program s n c{guarded_law guard prov k input v mark drive})
  (b:N.limits) (names:list (S.published c)) (init:S.initializers s{Live.initialized guard names init}) (a:N.strategy)
  (steps:nat) (state:N.world s & U.state n c) (test:U.state n c -> Tot real)
  : Lemma (Live.live guard (fst state) ==> D.expect (I.play prov input v (S.online b names init drive a steps (fst state)) (snd state)) test ==
    D.expect (interact prov k b names init mark a steps state) (fun p -> test (snd p))) (decreases steps) =
  let w,audit = state in
  if steps = 0 || not (Live.live guard w) then () else (
    let resume = S.online b names init drive a (steps-1) in
    let next = interact prov k b names init mark a (steps-1) in
    let choose = S.choose b names init drive steps w resume in
    let run = follow prov k b names init mark w audit next in
    let choices : N.law (option N.action) = a w.public_log in
    let t p = test (snd p) in
    assert_norm (interact prov k b names init mark a steps state == D.bind choices run);
    S.unfold_online b names init drive a steps w;
    FStar.Classical.forall_intro (fun u -> guarded_simulation guard prov k input v mark drive b names init a (steps-1) u test);
    FStar.Classical.forall_intro (choose_score guard prov k input v mark drive b names init steps w resume next audit test);
    Coins.score_with_abort prov input v audit test choices choose;
    normalized choices;
    assert (S.online b names init drive a steps w == Coins.coins choices choose);
    D.expect_bind choices run t;
    D.expect_ext choices (fun act -> D.expect (I.play prov input v (choose act) audit) test)
      (fun act -> D.expect (run act) t);
    D.expect_ext (D.bind choices run) t (fun p -> test (snd p)))

let simulation (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (k:N.kernel s)
  (input:A.cv_input n) (v:V.verifier) (mark:update s n c) (drive:S.drive_program s n c{local_law prov k input v mark drive})
  (b:N.limits) (names:list (S.published c)) (init:S.initializers s) (a:N.strategy)
  (steps:nat) (state:N.world s & U.state n c) (test:U.state n c -> Tot real)
  : Lemma (D.expect (I.play prov input v (S.online b names init drive a steps (fst state)) (snd state)) test ==
    D.expect (interact prov k b names init mark a steps state) (fun p -> test (snd p))) =
  let guard : Live.binding s = fun _ _ _ -> True in
  introduce forall (cell:N.cell s) hist bytes cap (fuel:pos). guard cell.side cell.intended cell.local ==>
    D.supported (k.drive cell.side cell.local hist bytes cap fuel) (Live.continues guard cell)
    with (D.supported_all (k.drive cell.side cell.local hist bytes cap fuel) (Live.continues guard cell));
  guarded_simulation guard prov k input v mark drive b names init a steps state test

let security (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (bs:list (Alias.binding prov))
  (k:N.kernel s{k.credentials == Alias.directory bs}) (b:N.limits) (init:S.initializers s{S.initializes k init})
  (input:A.cv_input n{forall t. input t == A.input_spec t})
  (v:V.verifier{forall (i:Atlas.KeySchedule.ActiveCredentialProjection.index c).
    V.realizes (B.length (U.public prov i)) 130 A.signature_limit v})
  (mark:update s n c) (drive:S.drive_program s n c{local_law prov k input v mark drive}) (a:N.strategy)
  : Lemma (let names = L.map (S.publish prov) bs in
    let joint = interact prov k b names init mark a b.actions (N.initial b,U.initial) in
    let program = S.online b names init drive a b.actions (N.initial b) in
    N.auth_probability b k a == D.probability joint (fun p -> (fst p).N.bad) /\
    D.probability joint (fun p -> U.any c (snd p)) <=.
    U.sum (U.primitive_cost (U.oracle prov) (U.key prov) input (U.public prov) v (I.compile program)) c) =
  let names = L.map (S.publish prov) bs in
  let start : N.world s & U.state n c = N.initial b,U.initial in
  let joint = interact prov k b names init mark a b.actions start in
  let bad (w:N.world s) = w.bad in
  marginal prov bs k b init mark a b.actions start (D.indicator bad);
  simulation prov k input v mark drive b names init a b.actions start (D.indicator (U.any #n #c c));
  D.expect_ext joint (fun p -> D.indicator bad (fst p)) (D.indicator (fun p -> (fst p).N.bad));
  D.expect_ext joint (fun p -> D.indicator (U.any c) (snd p)) (D.indicator (fun p -> U.any c (snd p)));
  D.expect_ext (N.real b k a) (D.indicator bad) (D.indicator (fun (w:N.world s) -> w.bad));
  assert (N.auth_probability b k a == D.probability joint (fun p -> (fst p).N.bad));
  I.security prov input v (S.online b names init drive a b.actions (N.initial b)) (b.actions+b.work)
