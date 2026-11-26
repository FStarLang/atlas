module Atlas.KeySchedule.ActiveAuditReplay

module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module S = Atlas.KeySchedule.ActiveCredentialScheduler
module C = Atlas.KeySchedule.ActiveCredentialCoupling
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Mon = Atlas.KeySchedule.ActiveOnlineReport
module B = TLS13.Bytes
module L = FStar.List.Tot
module D = SSProve.Distribution
module I = Atlas.KeySchedule.ActiveCredentialProgram
module A = Atlas.KeySchedule.ActivePrefix
module P = Atlas.KeySchedule.ActiveCredentialProjection
module V = Atlas.KeySchedule.ClientSignature
open FStar.Real

let leak (#n:nat) (#c:pos) (names:list (S.published c)) (p:option N.point) (st:U.state n c) =
  match p with
  | None -> st
  | Some point -> (match Mon.slot names point with
    | None -> st | Some j -> U.put st j {(st j) with exposed=true})

let rec audit (#s:Type0) (#n:nat) (#c:pos) (names:list (S.published c)) (mark:C.update s n c)
  (ts:list (Cut.tick s)) : Tot (U.state n c) (decreases ts) =
  match ts with | [] -> U.initial | h::prior ->
    let st = audit names mark prior in
    match h with
    | Cut.Quiet p -> leak names p st
    | Cut.Ran i cell _ _ _ q -> mark i cell (None? (Cut.first i prior)) q st

let pair (#s:Type0) (#n:nat) (#c:pos) (names:list (S.published c)) (mark:C.update s n c)
  (st:T.state s) : N.world s & U.state n c = st.world,audit names mark st.past

private let rec found (#c:pos) (prov:U.provisioning c) (bs:list (Alias.binding prov)) (name:TLS13.Types.hostname)
  : Lemma (match S.resolve name (L.map (S.publish prov) bs) with | None -> True
    | Some x -> exists (b:Alias.binding prov). L.memP b bs /\ x == S.publish prov b) (decreases bs) =
  match bs with | [] -> () | b::tl ->
    if b.name = name then (
      introduce exists (a:Alias.binding prov). L.memP a bs /\ S.publish prov b == S.publish prov a with b and ())
    else found prov tl name

private let quiet_round (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (bs:list (Alias.binding prov))
  (k:N.kernel s{k.credentials == Alias.directory bs}) (b:N.limits) (init:S.initializers s{S.initializes k init})
  (mark:C.update s n c) (w:N.world s) (st:U.state n c) (a:N.action{not (T.enabled b w a)})
  : Lemma (let names = L.map (S.publish prov) bs in let r = S.dispatch b names init w a in
    exists u. N.step b k w a == D.Return u /\
      C.round prov k mark w st r == D.Return (u,leak names (T.disclosure k a) st)) =
  let names = L.map (S.publish prov) bs in
  S.exact prov bs b k init w a;
  (match a with
   | N.CorruptSigningKey name ->
     S.lookup prov name bs; found prov bs name;
     (match S.resolve name names with | None -> () | Some x ->
       eliminate exists (a:Alias.binding prov). L.memP a bs /\ x == S.publish prov a
         with (Mon.routed prov bs a));
     (match N.lookup name k.credentials with | None | Some _ -> ())
   | N.Start r name -> (match r,S.resolve name names with
     | N.Client,None | N.Client,Some _ | N.Server,None | N.Server,Some _ -> ())
   | N.Feed i _ | N.Disconnect i | N.Drive i _ _ -> (match w.at i with | None | Some _ -> ()));
  match S.dispatch b names init w a with
  | S.Next u -> introduce exists x. N.step b k w a == D.Return x /\
      C.round prov k mark w st (S.Next u) == D.Return (x,leak names (T.disclosure k a) st) with u and ()
  | S.Leak i next -> introduce exists x. N.step b k w a == D.Return x /\
      C.round prov k mark w st (S.Leak i next) == D.Return (x,leak names (T.disclosure k a) st)
      with (next (U.key prov i)) and ()
  | S.Run _ _ _ _ _ _ -> false_elim ()

let score (#s:Type0) (#n:nat) (#c:pos) (names:list (S.published c)) (mark:C.update s n c)
  (test:(N.world s & U.state n c) -> Tot real) (x:T.state s) = test (pair names mark x)

let round (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (bs:list (Alias.binding prov))
  (k:N.kernel s{k.credentials == Alias.directory bs}) (b:N.limits) (init:S.initializers s{S.initializes k init})
  (mark:C.update s n c) (st:T.state s) (a:N.action) (test:(N.world s & U.state n c) -> Tot real)
  : Lemma (let names = L.map (S.publish prov) bs in let w = st.world in let u = audit names mark st.past in
    D.expect (T.step b k st a) (score names mark test) ==
    D.expect (C.round prov k mark w u (S.dispatch b names init w a)) test) =
  let names = L.map (S.publish prov) bs in let w = st.world in let u = audit names mark st.past in
  let r = S.dispatch b names init w a in
  if not (T.enabled b w a) then (
    quiet_round prov bs k b init mark w u a;
    let d = T.quiet b k st a in
    eliminate exists world. N.step b k w a == D.Return world /\
      C.round prov k mark w u r == D.Return (world,leak names (T.disclosure k a) u)
    with (
      match d with | D.Return x -> ()
      | D.Abort | D.Choice _ _ | D.Weighted _ _ _ -> false_elim ()))
  else match a with
  | N.Drive i offered cap ->
    let Some cell = w.at i in let n = min offered (B.length cell.pending) in let fuel = min b.per_drive w.work_left in
    let bytes = B.take n cell.pending in let d = k.drive cell.side cell.local w.rng bytes cap fuel in
    let next : N.quantum s cell.side (B.length bytes) cap -> N.world s = S.commit w a i cell n cap fuel in
    let joint = C.commit mark w u i cell #(B.length bytes) #cap next in
    let traced = T.drive_result k st i cell n cap fuel a in
    T.driven_step b k st i offered cap cell;
    assert (r == S.Run i cell bytes cap fuel next);
    C.drive_eq prov k mark w u i cell bytes cap fuel next;
    (match Cut.first i st.past with | Some _ | None -> ());
    assert (None? (w.first_keys i) == None? (Cut.first i st.past));
    let t = score names mark test in
    let one (q:N.quantum s cell.side n cap) : Lemma (D.expect (traced q) t == test (joint q)) =
      let x = T.driven k st i cell n cap fuel a q in
      assert (audit names mark x.past == mark i cell (None? (Cut.first i st.past)) q u) in
    FStar.Classical.forall_intro one;
    D.expect_bind d traced t;
    D.expect_map_as d joint test (fun q -> D.expect (traced q) t);
    assert (T.step b k st a == D.bind d traced);
    D.bind_ext d (fun q -> D.Return (C.commit mark w u i cell next q)) (fun q -> D.Return (joint q));
    assert (C.round prov k mark w u r == D.map joint d);
    assert (D.expect (T.step b k st a) t == D.expect (C.round prov k mark w u r) test)
  | _ -> false_elim ()

let rec interaction (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (bs:list (Alias.binding prov))
  (k:N.kernel s{k.credentials == Alias.directory bs}) (b:N.limits) (init:S.initializers s{S.initializes k init})
  (mark:C.update s n c) (a:N.strategy) (steps:nat) (st:T.state s) (test:(N.world s & U.state n c) -> Tot real)
  : Lemma (let names = L.map (S.publish prov) bs in
    D.expect (T.run b k a steps st) (score names mark test) ==
    D.expect (C.interact prov k b names init mark a steps (pair names mark st)) test) (decreases steps) =
  if steps = 0 then () else (
    let names = L.map (S.publish prov) bs in let w = st.world in let u = audit names mark st.past in
    let next = C.interact prov k b names init mark a (steps-1) in
    let traced = T.run b k a (steps-1) in let t = score names mark test in
    let joint = C.follow prov k b names init mark w u next in
    let old = T.follow b k st traced in let choices = a w.public_log in
    let value p = D.expect (next p) test in
    let one (act:option N.action) : Lemma (D.expect (old act) t == D.expect (joint act) test) =
      match act with
      | None -> ()
      | Some op ->
        let d = T.step b k st op in let e = C.round prov k mark w u (S.dispatch b names init w op) in
        round prov bs k b init mark st op value;
        FStar.Classical.forall_intro (fun x -> interaction prov bs k b init mark a (steps-1) x test);
        D.expect_ext d (fun x -> D.expect (traced x) t) (score names mark value);
        D.expect_ext e value (fun p -> D.expect (next p) test);
        D.expect_bind d traced t;
        D.expect_bind e next test in
    FStar.Classical.forall_intro one;
    D.expect_ext choices (fun act -> D.expect (old act) t) (fun act -> D.expect (joint act) test);
    D.expect_bind choices old t; D.expect_bind choices joint test;
    assert_norm (C.interact prov k b names init mark a steps (pair names mark st) == D.bind choices joint);
    T.unfold_run b k a steps st)

let reported (#s:Type0) (#n:nat) (#c:pos) (names:list (S.published c)) (mark:C.update s n c) (x:T.state s) =
  U.any c (audit names mark x.past)

module Live = Atlas.KeySchedule.ActiveLiveBinding

let security (#s:Type0) (#n:nat) (#c:pos) (guard:Live.binding s) (prov:U.provisioning c) (bs:list (Alias.binding prov))
  (k:N.kernel s{k.credentials == Alias.directory bs /\ Live.preserved guard k}) (b:N.limits)
  (init:S.initializers s{S.initializes k init /\ Live.initialized guard (L.map (S.publish prov) bs) init})
  (input:A.cv_input n{forall t. input t == A.input_spec t})
  (v:V.verifier{forall (j:P.index c). V.realizes (B.length (U.public prov j)) 130 A.signature_limit v})
  (mark:C.update s n c) (drive:S.drive_program s n c{C.guarded_law guard prov k input v mark drive}) (a:N.strategy)
  : Lemma (let names = L.map (S.publish prov) bs in
    let program = S.online b names init drive a b.actions (N.initial b) in
    D.probability (T.experiment b k a) (reported names mark) <=.
    U.sum (U.primitive_cost (U.oracle prov) (U.key prov) input (U.public prov) v (I.compile program)) c) =
  let names = L.map (S.publish prov) bs in let st:T.state s = {past=[];world=N.initial b} in
  let test = D.indicator (fun (p:N.world s & U.state n c) -> U.any c (snd p)) in
  interaction prov bs k b init mark a b.actions st test;
  let program = S.online b names init drive a b.actions (N.initial b) in
  let test_slot = D.indicator (U.any #n #c c) in
  Live.initial guard b;
  C.guarded_simulation guard prov k input v mark drive b names init a b.actions (N.initial b,U.initial) test_slot;
  I.security prov input v program (b.actions+b.work);
  assert (T.experiment b k a == T.run b k a b.actions st);
  assert (pair names mark st == (N.initial b,U.initial));
  let joint = C.interact prov k b names init mark a b.actions (N.initial b,U.initial) in
  D.expect_ext joint test (fun p -> test_slot (snd p));
  assert (D.expect (T.experiment b k a) (score names mark test) == D.expect joint test);
  D.expect_ext (T.experiment b k a) (score names mark test)
    (D.indicator (reported names mark));
  let game = I.play prov input v program U.initial in
  assert (D.expect joint test == D.expect game test_slot);
  D.expect_ext game test_slot (D.indicator (U.any #n #c c));
  assert (D.probability (T.experiment b k a) (reported names mark) == D.probability game (U.any c));
  let cost = U.sum (U.primitive_cost (U.oracle prov) (U.key prov) input (U.public prov) v (I.compile program)) c in
  assert (D.probability game (U.any c) <=. cost);
  D.expect_ext (T.experiment b k a) (D.indicator (reported names mark))
    (D.indicator (reported (L.map (S.publish prov) bs) mark));
  assert (D.probability (T.experiment b k a) (reported names mark) <=. cost)
