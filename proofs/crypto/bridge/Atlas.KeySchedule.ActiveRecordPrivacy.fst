module Atlas.KeySchedule.ActiveRecordPrivacy

open FStar.Real
module I = Atlas.KeySchedule.ActiveRecordIntegrityGame
module S = Atlas.KeySchedule.ActiveRecordIntegrityOracle
module P = Atlas.KeySchedule.ActiveRecordOpening
module Keys = Atlas.KeySchedule.ActiveRecordKeys
module G = Atlas.KeySchedule.ActiveGhostScore
module N = Atlas.KeySchedule.ActiveHandshake
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module D = SSProve.Distribution
module Game = SSProve.Game

type code = O.code S.req (fun _ -> B.bytes) bool
type decide = I.history -> Tot bool

// An accepted replay delivers the original inner plaintext even if the
// ciphertext in the ideal world encrypts only its length.
let rec reduce (act:I.strategy) (finish:decide) (fuel:nat) (h:I.history) (log:list P.entry) :
  Tot (p:code{Q.bounded p fuel}) (decreases fuel) =
  if fuel = 0 then O.Ret (finish h) else
  let q = act h in match q with
  | I.Stop -> O.Ret (finish h)
  | I.Open pkt ->
    let reply = match P.lookup pkt log with | None -> None | Some e -> Some e.inner in
    let p = reduce act finish (fuel-1) ((q,reply)::h) log in Q.monotone p (fuel-1) fuel; p
  | I.Seal nonce aad msg ->
    if I.used nonce log then (
      let p = reduce act finish (fuel-1) ((q,None)::h) log in Q.monotone p (fuel-1) fuel; p)
    else let r:S.req = {nonce;aad;msg} in
      let more ct = reduce act finish (fuel-1) ((q,Some ct)::h) (S.entry r ct::log) in
      Q.call r more (fuel-1); O.Call r more

let masked (r:S.req) : S.req = {r with msg=B.zeros (B.length r.msg)}
let encrypt (f:S.encrypt) (dummy:bool) (r:S.req) = f (if dummy then masked r else r)
let hit (v:bool & list P.entry) = fst v

let rec native (a:C.aead_alg) (key:C.aead_key a) (act:I.strategy) (finish:decide) (fuel:nat)
  (h:I.history) (log:list P.entry) : GTot bool (decreases fuel) =
  if fuel = 0 then finish h else let q = act h in match q with
  | I.Stop -> finish h
  | I.Open pkt -> native a key act finish (fuel-1) ((q,I.decrypt a key pkt)::h) log
  | I.Seal nonce aad msg ->
    let reply,next = I.sealed (C.aead_seal a key) nonce aad msg log in
    native a key act finish (fuel-1) ((q,reply)::h) next

let rec identical (a:C.aead_alg) (key:C.aead_key a) (f:S.primitive a key) (act:I.strategy) (finish:decide)
  (fuel:nat) (h:I.history) (log:list P.entry{forall e. FStar.List.Tot.mem e log ==> P.authentic a key e}) :
  Lemma (requires not (I.fresh a key act fuel h log))
    (ensures G.probability (O.run (reduce act finish fuel h log) (S.handler f) log) hit ==
      G.indicator (fun _ -> native a key act finish fuel h log) ()) (decreases fuel) =
  if fuel > 0 then let q = act h in match q with
  | I.Stop -> ()
  | I.Open pkt ->
    (match P.lookup pkt log with
     | None -> identical a key f act finish (fuel-1) ((q,None)::h) log
     | Some e -> P.found pkt log; C.lemma_aead_open_seal a key pkt.nonce pkt.aad e.inner;
       identical a key f act finish (fuel-1) ((q,Some e.inner)::h) log)
  | I.Seal nonce aad msg ->
    if I.used nonce log then identical a key f act finish (fuel-1) ((q,None)::h) log
    else let r:S.req = {nonce;aad;msg} in let ct = f r in
      let O.Call req k = reduce act finish fuel h log in
      assert (req == r /\ k ct == reduce act finish (fuel-1) ((q,Some ct)::h) (S.entry r ct::log));
      assert (O.run (O.Call req k) (S.handler f) log == O.run (k ct) (S.handler f) (S.entry r ct::log));
      identical a key f act finish (fuel-1) ((q,Some ct)::h) (S.entry r ct::log)

type adversary (t:Type0) (fuel:nat) = t -> C.aead_nonce -> Tot (p:code{Q.bounded p fuel})
let score (#t:Type0) (#fuel:nat) (a:C.aead_alg) (p:adversary t fuel) (dummy:bool) (x:Keys.material a & t) =
  let (key,iv),tape = x in
  G.probability (O.run (p tape iv) (S.handler (encrypt (S.concrete a key) dummy)) []) hit

let privacy (#t:Type0) (a:C.aead_alg) (coins:N.law t) (fuel:nat) (eps:real) =
  forall (p:adversary t fuel). Game.gap_le (G.expect (I.draws a coins) (score #t #fuel a p false))
    (G.expect (I.draws a coins) (score #t #fuel a p true)) eps

let program (#t:Type0) (act:t -> C.aead_nonce -> I.strategy) (finish:t -> C.aead_nonce -> decide) (fuel:nat) : adversary t fuel =
  fun tape iv -> reduce (act tape iv) (finish tape iv) fuel [] []
let real_bit (#t:Type0) (a:C.aead_alg) (act:t -> C.aead_nonce -> I.strategy) (finish:t -> C.aead_nonce -> decide)
  (fuel:nat) (x:Keys.material a & t) =
  let (key,iv),tape = x in native a key (act tape iv) (finish tape iv) fuel [] []

private let rec until_bad (#t:Type0) (d:D.dist t) (l r:t -> GTot real) (bad:t -> GTot bool) :
  Lemma (requires forall x. Game.gap_le (l x) (r x) (G.indicator bad x))
    (ensures Game.gap_le (G.expect d l) (G.expect d r) (G.probability d bad)) (decreases d) =
  match d with | D.Abort | D.Return _ -> ()
  | D.Choice x y | D.Weighted _ x y -> until_bad x l r bad; until_bad y l r bad

let security (#t:Type0) (a:C.aead_alg) (coins:N.law t) (act:t -> C.aead_nonce -> I.strategy)
  (finish:t -> C.aead_nonce -> decide) (fuel:nat) (auth:real{S.int_ctxt a coins fuel auth}) (priv:real{privacy a coins fuel priv}) :
  Lemma (let p = program act finish fuel in let d = I.draws a coins in
    Game.gap_le (G.probability d (real_bit a act finish fuel)) (G.expect d (score #t #fuel a p true)) (of_int fuel *. auth +. priv)) =
  let p = program act finish fuel in let d = I.draws a coins in
  let l = G.indicator (real_bit a act finish fuel) in let r = score #t #fuel a p false in let bad = I.event a act fuel in
  let one (x:Keys.material a & t) : Lemma (Game.gap_le (l x) (r x) (G.indicator bad x)) =
    let (key,iv),tape = x in let f = S.concrete a key in
    let code = reduce (act tape iv) (finish tape iv) fuel [] [] in
    let run = O.run code (S.handler (encrypt f false)) [] in
    assert (r x == G.probability run hit);
    D.supported_all run (fun z -> G.indicator hit z == D.indicator hit z);
    G.agrees run (G.indicator hit) (D.indicator hit);
    D.probability_bounds run hit;
    if not (bad x) then identical a key (encrypt f false) (act tape iv) (finish tape iv) fuel [] [] in
  FStar.Classical.forall_intro one;
  until_bad d (G.indicator (real_bit a act finish fuel)) (score #t #fuel a p false) (I.event a act fuel);
  S.security a coins act fuel auth;
  eliminate forall (q:adversary t fuel). Game.gap_le (G.expect (I.draws a coins) (score #t #fuel a q false))
    (G.expect (I.draws a coins) (score #t #fuel a q true)) priv with p;
  Game.triangle (G.probability d (real_bit a act finish fuel)) (G.expect d (score #t #fuel a p false))
    (G.expect d (score #t #fuel a p true)) (of_int fuel *. auth) priv
