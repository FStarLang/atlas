module Atlas.KeySchedule.ActiveRecordIntegrityOracle

module I = Atlas.KeySchedule.ActiveRecordIntegrityGame
module P = Atlas.KeySchedule.ActiveRecordOpening
module O = SSProve.Oracle
module D = SSProve.Distribution
module Q = SSProve.QueryBound
module G = Atlas.KeySchedule.ActiveGhostScore
module N = Atlas.KeySchedule.ActiveHandshake
module Keys = Atlas.KeySchedule.ActiveRecordKeys
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
open FStar.Real

type req = { nonce:C.aead_nonce; aad:I.bounded; msg:I.bounded }
type code = O.code req (fun _ -> B.bytes) (option P.packet)
let entry (r:req) (ct:B.bytes) : P.entry = {packet={nonce=r.nonce;aad=r.aad;ciphertext=ct};inner=r.msg}

let rec reduce (adv:I.strategy) (pos:nat) (seen:I.history) (log:list P.entry) :
  Tot (p:code{Q.bounded p pos}) (decreases pos) =
  let q = adv seen in match q with
  | I.Stop -> O.Ret None
  | I.Seal nonce aad msg ->
    if pos = 0 then O.Ret None else if I.used nonce log then (
      let p = reduce adv (pos-1) ((q,None)::seen) log in Q.monotone p (pos-1) pos; p)
    else let r = {nonce;aad;msg} in
      let cont ct = reduce adv (pos-1) ((q,Some ct)::seen) (entry r ct::log) in
      Q.call r cont (pos-1); O.Call r cont
  | I.Open pkt ->
    let e = P.lookup pkt log in
    if pos = 0 then O.Ret (if None? e then Some pkt else None)
    else let reply = match e with | None -> None | Some v -> Some v.inner in
      let p = reduce adv (pos-1) ((q,reply)::seen) log in Q.monotone p (pos-1) pos; p

type encrypt = req -> Tot B.bytes
type primitive (a:C.aead_alg) (key:C.aead_key a) = f:encrypt{forall r. f r == C.aead_seal a key r.nonce r.aad r.msg}

let concrete (a:C.aead_alg) (key:C.aead_key a) : GTot (primitive a key) =
  let tab = F.tabulate3 12 C.aead_max_len C.aead_max_len
    (fun n ad m -> (C.aead_seal a key (E.to_bytes n) (E.to_bytes ad) (E.to_bytes m) <: B.bytes)) B.empty in
  let f (r:req) = tab (E.from_bytes r.nonce) (E.from_bytes r.aad) (E.from_bytes r.msg) in
  introduce forall (r:req). f r == C.aead_seal a key r.nonce r.aad r.msg with (
    E.bytes_inverse r.nonce; E.bytes_inverse r.aad; E.bytes_inverse r.msg);
  f

let handler (f:encrypt) (r:req) (log:list P.entry) : D.dist (B.bytes & list P.entry) =
  if I.used r.nonce log then D.Abort else let ct = f r in D.Return (ct,entry r ct::log)

let valid (a:C.aead_alg) (key:C.aead_key a) (out:option P.packet & list P.entry) : GTot bool =
  match out with | Some pkt,log -> None? (P.lookup pkt log) && I.wins a key (Some pkt) | _ -> false

let rec exact (a:C.aead_alg) (key:C.aead_key a) (f:primitive a key) (adv:I.strategy) (pos:nat)
  (seen:I.history) (log:list P.entry) :
  Lemma (G.probability (O.run (reduce adv pos seen log) (handler f) log) (valid a key) ==
    G.indicator (I.wins a key) (I.candidate (C.aead_seal a key) adv pos seen log)) (decreases pos) =
  let q = adv seen in match q with
  | I.Stop -> ()
  | I.Seal nonce aad msg ->
    if pos > 0 then (
      if I.used nonce log then exact a key f adv (pos-1) ((q,None)::seen) log
      else let r = {nonce;aad;msg} in let ct = f r in
        let O.Call r' cont = reduce adv pos seen log in
        assert (r' == r /\ cont ct == reduce adv (pos-1) ((q,Some ct)::seen) (entry r ct::log));
        assert (O.run (O.Call r cont) (handler f) log == O.run (cont ct) (handler f) (entry r ct::log));
        exact a key f adv (pos-1) ((q,Some ct)::seen) (entry r ct::log))
  | I.Open pkt ->
    (match P.lookup pkt log with
    | None -> if pos > 0 then exact a key f adv (pos-1) ((q,None)::seen) log
    | Some v -> if pos > 0 then exact a key f adv (pos-1) ((q,Some v.inner)::seen) log)

type adversary (s:Type0) (budget:nat) = s -> C.aead_nonce -> Tot (p:code{Q.bounded p budget})

let score (#s:Type0) (#budget:nat) (a:C.aead_alg) (p:adversary s budget) (x:Keys.material a & s) : GTot real =
  let (key,iv),tape = x in
  G.probability (O.run (p tape iv) (handler (concrete a key)) []) (valid a key)

let int_ctxt (#s:Type0) (a:C.aead_alg) (coins:N.law s) (budget:nat) (eps:real) =
  forall (p:adversary s budget). G.expect (I.draws a coins) (score #s #budget a p) <=. eps

private let rec same (#s:Type0) (d:D.dist s) (l r:s -> GTot real) :
  Lemma (requires forall x. l x == r x) (ensures G.expect d l == G.expect d r) (decreases d) =
  match d with | D.Choice x y | D.Weighted _ x y -> same x l r; same y l r | _ -> ()

let security (#s:Type0) (a:C.aead_alg) (coins:N.law s) (adv:s -> C.aead_nonce -> I.strategy)
  (fuel:nat) (eps:real{int_ctxt a coins fuel eps}) :
  Lemma (G.probability (I.draws a coins) (I.event a adv fuel) <=. of_int fuel *. eps) =
  let d = I.draws a coins in
  let one (i:nat{i < fuel}) : Lemma (G.probability d (fun x -> I.forgery a adv x i) <=. eps) =
    let p (t:s) (iv:C.aead_nonce) : q:code{Q.bounded q fuel} =
      let q = reduce (adv t iv) i [] [] in Q.monotone q i fuel; q in
    eliminate forall (z:adversary s fuel). G.expect (I.draws a coins) (score #s #fuel a z) <=. eps with p;
    let eq (x:Keys.material a & s) : Lemma (score #s #fuel a p x == G.indicator (fun x -> I.forgery a adv x i) x) =
      let (key,iv),tape = x in
      assert (p tape iv == reduce (adv tape iv) i [] []);
      assert (score #s #fuel a p ((key,iv),tape) == G.probability (O.run (p tape iv) (handler (concrete a key)) []) (valid a key))
        by (FStar.Tactics.trefl ());
      exact a key (concrete a key) (adv tape iv) i [] [];
      if I.forgery a adv x i then () else () in
    FStar.Classical.forall_intro eq;
    same d (score #s #fuel a p) (G.indicator (fun x -> I.forgery a adv x i)) in
  introduce forall (i:nat). i < fuel ==> G.probability (I.draws a coins) (fun x -> I.forgery a adv x i) <=. eps
    with (if i < fuel then one i);
  I.security a coins adv fuel eps
