module Atlas.KeySchedule.ActiveRecordIntegrityGame

open FStar.Real
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module O = Atlas.KeySchedule.ActiveRecordOpening
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution

type bounded = b:B.bytes{B.length b <= C.aead_max_len}
type query = | Stop | Seal : C.aead_nonce -> bounded -> bounded -> query | Open : O.packet -> query
type history = list (query & option B.bytes)
type strategy = history -> Tot query
type sealer = C.aead_nonce -> bounded -> bounded -> GTot B.bytes

let rec used (nonce:C.aead_nonce) (log:list O.entry) : Tot bool (decreases log) =
  match log with | [] -> false | hd::tl -> hd.packet.nonce = nonce || used nonce tl

let sealed (f:sealer) (nonce:C.aead_nonce) (aad msg:bounded) (log:list O.entry) :
  GTot (option B.bytes & list O.entry) =
  if used nonce log then None,log else
  let ct = f nonce aad msg in Some ct,{O.packet={nonce;aad;ciphertext=ct};inner=msg}::log

// The reduction only has a sealing oracle. Before its chosen position it
// answers exact replays from its own log and rejects all other opens.
let rec candidate (f:sealer) (adv:strategy) (pos:nat) (seen:history) (log:list O.entry) :
  GTot (option O.packet) (decreases pos) =
  let q = adv seen in match q with
  | Stop -> None
  | Seal nonce aad msg -> if pos = 0 then None else
    let reply,log = sealed f nonce aad msg log in candidate f adv (pos-1) ((q,reply)::seen) log
  | Open p -> match O.lookup p log with
    | Some e -> if pos = 0 then None else candidate f adv (pos-1) ((q,Some e.inner)::seen) log
    | None -> if pos = 0 then Some p else candidate f adv (pos-1) ((q,None)::seen) log

let wins (a:C.aead_alg) (k:C.aead_key a) (v:option O.packet) : GTot bool =
  match v with | None -> false | Some p -> Some? (C.aead_open a k p.nonce p.aad p.ciphertext)

let decrypt (a:C.aead_alg) (k:C.aead_key a) (p:O.packet) : GTot (option B.bytes) =
  match C.aead_open a k p.nonce p.aad p.ciphertext with | None -> None | Some m -> Some m

let rec fresh (a:C.aead_alg) (k:C.aead_key a) (adv:strategy) (fuel:nat) (seen:history) (log:list O.entry) :
  GTot bool (decreases fuel) =
  if fuel = 0 then false else let q = adv seen in match q with
  | Stop -> false
  | Seal nonce aad msg ->
    let reply,log = sealed (C.aead_seal a k) nonce aad msg log in fresh a k adv (fuel-1) ((q,reply)::seen) log
  | Open p ->
    let reply = decrypt a k p in
    (None? (O.lookup p log) && Some? reply) || fresh a k adv (fuel-1) ((q,reply)::seen) log

let rec extract (a:C.aead_alg) (k:C.aead_key a) (adv:strategy) (fuel:nat) (seen:history)
  (log:list O.entry{forall e. FStar.List.Tot.mem e log ==> O.authentic a k e}) :
  Lemma (fresh a k adv fuel seen log ==>
    (exists (i:nat). i < fuel /\ wins a k (candidate (C.aead_seal a k) adv i seen log))) (decreases fuel) =
  if fresh a k adv fuel seen log then (
    let f = C.aead_seal a k in
    let later (q:query) (reply:option B.bytes) (next:list O.entry) : Lemma
      (requires (exists (i:nat). i < fuel-1 /\ wins a k (candidate f adv i ((q,reply)::seen) next)) /\
        (forall (i:nat). candidate f adv (i+1) seen log == candidate f adv i ((q,reply)::seen) next))
      (ensures exists (i:nat). i < fuel /\ wins a k (candidate f adv i seen log)) =
      eliminate exists (i:nat). i < fuel-1 /\ wins a k (candidate f adv i ((q,reply)::seen) next) with (
        introduce exists (j:nat). j < fuel /\ wins a k (candidate f adv j seen log) with (i+1) and ()) in
    let q = adv seen in match q with
    | Stop -> false_elim ()
    | Seal nonce aad msg ->
      let reply,next = sealed f nonce aad msg log in
      (if used nonce log then () else assert (O.authentic a k {O.packet={nonce;aad;ciphertext=f nonce aad msg};inner=msg}));
      extract a k adv (fuel-1) ((q,reply)::seen) next; later q reply next
    | Open p ->
      let reply = decrypt a k p in
      match O.lookup p log with
      | None -> if Some? reply then
          introduce exists (j:nat). j < fuel /\ wins a k (candidate f adv j seen log) with 0 and ()
        else (extract a k adv (fuel-1) ((q,None)::seen) log; later q None log)
      | Some e ->
        O.found p log;
        C.lemma_aead_open_seal a k p.nonce p.aad e.inner;
        extract a k adv (fuel-1) ((q,Some e.inner)::seen) log; later q (Some e.inner) log)

module Keys = Atlas.KeySchedule.ActiveRecordKeys
module N = Atlas.KeySchedule.ActiveHandshake

private let rec any (n:nat) (test:nat -> GTot bool) :
  GTot (b:bool{b <==> (exists (i:nat). i < n /\ test i)}) (decreases n) =
  n > 0 && (test (n-1) || any (n-1) test)

private let rec monotone (#s:Type0) (d:D.dist s) (u v:s -> GTot bool) :
  Lemma (requires forall x. u x ==> v x) (ensures G.probability d u <=. G.probability d v) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> monotone l u v; monotone r u v | _ -> ()

private let blend (w:real{0.0R <=. w /\ w <=. 1.0R}) (x l r y s t:real) :
  Lemma (requires x <=. l +. r /\ y <=. s +. t)
    (ensures w *. x +. (1.0R -. w) *. y <=.
      (w *. l +. (1.0R -. w) *. s) +. (w *. r +. (1.0R -. w) *. t)) = ()

private let rec union (#s:Type0) (d:D.dist s) (u v:s -> GTot bool) :
  Lemma (G.probability d (fun x -> u x || v x) <=. G.probability d u +. G.probability d v) (decreases d) =
  match d with
  | D.Return _ | D.Abort -> ()
  | D.Choice l r -> union l u v; union r u v
  | D.Weighted w l r ->
    union l u v; union r u v;
    blend (D.weight_value w) (G.probability l (fun x -> u x || v x)) (G.probability l u) (G.probability l v)
      (G.probability r (fun x -> u x || v x)) (G.probability r u) (G.probability r v)

private let successor (n:pos) (eps:real) : Lemma (eps +. of_int (n-1) *. eps == of_int n *. eps) = ()

private let rec bound (#s:Type0) (d:D.dist s) (tests:s -> nat -> GTot bool) (n:nat) (eps:real) :
  Lemma (requires forall (i:nat). i < n ==> G.probability d (fun x -> tests x i) <=. eps)
    (ensures G.probability d (fun x -> any n (tests x)) <=. of_int n *. eps) (decreases n) =
  if n = 0 then (
    D.supported_all d (fun x -> G.indicator (fun x -> any n (tests x)) x <=. 0.0R);
    G.upper d (G.indicator (fun x -> any n (tests x))) 0.0R)
  else (
    monotone d (fun x -> any n (tests x)) (fun x -> tests x (n-1) || any (n-1) (tests x));
    union d (fun x -> tests x (n-1)) (fun x -> any (n-1) (tests x));
    bound d tests (n-1) eps;
    eliminate forall (i:nat). i < n ==> G.probability d (fun x -> tests x i) <=. eps with (n-1);
    successor n eps)

let draws (#s:Type0) (a:C.aead_alg) (coins:N.law s) =
  D.bind (Keys.ideal a) (fun mat -> D.map (fun tape -> mat,tape) coins)

let event (#s:Type0) (a:C.aead_alg) (adv:s -> C.aead_nonce -> strategy) (fuel:nat) (x:Keys.material a & s) =
  let (key,iv),tape = x in fresh a key (adv tape iv) fuel [] []

let forgery (#s:Type0) (a:C.aead_alg) (adv:s -> C.aead_nonce -> strategy) (x:Keys.material a & s) (i:nat) =
  let (key,iv),tape = x in wins a key (candidate (C.aead_seal a key) (adv tape iv) i [] [])

// INT-CTXT against a nonce-respecting, seal-only adversary that submits
// one fresh ciphertext. The IV is public here; the key is not.
let security (#s:Type0) (a:C.aead_alg) (coins:N.law s) (adv:s -> C.aead_nonce -> strategy)
  (fuel:nat) (eps:real) :
  Lemma (requires forall (i:nat). i < fuel ==> G.probability (draws a coins) (fun x -> forgery a adv x i) <=. eps)
    (ensures G.probability (draws a coins) (event a adv fuel) <=. of_int fuel *. eps) =
  let d = draws a coins in
  let one (x:Keys.material a & s) : Lemma (event a adv fuel x ==> any fuel (forgery a adv x)) =
    let (key,iv),tape = x in extract a key (adv tape iv) fuel [] [] in
  FStar.Classical.forall_intro one;
  monotone d (event a adv fuel) (fun x -> any fuel (forgery a adv x)); bound d (forgery a adv) fuel eps
