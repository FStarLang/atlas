module Atlas.KeySchedule.ActiveRecordDuplex

open FStar.Real
module I = Atlas.KeySchedule.ActiveRecordIntegrityGame
module S = Atlas.KeySchedule.ActiveRecordIntegrityOracle
module P = Atlas.KeySchedule.ActiveRecordOpening
module V = Atlas.KeySchedule.ActiveRecordPrivacy
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module O = SSProve.Oracle
module G = Atlas.KeySchedule.ActiveGhostScore
module L = FStar.List.Tot
module Keys = Atlas.KeySchedule.ActiveRecordKeys
module Op = Atlas.KeySchedule.ActiveRecordOpener
module D = SSProve.Distribution
module Game = SSProve.Game
module N = Atlas.KeySchedule.ActiveHandshake

type request = q:I.query{not (I.Stop? q)}
type reply = option B.bytes
noeq type script (d:Type0) =
  | Done : bool -> script d
  | Ask : d -> request -> (reply -> script d) -> script d

type machine = request -> list P.entry -> Tot (reply & list P.entry)
let replay (log:list P.entry) (pkt:P.packet) : reply =
  match P.lookup pkt log with | Some e -> Some e.inner | None -> None

let channel (seal:S.encrypt) (open_packet:P.packet -> Tot reply) (ideal:bool) : machine =
  fun q log -> match q with
  | I.Seal nonce aad msg ->
    if I.used nonce log then None,log else
    let r:S.req = {nonce;aad;msg} in let ct = V.encrypt seal ideal r in Some ct,S.entry r ct::log
  | I.Open pkt -> (if ideal then replay log pkt else open_packet pkt),log

let rec run (#d:Type0) (m:d -> machine) (p:script d) (logs:d -> list P.entry) (put:(d -> list P.entry) -> d -> list P.entry -> (d -> list P.entry))
  (fuel:nat) : Tot bool (decreases fuel) =
  match p with | Done b -> b
  | Ask dir q more -> if fuel = 0 then false else
    let r,next = m dir q (logs dir) in run m (more r) (put logs dir next) put (fuel-1)

let update (logs:bool -> list P.entry) (dir:bool) (next:list P.entry) (i:bool) = if i = dir then next else logs i
let machines (left right:machine) (dir:bool) = if dir then right else left

// Eliminate the other oracle locally. Its actual replies can change the
// very next direction or packet; no independent directional histories are assumed.
let rec focus (side:bool) (other:machine) (p:script bool) (log:list P.entry) (fuel:nat) :
  Tot (script unit) (decreases fuel) =
  match p with | Done b -> Done b | Ask dir q k ->
    if fuel = 0 then Done false else if dir = side then Ask () q (fun r -> focus side other (k r) log (fuel-1))
    else let r,next = other q log in focus side other (k r) next (fuel-1)

let rec single (m:machine) (p:script unit) (log:list P.entry) (fuel:nat) : Tot bool (decreases fuel) =
  match p with | Done b -> b | Ask _ q k -> if fuel = 0 then false else let r,next = m q log in single m (k r) next (fuel-1)

let rec projected (left right:machine) (side:bool) (p:script bool) (logs:bool -> list P.entry)
  (fuel:nat) (remaining:nat{fuel <= remaining}) :
  Lemma (run (machines left right) p logs update fuel ==
    single (machines left right side) (focus side (machines left right (not side)) p (logs (not side)) fuel) (logs side) remaining)
    (decreases fuel) =
  match p with | Done _ -> () | Ask dir q more -> if fuel > 0 then (
    let r,next = machines left right dir q (logs dir) in
    if dir = side then projected left right side (more r) (update logs dir next) (fuel-1) (remaining-1)
    else projected left right side (more r) (update logs dir next) (fuel-1) remaining)

let advance (p:script unit) (r:reply) = match p with | Done b -> Done b | Ask _ _ k -> k r
let rec cursor (p:script unit) (h:I.history) : Tot (script unit) (decreases h) =
  match h with | [] -> p | (_,r)::tl -> advance (cursor p tl) r
let act (p:script unit) (h:I.history) : I.query = match cursor p h with | Done _ -> I.Stop | Ask _ q _ -> q
let finish (p:script unit) (h:I.history) = match cursor p h with | Done b -> b | Ask _ _ _ -> false

let rec executed (a:C.aead_alg) (key:C.aead_key a) (seal:S.primitive a key)
  (open_packet:(pkt:P.packet -> Tot (r:reply{r == I.decrypt a key pkt})))
  (p:script unit) (h:I.history) (log:list P.entry) (fuel:nat) :
  Lemma (V.native a key (act p) (finish p) fuel h log == single (channel seal open_packet false) (cursor p h) log fuel)
    (decreases fuel) =
  match cursor p h with | Done _ -> () | Ask _ q k -> if fuel > 0 then (
    let r,next = channel seal open_packet false q log in
    (match q with | I.Open _ -> () | I.Seal n _ _ -> if I.used n log then () else ());
    executed a key seal open_packet p ((q,r)::h) next (fuel-1))

let rec hidden (seal:S.encrypt) (open_packet:P.packet -> Tot reply) (p:script unit) (h:I.history) (log:list P.entry) (fuel:nat) :
  Lemma (G.probability (O.run (V.reduce (act p) (finish p) fuel h log) (S.handler (V.encrypt seal true)) log) V.hit ==
    G.indicator (fun _ -> single (channel seal open_packet true) (cursor p h) log fuel) ()) (decreases fuel) =
  match cursor p h with | Done _ -> () | Ask _ q k -> if fuel > 0 then (
    let r,next = channel seal open_packet true q log in
    (match q with | I.Open _ -> ()
     | I.Seal nonce aad msg -> if not (I.used nonce log) then (
       let req:S.req = {nonce;aad;msg} in let ct = V.encrypt seal true req in
       let O.Call req' cont = V.reduce (act p) (finish p) fuel h log in
       assert (req' == req /\ cont ct == V.reduce (act p) (finish p) (fuel-1) ((q,Some ct)::h) next);
       assert (O.run (O.Call req' cont) (S.handler (V.encrypt seal true)) log ==
         O.run (cont ct) (S.handler (V.encrypt seal true)) next)));
    hidden seal open_packet p ((q,r)::h) next (fuel-1))

let endpoint (a:C.aead_alg) (m:Keys.material a) (ideal:bool) : GTot machine =
  channel (S.concrete a (fst m)) (Op.concrete a (fst m)) ideal

type adversary = C.aead_nonce -> C.aead_nonce -> Tot (script bool)
let empty_logs (_:bool) : list P.entry = []
let experiment (a:C.aead_alg) (p:adversary) (fuel:nat) (li ri:bool) (l r:Keys.material a) =
  run (machines (endpoint a l li) (endpoint a r ri)) (p (snd l) (snd r)) empty_logs update fuel

let fixed (p:adversary) (side:bool) (other:machine) (iv:C.aead_nonce) (fuel:nat) (target:C.aead_nonce) =
  focus side other (if side then p iv target else p target iv) [] fuel

let rec ext (#t:Type0) (d:D.dist t) (f g:t -> GTot real) : Lemma
  (requires forall x. f x == g x) (ensures G.expect d f == G.expect d g) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> ext l f g; ext r f g | _ -> ()

let rec unit_draw (#t:Type0) (d:D.dist t) (f:(t & unit) -> GTot real) (g:t -> GTot real) :
  Lemma (requires forall x. f (x,()) == g x)
    (ensures G.expect (D.bind d (fun x -> D.map (fun tape -> x,tape) (D.Return ()))) f == G.expect d g) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> unit_draw l f g; unit_draw r f g | _ -> ()

unfold let orient (#t:Type0) (e:bool -> bool -> t -> t -> GTot bool) (side dummy oi:bool) (other target:t) =
  if side then e oi dummy other target else e dummy oi target other
unfold let bit (a:C.aead_alg) (p:adversary) (fuel:nat) = orient (experiment a p fuel)

private let marginal (a:C.aead_alg) (f:(Keys.material a & unit) -> GTot real) (g:Keys.material a -> GTot real) :
  Lemma (requires forall x. f (x,()) == g x)
    (ensures G.expect (I.draws a (D.Return ())) f == G.expect (Keys.ideal a) g) =
  assert (I.draws a (D.Return ()) == D.bind (Keys.ideal a)
    (fun x -> D.map (fun (tape:unit) -> x,tape) (D.Return ()))) by (FStar.Tactics.trefl ());
  unit_draw (Keys.ideal a) f g

private let lift (a:C.aead_alg) (action:unit -> C.aead_nonce -> I.strategy)
  (test:unit -> C.aead_nonce -> V.decide) (fuel:nat) (l r:Keys.material a -> GTot bool)
  (auth:real{S.int_ctxt a (D.Return ()) fuel auth}) (priv:real{V.privacy a (D.Return ()) fuel priv}) :
  Lemma (requires forall x. V.real_bit a action test fuel (x,()) == l x /\
    V.score #unit #fuel a (V.program action test fuel) true (x,()) == G.indicator r x)
    (ensures Game.gap_le (G.probability (Keys.ideal a) l) (G.probability (Keys.ideal a) r) (of_int fuel *. auth +. priv)) =
  V.security a (D.Return ()) action test fuel auth priv;
  marginal a (G.indicator (V.real_bit a action test fuel)) (G.indicator l);
  marginal a (V.score #unit #fuel a (V.program action test fuel) true) (G.indicator r)

let hop (a:C.aead_alg) (p:adversary) (fuel:nat) (side oi:bool) (other:Keys.material a)
  (auth:real{S.int_ctxt a (D.Return ()) fuel auth}) (priv:real{V.privacy a (D.Return ()) fuel priv}) :
  Lemma (Game.gap_le (G.probability (Keys.ideal a) (bit a p fuel side false oi other))
    (G.probability (Keys.ideal a) (bit a p fuel side true oi other)) (of_int fuel *. auth +. priv)) =
  let om = endpoint a other oi in let s = fixed p side om (snd other) fuel in
  let action () iv = act (s iv) in let test () iv = finish (s iv) in
  let prog = V.program action test fuel in
  let native = V.real_bit a action test fuel in let ideal = V.score #unit #fuel a prog true in
  let point (target:Keys.material a) : Lemma
    (native (target,()) == bit a p fuel side false oi other target /\
     ideal (target,()) == G.indicator (bit a p fuel side true oi other) target) =
    let key,iv = target in let seal = S.concrete a key in let op = Op.concrete a key in
    executed a key seal op (s iv) [] [] fuel;
    hidden seal op (s iv) [] [] fuel;
    if side then (
      projected om (endpoint a target false) true (p (snd other) iv) empty_logs fuel fuel;
      projected om (endpoint a target true) true (p (snd other) iv) empty_logs fuel fuel)
    else (
      projected (endpoint a target false) om false (p iv (snd other)) empty_logs fuel fuel;
      projected (endpoint a target true) om false (p iv (snd other)) empty_logs fuel fuel) in
  FStar.Classical.forall_intro point;
  lift a action test fuel (bit a p fuel side false oi other) (bit a p fuel side true oi other) auth priv

private let rec scale (#t:Type0) (d:D.dist t) (f:t -> GTot real) (w:real) :
  Lemma (G.expect d (fun x -> w *. f x) == w *. G.expect d f) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> scale l f w; scale r f w | _ -> ()

private let rec add (#t:Type0) (d:D.dist t) (f g:t -> GTot real) :
  Lemma (G.expect d (fun x -> f x +. g x) == G.expect d f +. G.expect d g) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> add l f g; add r f g | _ -> ()

private let rec zero (#t:Type0) (d:D.dist t) : Lemma (G.expect d (fun _ -> 0.0R) == 0.0R) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> zero l; zero r | _ -> ()

let rec exchange (#a #b:Type0) (d:D.dist a) (e:D.dist b) (f:a -> b -> GTot real) :
  Lemma (G.expect d (fun x -> G.expect e (f x)) == G.expect e (fun y -> G.expect d (fun x -> f x y))) (decreases d) =
  let rev y = G.expect d (fun x -> f x y) in
  match d with
  | D.Abort -> ext e rev (fun _ -> 0.0R); zero e
  | D.Return x -> ext e rev (f x)
  | D.Choice l r | D.Weighted _ l r ->
    let w = match d with | D.Choice _ _ -> 1.0R /. 2.0R | D.Weighted v _ _ -> D.weight_value v in
    let left y = G.expect l (fun x -> f x y) in let right y = G.expect r (fun x -> f x y) in
    exchange l e f; exchange r e f; ext e rev (fun y -> w *. left y +. (1.0R -. w) *. right y);
    scale e left w; scale e right (1.0R -. w);
    add e (fun y -> w *. left y) (fun y -> (1.0R -. w) *. right y)

private let rec average (#a:Type0) (d:D.dist a) (l r:a -> GTot real) (cost:real{0.0R <=. cost}) :
  Lemma (requires forall x. Game.gap_le (l x) (r x) cost)
    (ensures Game.gap_le (G.expect d l) (G.expect d r) cost) (decreases d) =
  match d with | D.Choice x y | D.Weighted _ x y -> average x l r cost; average y l r cost | _ -> ()

unfold let conditional (#t:Type0) (d:D.dist t) (e:bool -> bool -> t -> t -> GTot bool) (side dummy oi:bool) (m:t) =
  G.probability d (orient e side dummy oi m)

unfold let score (a:C.aead_alg) (p:adversary) (fuel:nat) (li ri:bool) =
  G.expect (Keys.ideal a) (conditional (Keys.ideal a) (experiment a p fuel) true ri li)

private let reverse (#t:Type0) (d:D.dist t) (e:bool -> bool -> t -> t -> GTot bool) (li ri:bool) :
  Lemma (G.expect d (conditional d e true ri li) == G.expect d (conditional d e false li ri)) =
  exchange d d (fun l r -> G.indicator (e li ri l) r)

private let hybrids (#t:Type0) (d:D.dist t) (e:bool -> bool -> t -> t -> GTot bool)
  (c:real{0.0R <=. c})
  (h:(side:bool -> oi:bool -> m:t -> Lemma (Game.gap_le (conditional d e side false oi m)
    (conditional d e side true oi m) c))) :
  Lemma (Game.gap_le (G.expect d (conditional d e true false false)) (G.expect d (conditional d e true true true)) (2.0R *. c)) =
  FStar.Classical.forall_intro (h false false);
  average d (conditional d e false false false) (conditional d e false true false) c;
  reverse d e false false; reverse d e true false;
  FStar.Classical.forall_intro (h true true);
  average d (conditional d e true false true) (conditional d e true true true) c;
  Game.triangle (G.expect d (conditional d e true false false)) (G.expect d (conditional d e true false true))
    (G.expect d (conditional d e true true true)) c c

let security (a:C.aead_alg) (p:adversary) (fuel:nat)
  (auth:real{0.0R <=. auth /\ S.int_ctxt a (D.Return ()) fuel auth})
  (priv:real{0.0R <=. priv /\ V.privacy a (D.Return ()) fuel priv}) :
  Lemma (Game.gap_le (score a p fuel false false) (score a p fuel true true)
    (2.0R *. (of_int fuel *. auth +. priv))) =
  hybrids #(Keys.material a) (Keys.ideal a) (experiment a p fuel) (of_int fuel *. auth +. priv)
    (fun side oi m -> hop a p fuel side oi m auth priv)

let average_with (#t:Type0) (d:D.dist t) (l r:t -> GTot real) (cost:real{0.0R <=. cost})
  (h:(x:t -> Lemma (Game.gap_le (l x) (r x) cost))) :
  Lemma (Game.gap_le (G.expect d l) (G.expect d r) cost) =
  FStar.Classical.forall_intro h; average d l r cost

let sampled (#t:Type0) (a:C.aead_alg) (coins:N.law t) (p:t -> adversary) (fuel:nat)
  (auth:real{0.0R <=. auth /\ S.int_ctxt a (D.Return ()) fuel auth})
  (priv:real{0.0R <=. priv /\ V.privacy a (D.Return ()) fuel priv}) :
  Lemma (Game.gap_le (G.expect coins (fun t -> score a (p t) fuel false false))
    (G.expect coins (fun t -> score a (p t) fuel true true)) (2.0R *. (of_int fuel *. auth +. priv))) =
  average_with #t coins (fun x -> score a (p x) fuel false false) (fun x -> score a (p x) fuel true true)
    (2.0R *. (of_int fuel *. auth +. priv)) (fun x -> security a (p x) fuel auth priv)
