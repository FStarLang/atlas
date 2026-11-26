module Atlas.KeySchedule.ActiveRecordParallel

open FStar.Real
module X = Atlas.KeySchedule.ActiveRecordDuplex
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module Game = SSProve.Game
module P = Atlas.KeySchedule.ActiveRecordOpening
module K = Atlas.KeySchedule.ActiveRecordKeys
module C = TLS13.Crypto.Spec
module I = Atlas.KeySchedule.ActiveRecordIntegrityOracle
module V = Atlas.KeySchedule.ActiveRecordPrivacy
module T = Atlas.KeySchedule.ActiveTrafficFinished
module PRF = Atlas.KeySchedule.ActiveTrafficPRF
module Channel = Atlas.KeySchedule.ActiveRecordTrafficChannel
open FStar.Pervasives

type logs (d:Type0) = d -> Tot (list P.entry)
let update (#d:eqtype) (l:logs d) (dir:d) (next:list P.entry) (i:d) = if i = dir then next else l i
let empty (#d:Type0) (_:d) : list P.entry = []
type service (d:Type0) = d -> Tot X.machine
type handles (d:Type0) = d -> Tot C.aead_nonce
type script_for (d:Type0) = handles d -> Tot (X.script d)

let run (#d:eqtype) (m:service d) (p:X.script d) (l:logs d) (budget:nat) =
  X.run m p l update budget
let merge (#a #b #v:Type0) (l:a -> Tot v) (r:b -> Tot v) (i:either a b) = match i with
  | Inl u -> l u | Inr u -> r u

// Simulate one component locally and forward only the other component's
// actual requests. The direction, session, and stop decision remain adaptive.
let rec left (#a #b:eqtype) (other:service b) (log:logs b) (p:X.script (either a b)) (fuel:nat) :
  Tot (X.script a) (decreases fuel) =
  match p with | X.Done v -> X.Done v | X.Ask i q k ->
    if fuel = 0 then X.Done false else match i with
    | Inl dir -> X.Ask dir q (fun r -> left other log (k r) (fuel-1))
    | Inr dir -> let r,next = other dir q (log dir) in left other (update log dir next) (k r) (fuel-1)

let rec right (#a #b:eqtype) (other:service a) (log:logs a) (p:X.script (either a b)) (fuel:nat) :
  Tot (X.script b) (decreases fuel) =
  match p with | X.Done v -> X.Done v | X.Ask i q k ->
    if fuel = 0 then X.Done false else match i with
    | Inr dir -> X.Ask dir q (fun r -> right other log (k r) (fuel-1))
    | Inl dir -> let r,next = other dir q (log dir) in right other (update log dir next) (k r) (fuel-1)

let rec project (#a #b:eqtype) (l:service a) (r:service b) (p:X.script (either a b))
  (ll:logs a) (rr:logs b) (all:logs (either a b){forall i. all i == merge ll rr i})
  (fuel:nat) (budget:nat{fuel <= budget}) :
  Lemma (let bit = run (merge l r) p all fuel in
    bit == run l (left r rr p fuel) ll budget /\ bit == run r (right l ll p fuel) rr budget) (decreases fuel) =
  match p with | X.Done _ -> () | X.Ask i q k -> if fuel > 0 then
    (let selected:X.machine = merge l r i in let out,next = selected q (all i) in let more = k out in
     let joint = update all i next in
     match i with
     | Inl dir ->
       introduce forall j. joint j == merge (update ll dir next) rr j with (match j with | Inl _ | Inr _ -> ());
       project l r more (update ll dir next) rr joint (fuel-1) (budget-1);
       project l r more (update ll dir next) rr joint (fuel-1) budget
     | Inr dir ->
       introduce forall j. joint j == merge ll (update rr dir next) j with (match j with | Inl _ | Inr _ -> ());
       project l r more ll (update rr dir next) joint (fuel-1) budget;
       project l r more ll (update rr dir next) joint (fuel-1) (budget-1))

noeq type bundle (d:eqtype) (s:Type0) = {
  samples:D.dist s;
  public:s -> Tot (handles d);
  machine:bool -> s -> GTot (service d)
}
let bit (#d:eqtype) (#s:Type0) (b:bundle d s) (p:script_for d) (fuel:nat) (ideal:bool) (x:s) =
  run (b.machine ideal x) (p (b.public x)) empty fuel
unfold let score (#d:eqtype) (#s:Type0) (b:bundle d s) (p:script_for d) (fuel:nat) (ideal:bool) =
  G.probability b.samples (bit b p fuel ideal)
type secure (#d:eqtype) (#s:Type0) (b:bundle d s) (fuel:nat) (loss:real) =
  p:script_for d -> Lemma (Game.gap_le (score b p fuel false) (score b p fuel true) loss)

let product (#a #b:eqtype) (#s #t:Type0) (l:bundle a s) (r:bundle b t) : bundle (either a b) (s & t) =
  {samples=D.bind l.samples (fun x -> D.map (fun y -> x,y) r.samples);
   public=(fun (x,y) -> merge (l.public x) (r.public y));
   machine=(fun ideal (x,y) -> merge (l.machine ideal x) (r.machine ideal y))}

private let rec map_as (#a #b:Type0) (d:D.dist a) (f:a -> Tot b) (g:b -> GTot real) (h:a -> GTot real) :
  Lemma (requires forall x. g (f x) == h x)
    (ensures G.expect (D.map f d) g == G.expect d h) (decreases d) =
  match d with | D.Choice x y | D.Weighted _ x y -> map_as x f g h; map_as y f g h | _ -> ()

private let pair_mean (#s #t:Type0) (d:D.dist s) (e:D.dist t) (f:(s & t) -> GTot real) (g:s -> t -> GTot real) :
  Lemma (requires forall x y. f (x,y) == g x y)
    (ensures G.expect (D.bind d (fun x -> D.map (fun y -> x,y) e)) f == G.expect d (fun x -> G.expect e (g x))) =
  let k x = D.map (fun y -> x,y) e in
  let one (x:s) : Lemma (G.expect (k x) f == G.expect e (g x)) = map_as e (fun y -> x,y) f (g x) in
  FStar.Classical.forall_intro one; G.bind d k f; X.ext d (fun x -> G.expect (k x) f) (fun x -> G.expect e (g x))

let world (#a #b:eqtype) (#s #t:Type0) (l:bundle a s) (r:bundle b t) (p:script_for (either a b))
  (fuel:nat) (li ri:bool) (x:s) (y:t) =
  run (merge (l.machine li x) (r.machine ri y)) (p (merge (l.public x) (r.public y))) empty fuel
unfold let side (#a #b:eqtype) (#s #t:Type0) (l:bundle a s) (r:bundle b t) (p:script_for (either a b))
  (fuel:nat) (li ri:bool) (x:s) = G.probability r.samples (world l r p fuel li ri x)

private let equal_score (#a #b:eqtype) (#s #t:Type0) (l:bundle a s) (r:bundle b t)
  (p:script_for (either a b)) (fuel:nat) (ideal:bool) :
  Lemma (score (product l r) p fuel ideal == G.expect l.samples (side l r p fuel ideal ideal)) =
  pair_mean l.samples r.samples (G.indicator (bit (product l r) p fuel ideal))
    (fun x -> G.indicator (world l r p fuel ideal ideal x))

unfold let reversed (#a #b:eqtype) (#s #t:Type0) (l:bundle a s) (r:bundle b t)
  (p:script_for (either a b)) (fuel:nat) (li ri:bool) (y:t) =
  G.probability l.samples (fun x -> world l r p fuel li ri x y)

type replacement (#d:eqtype) (#s:Type0) (l r:bundle d s) (fuel:nat) (loss:real) =
  p:script_for d -> Lemma (Game.gap_le (score l p fuel false) (score r p fuel true) loss)

private let swap (#a #b:eqtype) (#s #t:Type0) (l:bundle a s) (r:bundle b t)
  (p:script_for (either a b)) (fuel:nat) (li ri:bool) :
  Lemma (G.expect r.samples (reversed l r p fuel li ri) == G.expect l.samples (side l r p fuel li ri)) =
  X.exchange l.samples r.samples (fun x y -> G.indicator (world l r p fuel li ri x) y)

let left_test (#a #b:eqtype) (other:service b) (ivs:handles b) (p:script_for (either a b)) (fuel:nat) : script_for a =
  fun pub -> left other empty (p (merge pub ivs)) fuel
let right_test (#a #b:eqtype) (other:service a) (ivs:handles a) (p:script_for (either a b)) (fuel:nat) : script_for b =
  fun pub -> right other empty (p (merge ivs pub)) fuel

private let project_left (#a #b:eqtype) (#s #t:Type0) (l:bundle a s) (r:bundle b t)
  (p:script_for (either a b)) (fuel:nat) (li ri:bool) (y:t) :
  Lemma (let test = left_test (r.machine ri y) (r.public y) p fuel in
    score l test fuel li == reversed l r p fuel li ri y) =
  let test = left_test (r.machine ri y) (r.public y) p fuel in
  let one (x:s) : Lemma (bit l test fuel li x == world l r p fuel li ri x y) =
    project (l.machine li x) (r.machine ri y) (p (merge (l.public x) (r.public y))) empty empty empty fuel fuel in
  FStar.Classical.forall_intro one;
  X.ext l.samples (G.indicator (bit l (left_test (r.machine ri y) (r.public y) p fuel) fuel li))
    (G.indicator (fun x -> world l r p fuel li ri x y))

private let project_right (#a #b:eqtype) (#s #t:Type0) (l:bundle a s) (r:bundle b t)
  (p:script_for (either a b)) (fuel:nat) (li ri:bool) (x:s) :
  Lemma (let test = right_test (l.machine li x) (l.public x) p fuel in
    score r test fuel ri == side l r p fuel li ri x) =
  let test = right_test (l.machine li x) (l.public x) p fuel in
  let one (y:t) : Lemma (bit r test fuel ri y == world l r p fuel li ri x y) =
    project (l.machine li x) (r.machine ri y) (p (merge (l.public x) (r.public y))) empty empty empty fuel fuel in
  FStar.Classical.forall_intro one;
  X.ext r.samples (G.indicator (bit r (right_test (l.machine li x) (l.public x) p fuel) fuel ri))
    (G.indicator (world l r p fuel li ri x))

let replace_product (#a #b:eqtype) (#s #t:Type0) (l ll:bundle a s) (r rr:bundle b t) (fuel:nat)
  (lc:real{0.0R <=. lc}) (rc:real{0.0R <=. rc}) (lh:replacement l ll fuel lc) (rh:replacement r rr fuel rc)
  (p:script_for (either a b)) :
  Lemma (Game.gap_le (score (product l r) p fuel false) (score (product ll rr) p fuel true) (lc +. rc)) =
  let lp (y:t) : Lemma (Game.gap_le (reversed l r p fuel false false y) (reversed ll r p fuel true false y) lc) =
    project_left l r p fuel false false y; project_left ll r p fuel true false y;
    lh (left_test (r.machine false y) (r.public y) p fuel) in
  let rp (x:s) : Lemma (Game.gap_le (side ll r p fuel true false x) (side ll rr p fuel true true x) rc) =
    project_right ll r p fuel true false x; project_right ll rr p fuel true true x;
    rh (right_test (ll.machine true x) (ll.public x) p fuel) in
  equal_score l r p fuel false; equal_score ll rr p fuel true;
  X.average_with r.samples (reversed l r p fuel false false) (reversed ll r p fuel true false) lc lp;
  swap l r p fuel false false; swap ll r p fuel true false;
  X.average_with ll.samples (side ll r p fuel true false) (side ll rr p fuel true true) rc rp;
  Game.triangle (G.expect l.samples (side l r p fuel false false)) (G.expect ll.samples (side ll r p fuel true false))
    (G.expect ll.samples (side ll rr p fuel true true)) lc rc

let proved (#a #b:eqtype) (#s #t:Type0) (l:bundle a s) (r:bundle b t) (fuel:nat)
  (lc:real{0.0R <=. lc}) (rc:real{0.0R <=. rc}) (lh:secure l fuel lc) (rh:secure r fuel rc)
  (p:script_for (either a b)) :
  Lemma (Game.gap_le (score (product l r) p fuel false) (score (product l r) p fuel true) (lc +. rc)) =
  replace_product l l r r fuel lc rc lh rh p

let ivs (liv riv:C.aead_nonce) (dir:bool) = if dir then riv else liv
let duplex_draw (a:C.aead_alg) (d:D.dist (K.material a)) : bundle bool (K.material a & K.material a) =
  {samples=D.bind d (fun l -> D.map (fun r -> l,r) d);
   public=(fun (l,r) -> ivs (snd l) (snd r));
   machine=(fun ideal (l,r) -> X.machines (X.endpoint a l ideal) (X.endpoint a r ideal))}
unfold let duplex (a:C.aead_alg) = duplex_draw a (K.ideal a)

let duplex_test (p:script_for bool) (l r:C.aead_nonce) = p (ivs l r)
let sampled_duplex_score (a:C.aead_alg) (d:D.dist (K.material a)) (p:script_for bool) (fuel:nat) (ideal:bool) :
  Lemma (score (duplex_draw a d) p fuel ideal == Atlas.KeySchedule.ActiveRecordTrafficChannel.outcome d (duplex_test p) fuel ideal) =
  let one (l r:K.material a) : Lemma (bit (duplex_draw a d) p fuel ideal (l,r) ==
    X.experiment a (duplex_test p) fuel ideal ideal l r) =
    assert (bit (duplex_draw a d) p fuel ideal (l,r) == X.experiment a (duplex_test p) fuel ideal ideal l r)
      by (FStar.Tactics.trefl ()) in
  introduce forall (l r:K.material a). bit (duplex_draw a d) p fuel ideal (l,r) ==
    X.experiment a (duplex_test p) fuel ideal ideal l r with (one l r);
  assert ((duplex_draw a d).samples == D.bind d (fun l -> D.map (fun r -> l,r) d))
    by (FStar.Tactics.trefl ());
  pair_mean d d (G.indicator (bit (duplex_draw a d) p fuel ideal)) (fun l -> G.indicator (X.experiment a (duplex_test p) fuel ideal ideal l))

let duplex_score (a:C.aead_alg) (p:script_for bool) (fuel:nat) (ideal:bool) :
  Lemma (score (duplex a) p fuel ideal == X.score a (duplex_test p) fuel ideal ideal) =
  sampled_duplex_score a (K.ideal a) p fuel ideal;
  Atlas.KeySchedule.ActiveRecordTrafficChannel.independent a (duplex_test p) fuel ideal

let duplex_secure (a:C.aead_alg) (fuel:nat)
  (auth:real{0.0R <=. auth /\ I.int_ctxt a (D.Return ()) fuel auth})
  (priv:real{0.0R <=. priv /\ V.privacy a (D.Return ()) fuel priv})
  (p:script_for bool) :
  Lemma (Game.gap_le (score (duplex a) p fuel false) (score (duplex a) p fuel true)
    (2.0R *. (of_int fuel *. auth +. priv))) =
  duplex_score a p fuel false; duplex_score a p fuel true;
  X.security a (duplex_test p) fuel auth priv

// n counts additional connections beyond the first. One global budget
// covers all sessions; no division of requests is fixed in advance.
let rec port (n:nat) : Tot eqtype (decreases n) =
  if n = 0 then bool else either bool (port (n-1))
let rec coins (a:C.aead_alg) (n:nat) : Tot Type0 (decreases n) =
  if n = 0 then (K.material a & K.material a) else ((K.material a & K.material a) & coins a (n-1))
noeq type certified (d:eqtype) (s:Type0) (fuel:nat) (loss:real) = {
  game:bundle d s;
  bound:secure game fuel loss
}

let rec fleet (a:C.aead_alg) (n fuel:nat)
  (auth:real{0.0R <=. auth /\ I.int_ctxt a (D.Return ()) fuel auth})
  (priv:real{0.0R <=. priv /\ V.privacy a (D.Return ()) fuel priv})
  : Tot (certified (port n) (coins a n) fuel
    (of_int (n+1) *. (2.0R *. (of_int fuel *. auth +. priv)))) (decreases n) =
  let c = 2.0R *. (of_int fuel *. auth +. priv) in
  if n = 0 then {game=duplex a;bound=duplex_secure a fuel auth priv}
  else let tail = fleet a (n-1) fuel auth priv in
    assert (of_int (n+1) *. c == c +. of_int n *. c);
    {game=product (duplex a) tail.game;
     bound=proved (duplex a) tail.game fuel c (of_int n *. c) (duplex_secure a fuel auth priv) tail.bound}

noeq type hybrid (d:eqtype) (s:Type0) (fuel:nat) (loss:real) = {
  actual:bundle d s;
  target:bundle d s;
  comparison:replacement actual target fuel loss
}

let rec traffic_replacement (a:C.aead_alg) (x:T.expand a{forall s l. x s l == T.native a s l})
  (h:PRF.hash{PRF.realizes h}) (n fuel:nat) (prf:real{0.0R <=. prf /\ PRF.prf h 2 prf})
  (auth:real{0.0R <=. auth /\ I.int_ctxt a (D.Return ()) fuel auth})
  (priv:real{0.0R <=. priv /\ V.privacy a (D.Return ()) fuel priv}) :
  Tot (hybrid (port n) (coins a n) fuel
    (of_int (n+1) *. ((prf +. prf) +. 2.0R *. (of_int fuel *. auth +. priv)))) (decreases n) =
  let c = (prf +. prf) +. 2.0R *. (of_int fuel *. auth +. priv) in
  let single (test:script_for bool) : Lemma (Game.gap_le (score (duplex_draw a (K.real_keys x)) test fuel false)
    (score (duplex a) test fuel true) c) =
    sampled_duplex_score a (K.real_keys x) test fuel false; duplex_score a test fuel true;
    Channel.security a x h (duplex_test test) fuel prf auth priv in
  if n = 0 then {actual=duplex_draw a (K.real_keys x);target=duplex a;comparison=single} else (
    let tail = traffic_replacement a x h (n-1) fuel prf auth priv in
    assert (of_int (n+1) *. c == c +. of_int n *. c);
    {actual=product (duplex_draw a (K.real_keys x)) tail.actual;target=product (duplex a) tail.target;
     comparison=replace_product (duplex_draw a (K.real_keys x)) (duplex a)
       tail.actual tail.target fuel c (of_int n *. c) single tail.comparison})
