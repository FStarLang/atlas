module Atlas.KeySchedule.ActiveAppReportBudget

open FStar.Real
module I = Atlas.KeySchedule.ActiveAppAcceptanceIndex
module R = Atlas.KeySchedule.ActiveAppReportCut
module S = Atlas.KeySchedule.ActiveAppReportStore
module P = Atlas.KeySchedule.ActivePairCut
module Tick = Atlas.KeySchedule.ActiveAppIssuingTick
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module D = SSProve.Distribution
module G = SSProve.Game
module L = FStar.List.Tot
module First = Atlas.KeySchedule.ActiveAppFirstIssue
module Ordered = Atlas.KeySchedule.ActiveAppOrderedIssue
module Guard = Atlas.KeySchedule.ActiveAppGuardedTest
module Bound = Atlas.KeySchedule.ActiveAppOriginBound
module Ref = Atlas.KeySchedule.ActiveAppCollisionReference
module F = TLS.OutputFunctionality
module E = SSProve.Stopped

noeq type witness (s:Type0) (p:Tick.pair) = {
  prog:v:First.program (S.terminal s){Ordered.ordered (fst p) (snd p) v};
  fuel:n:nat{First.usable (fst p) (snd p) prog n};
  db:v:F.state{Guard.vacant (fst p) (snd p) v};
  joint:D.dist (S.joint s);
  bad:S.joint s -> Tot bool
}

let realizes (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (j:nat) (x:P.boundary s)
  (p:Tick.pair) (w:witness s p) (eps:real) =
  D.equivalent (S.native_law w.joint) (S.resumed b k a x) /\
  D.equivalent (D.bind w.joint S.surviving) (E.run w.prog F.step w.db) /\
  (forall z. not (w.bad z) ==> S.coupled p j z) /\
  Bound.collision (Ref.size w.db + w.fuel) +. 2.0R *. D.probability w.joint w.bad <=. eps

let addresses (#s:Type0) (t:nat) (x:P.boundary s) =
  match x with | P.Done st | P.Pending st _ _ -> R.saved t st.past

let cuts (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (t:nat) =
  P.before b k a.act (t+1) b.actions {T.world=N.initial b;past=[]}

type charges (s:Type0) = nat -> nat -> P.boundary s -> Tick.pair -> Tot real

let certified (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (j:nat) (eps:charges s) =
  forall t. t < j ==> D.supported (cuts b k a t) (fun x -> forall p. L.mem p (addresses t x) ==>
    exists w. realizes b k a j x p w (eps j t x p))

let charge (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (j:nat) (eps:charges s) =
  I.sum (fun t -> D.expect (cuts b k a t) (fun x -> R.pair_sum (addresses t x) (eps j t x))) j

let mix (#s:Type0) (d:D.dist s) (l r e:s -> Tot real) :
  Lemma (requires D.supported d (fun x -> G.gap_le (l x) (r x) (e x)))
    (ensures G.gap_le (D.expect d l) (D.expect d r) (D.expect d e)) =
  let ok x = G.gap_le (l x) (r x) (e x) in
  D.supported_mono d ok (fun x -> l x <=. r x +. e x); D.expect_mono d l (fun x -> r x +. e x); D.expect_add d r e;
  D.supported_mono d ok (fun x -> r x <=. l x +. e x); D.expect_mono d r (fun x -> l x +. e x); D.expect_add d l e

private let rec pairs (xs:list Tick.pair) (l r e:Tick.pair -> Tot real) :
  Lemma (requires forall p. L.mem p xs ==> G.gap_le (l p) (r p) (e p))
    (ensures G.gap_le (R.pair_sum xs l) (R.pair_sum xs r) (R.pair_sum xs e)) (decreases xs) =
  match xs with | [] -> () | p::tl -> pairs tl l r e

private let rec sum (n:nat) (l r e:nat -> Tot real) :
  Lemma (requires forall t. t < n ==> G.gap_le (l t) (r t) (e t))
    (ensures G.gap_le (I.sum l n) (I.sum r n) (I.sum e n)) (decreases n) =
  if n > 0 then (eliminate forall t. t < n ==> G.gap_le (l t) (r t) (e t) with (n-1); sum (n-1) l r e)

let indexed (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (j:nat) (eps:charges s{certified b k a j eps}) :
  Lemma (let d = T.experiment b k a.act in G.gap_le (I.part d a false j) (I.part d a true j) (charge b k a j eps)) =
  let d = T.experiment b k a.act in
  let one (t:nat) : Lemma (t < j ==> G.gap_le (D.expect d (R.cell a false t j)) (D.expect d (R.cell a true t j))
      (D.expect (cuts b k a t) (fun x -> R.pair_sum (addresses t x) (eps j t x)))) =
    if t < j then (
      let ok (x:P.boundary s) = forall p. L.mem p (addresses t x) ==> exists w. realizes b k a j x p w (eps j t x p) in
      let loss (x:P.boundary s) = R.pair_sum (addresses t x) (eps j t x) in
      let branch x : Lemma (ok x ==> G.gap_le (R.by_pair b k a false t j x) (R.by_pair b k a true t j x) (loss x)) =
        if ok x then (
          let leaf p : Lemma (L.mem p (addresses t x) ==> G.gap_le (R.fixed_pair b k a false j x p) (R.fixed_pair b k a true j x p) (eps j t x p)) =
            if L.mem p (addresses t x) then eliminate exists w. realizes b k a j x p w (eps j t x p) with
              (S.fixed_bound b k a x p j w.prog w.fuel w.db w.joint w.bad) in
          FStar.Classical.forall_intro leaf;
          pairs (addresses t x) (R.fixed_pair b k a false j x) (R.fixed_pair b k a true j x) (eps j t x)) in
      FStar.Classical.forall_intro branch;
      D.supported_mono (cuts b k a t) ok (fun x -> G.gap_le (R.by_pair b k a false t j x) (R.by_pair b k a true t j x) (loss x));
      mix (cuts b k a t) (R.by_pair b k a false t j) (R.by_pair b k a true t j) loss;
      R.online_pairs b k a false t j; R.online_pairs b k a true t j) in
  FStar.Classical.forall_intro one;
  sum j (fun t -> D.expect d (R.cell a false t j)) (fun t -> D.expect d (R.cell a true t j))
    (fun t -> D.expect (cuts b k a t) (fun x -> R.pair_sum (addresses t x) (eps j t x)));
  R.partition d a false j; R.partition d a true j

let certificates (#s #t:Type0) (b:N.limits) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (eps:N.setup s -> t -> charges s) (j:nat) (z:N.setup s) =
  let (|pub,k|) = z in D.supported coins (fun rho -> certified b k (f pub rho) j (eps z rho))

let cost_at (#s #t:Type0) (b:N.limits) (coins:N.law t)
  (f:N.public_setup -> t -> N.adversary) (eps:N.setup s -> t -> charges s) (j:nat) (z:N.setup s) =
  let (|pub,k|) = z in D.expect coins (fun rho -> charge b k (f pub rho) j (eps z rho))

let sampled_charge (#s #t:Type0) (b:N.limits) (setup:N.law (N.setup s)) (coins:N.law t)
  (f:N.public_setup -> t -> N.adversary) (eps:N.setup s -> t -> charges s) (j:nat) =
  D.expect setup (cost_at b coins f eps j)

let sampled_index (#s #t:Type0) (b:N.limits) (setup:N.law (N.setup s)) (coins:N.law t)
  (f:N.public_setup -> t -> N.adversary) (eps:N.setup s -> t -> charges s) (j:nat) :
  Lemma (requires D.supported setup (certificates b coins f eps j))
    (ensures G.gap_le (I.per_index b setup coins f false j) (I.per_index b setup coins f true j)
      (sampled_charge b setup coins f eps j)) =
  let outer (z:N.setup s) : Lemma (certificates b coins f eps j z ==> G.gap_le (I.score_at b coins f false j z)
      (I.score_at b coins f true j z) (cost_at b coins f eps j z)) =
    if certificates b coins f eps j z then (
      let (|pub,k|) = z in
      let point bit rho = let a = f pub rho in I.part (T.experiment b k a.act) a bit j in
      let loss rho = charge b k (f pub rho) j (eps z rho) in
      let ok rho = certified b k (f pub rho) j (eps z rho) in
      assert (certificates b coins f eps j (|pub,k|) ==
        D.supported coins (fun rho -> certified b k (f pub rho) j (eps (|pub,k|) rho))) by (FStar.Tactics.trefl ());
      D.supported_mono coins (fun rho -> certified b k (f pub rho) j (eps (|pub,k|) rho)) ok;
      let one rho : Lemma (ok rho ==> G.gap_le (point false rho) (point true rho) (loss rho)) =
        if ok rho then indexed b k (f pub rho) j (eps z rho) in
      FStar.Classical.forall_intro one;
      D.supported_mono coins ok (fun rho -> G.gap_le (point false rho) (point true rho) (loss rho));
      mix coins (point false) (point true) loss;
      let eq bit : Lemma (I.score_at b coins f bit j (|pub,k|) == D.expect coins (point bit)) =
        assert (I.score_at b coins f bit j (|pub,k|) == D.expect coins (fun rho ->
          let a = f pub rho in I.part (T.experiment b k a.act) a bit j)) by (FStar.Tactics.trefl ());
        D.expect_ext coins (point bit) (fun rho -> let a = f pub rho in I.part (T.experiment b k a.act) a bit j) in
      eq false; eq true;
      assert (cost_at b coins f eps j (|pub,k|) == D.expect coins (fun rho -> charge b k (f pub rho) j (eps (|pub,k|) rho))) by (FStar.Tactics.trefl ());
      D.expect_ext coins loss (fun rho -> charge b k (f pub rho) j (eps (|pub,k|) rho))) in
  FStar.Classical.forall_intro outer;
  D.supported_mono setup (certificates b coins f eps j) (fun z -> G.gap_le (I.score_at b coins f false j z)
    (I.score_at b coins f true j z) (cost_at b coins f eps j z));
  mix setup (I.score_at b coins f false j) (I.score_at b coins f true j) (cost_at b coins f eps j);
  I.per_index_expect b setup coins f false j; I.per_index_expect b setup coins f true j
