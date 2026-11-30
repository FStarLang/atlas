module Atlas.KeySchedule.ActiveAppBudgetSum

// Summing the per-turn risk of a prefix walk. If each turn is charged at
// most c per unit of a potential g (here: the number of protected shares),
// and each synchronized turn grows g by at most k, then n turns cost at most
// n*c*(g + k*n). This is the hybrid sum behind BDEFKK's collision terms.

open FStar.Real
module W = Atlas.KeySchedule.ActiveAppPrefixWalk
module N = Atlas.KeySchedule.ActiveHandshake
module D = SSProve.Distribution

let below (c k:real) (n:nat) (g:real) : real = of_int n *. c *. (g +. k *. of_int n)

let expect_le (#a:Type0) (d:D.dist a) (f:a -> Tot real) (b:real) :
  Lemma (requires 0.0R <=. b /\ D.supported d (fun x -> f x <=. b)) (ensures D.expect d f <=. b) =
  let one (_:a) : real = 1.0R in
  D.supported_mono d (fun x -> f x <=. b) (fun x -> f x <=. b *. one x);
  D.expect_mono d f (fun x -> b *. one x);
  D.expect_scale d b one;
  D.expect_bounds d one

let grows (#s #v #z:Type0) (m:W.model s v z) (g:z -> Tot real) (k:real) (u:z) (a:N.action) : prop =
  D.supported (m.W.turn u a) (fun out -> match out with | Inl u' -> g u' <=. g u +. k | Inr _ -> True)

let step_arith (c k g g' r f:real) (n:pos) :
  Lemma (requires 0.0R <=. c /\ 0.0R <=. k /\ 0.0R <=. g /\ r <=. c *. g /\ f <=. below c k (n-1) (g +. k))
    (ensures r +. f <=. below c k n g) =
  let m = of_int (n-1) in
  assert (of_int n == m +. 1.0R);
  assert (below c k (n-1) (g +. k) == m *. c *. (g +. k *. (m +. 1.0R)));
  assert (below c k n g == (m +. 1.0R) *. c *. (g +. k *. (m +. 1.0R)));
  assert (0.0R <=. c *. (k *. (m +. 1.0R)));
  assert (c *. g <=. c *. (g +. k *. (m +. 1.0R)))

let below_mono (c k:real) (n:nat) (g h:real) :
  Lemma (requires 0.0R <=. c /\ g <=. h) (ensures below c k n g <=. below c k n h) =
  assert (0.0R <=. of_int n *. c);
  assert (of_int n *. c *. (g +. k *. of_int n) <=. of_int n *. c *. (h +. k *. of_int n))

let below_nonneg (c k:real) (n:nat) (g:real) :
  Lemma (requires 0.0R <=. c /\ 0.0R <=. k /\ 0.0R <=. g) (ensures 0.0R <=. below c k n g) =
  assert (0.0R <=. of_int n *. c); assert (0.0R <=. g +. k *. of_int n)

let rec sum (#s #v #z:Type0) (m:W.model s v z) (risk:z -> N.action -> Tot real) (g:z -> Tot real) (c k:real)
  (nonneg:(u:z -> Lemma (0.0R <=. g u)))
  (bound:(u:z -> a:N.action -> Lemma (risk u a <=. c *. g u)))
  (growth:(u:z -> a:N.action -> Lemma (grows m g k u a)))
  (fuel:nat) (u:z) :
  Lemma (requires 0.0R <=. c /\ 0.0R <=. k) (ensures W.budget m risk fuel u <=. below c k fuel (g u)) (decreases fuel) =
  if fuel = 0 then assert (W.budget m risk fuel u == (if fuel = 0 then 0.0R else D.expect (m.W.a (m.W.history (m.W.pc u)))
      (W.spend m risk u (W.budget m risk (fuel-1))))) by (FStar.Tactics.trefl ())
  else (
    [@@FStar.Attributes.inline_let_vc] let upper = W.budget m risk (fuel-1) in
    let cap = below c k (fuel-1) (g u +. k) in
    nonneg u; below_nonneg c k (fuel-1) (g u +. k); below_nonneg c k fuel (g u);
    let one (choice:option N.action) : Lemma (W.spend m risk u upper choice <=. below c k fuel (g u)) =
      match choice with | None -> () | Some a ->
        let d = m.W.turn u a in
        let each (out:W.branch m) : Lemma (requires (match out with | Inl u' -> g u' <=. g u +. k | Inr _ -> True))
            (ensures W.surviving upper out <=. cap) =
          match out with | Inr _ -> () | Inl u' ->
            sum m risk g c k nonneg bound growth (fuel-1) u'; below_mono c k (fuel-1) (g u') (g u +. k) in
        FStar.Classical.forall_intro (FStar.Classical.move_requires each); growth u a;
        D.supported_mono d (fun out -> match out with | Inl u' -> g u' <=. g u +. k | Inr _ -> True)
          (fun out -> W.surviving upper out <=. cap);
        expect_le d (W.surviving upper) cap;
        bound u a;
        step_arith c k (g u) (g u) (risk u a) (D.expect d (W.surviving upper)) fuel in
    FStar.Classical.forall_intro one;
    [@@FStar.Attributes.inline_let_vc] let choices = m.W.a (m.W.history (m.W.pc u)) in
    D.supported_all choices (fun ch -> W.spend m risk u upper ch <=. below c k fuel (g u));
    expect_le choices (W.spend m risk u upper) (below c k fuel (g u));
    assert (W.budget m risk fuel u == (if fuel = 0 then 0.0R else D.expect (m.W.a (m.W.history (m.W.pc u)))
      (W.spend m risk u (W.budget m risk (fuel-1))))) by (FStar.Tactics.trefl ()))
