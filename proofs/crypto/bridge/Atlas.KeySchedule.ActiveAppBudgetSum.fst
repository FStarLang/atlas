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

// Outcomes outside `fine` have probability zero; the bound still holds
// (zero-weight branches contribute nothing).
let rec expect_le_almost (#a:Type0) (d:D.dist a) (f:a -> Tot real) (bad:a -> Tot bool) (b:real) :
  Lemma (requires 0.0R <=. b /\ D.probability d bad == 0.0R /\ (forall x. not (bad x) ==> f x <=. b))
    (ensures D.expect d f <=. b) (decreases d) =
  match d with | D.Abort | D.Return _ -> ()
  | D.Choice l r -> D.probability_bounds l bad; D.probability_bounds r bad;
    expect_le_almost l f bad b; expect_le_almost r f bad b
  | D.Weighted w l r ->
    D.probability_bounds l bad; D.probability_bounds r bad;
    let p = D.weight_value w in
    if w.numerator > 0 then (assert (p >. 0.0R); expect_le_almost l f bad b; assert (p *. D.expect l f <=. p *. b))
    else assert (p == 0.0R);
    if w.numerator < w.denominator then (assert (1.0R -. p >. 0.0R); expect_le_almost r f bad b;
      assert ((1.0R -. p) *. D.expect r f <=. (1.0R -. p) *. b))
    else assert (1.0R -. p == 0.0R)

let violates (#s #v #z:Type0) (m:W.model s v z) (g:z -> Tot nat) (k:nat) (u:z) (out:W.branch m) : bool =
  match out with | Inl u' -> g u' > g u + k | Inr _ -> false

let grows (#s #v #z:Type0) (m:W.model s v z) (g:z -> Tot nat) (k:nat) (u:z) (a:N.action) : prop =
  D.probability (m.W.turn u a) (violates m g k u) == 0.0R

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

let rec sum (#s #v #z:Type0) (m:W.model s v z) (risk:z -> N.action -> Tot real) (g:z -> Tot nat) (c:real) (k:nat)
  (bound:(u:z -> a:N.action -> Lemma (risk u a <=. c *. of_int (g u))))
  (growth:(u:z -> a:N.action -> Lemma (grows m g k u a)))
  (fuel:nat) (u:z) :
  Lemma (requires 0.0R <=. c) (ensures W.budget m risk fuel u <=. below c (of_int k) fuel (of_int (g u))) (decreases fuel) =
  if fuel = 0 then assert (W.budget m risk fuel u == (if fuel = 0 then 0.0R else D.expect (m.W.a (m.W.history (m.W.pc u)))
      (W.spend m risk u (W.budget m risk (fuel-1))))) by (FStar.Tactics.trefl ())
  else (
    [@@FStar.Attributes.inline_let_vc] let upper = W.budget m risk (fuel-1) in
    let kr = of_int k in let gr = of_int (g u) in
    let cap = below c kr (fuel-1) (gr +. kr) in
    below_nonneg c kr (fuel-1) (gr +. kr); below_nonneg c kr fuel gr;
    let one (choice:option N.action) : Lemma (W.spend m risk u upper choice <=. below c kr fuel gr) =
      match choice with | None -> () | Some a ->
        let d = m.W.turn u a in
        let each (out:W.branch m) : Lemma (requires not (violates m g k u out))
            (ensures W.surviving upper out <=. cap) =
          match out with | Inr _ -> () | Inl u' ->
            sum m risk g c k bound growth (fuel-1) u'; below_mono c kr (fuel-1) (of_int (g u')) (gr +. kr) in
        FStar.Classical.forall_intro (FStar.Classical.move_requires each); growth u a;
        expect_le_almost d (W.surviving upper) (violates m g k u) cap;
        bound u a;
        step_arith c kr gr gr (risk u a) (D.expect d (W.surviving upper)) fuel in
    FStar.Classical.forall_intro one;
    [@@FStar.Attributes.inline_let_vc] let choices = m.W.a (m.W.history (m.W.pc u)) in
    D.supported_all choices (fun ch -> W.spend m risk u upper ch <=. below c kr fuel gr);
    expect_le choices (W.spend m risk u upper) (below c kr fuel gr);
    assert (W.budget m risk fuel u == (if fuel = 0 then 0.0R else D.expect (m.W.a (m.W.history (m.W.pc u)))
      (W.spend m risk u (W.budget m risk (fuel-1))))) by (FStar.Tactics.trefl ()))
