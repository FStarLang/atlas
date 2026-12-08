module TLS.HybridSODHPotential

(* Up-to-abort with a state-dependent loss (a potential).

   [run_mass_loss] in TLS.HybridSODHDomination charges a fixed delta per
   call.  For average-case KEM correctness the loss of a call depends on
   the (random) keys generated so far, so we charge it against a potential
   [phi] of the state: a call may lose at most [phi st] mass, and may grow
   the potential by at most [delta] in expectation.  A program making at
   most n calls from state st then loses at most

     bnd phi delta n st = n * (phi st + n * delta).

   From an initial state with phi = 0 this is n^2 * delta. *)

open FStar.Real
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module QB = SSProve.QueryBound
module Dom = TLS.HybridSODHDomination

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let nonneg_fn (#s:Type0) (phi:s -> Tot real) : prop = forall st. 0.0R <=. phi st

let bnd (#s:Type0) (phi:s -> Tot real) (delta:real) (m:nat) (st:s) : real =
  of_int m *. (phi st +. of_int m *. delta)

let prod_nonneg (a b:real)
  : Lemma (requires 0.0R <=. a /\ 0.0R <=. b) (ensures 0.0R <=. a *. b) = ()

let bnd_nonneg (#s:Type0) (phi:s -> Tot real) (delta:real) (m:nat) (st:s)
  : Lemma (requires 0.0R <=. phi st /\ 0.0R <=. delta) (ensures 0.0R <=. bnd phi delta m st)
  = prod_nonneg (of_int m) delta;
    prod_nonneg (of_int m) (phi st +. of_int m *. delta)

let inv_at (#a #s:Type0) (inv:s -> prop) (z:E.result (a & s)) : prop =
  match z with E.Win -> True | E.Normal vs -> inv (snd vs)

let bound_at (#a #s:Type0) (phi:s -> Tot real) (delta:real) (m:nat) (z:E.result (a & s)) : real =
  match z with E.Win -> 0.0R | E.Normal vs -> bnd phi delta m (snd vs)

let cont_ok (#a #s:Type0) (inv:s -> prop) (phi:s -> Tot real) (delta:real) (m:nat)
  (g g':E.result (a & s) -> Tot real) : prop =
  forall z. 0.0R <=. g z /\ g z <=. 1.0R /\ 0.0R <=. g' z /\
    (inv_at inv z ==> g z <=. g' z +. bound_at phi delta m z)

(* Per-call condition. *)
let potential_step (#q #s:Type0) (#r:q -> Type0) (step' step:E.handler q r s)
  (inv:s -> prop) (phi:s -> Tot real) (delta:real) : prop =
  forall (x:q) (st:s) (m:nat) (g g':E.result (r x & s) -> Tot real).
    (inv st /\ cont_ok inv phi delta m g g') ==>
    D.expect (step x st) g <=. D.expect (step' x st) g' +. bnd phi delta (m+1) st

let use_step (#q #s:Type0) (#r:q -> Type0) (step' step:E.handler q r s)
  (inv:s -> prop) (phi:s -> Tot real) (delta:real)
  (x:q) (st:s) (m:nat) (g g':E.result (r x & s) -> Tot real)
  : Lemma (requires potential_step step' step inv phi delta /\ inv st /\ cont_ok inv phi delta m g g')
      (ensures D.expect (step x st) g <=. D.expect (step' x st) g' +. bnd phi delta (m+1) st)
  = ()

let bnd_succ (#s:Type0) (phi:s -> Tot real) (delta:real) (n:nat) (st:s)
  : Lemma (requires n > 0) (ensures bnd phi delta ((n-1)+1) st == bnd phi delta n st)
  = ()

let rec potential_loss (#q #a #s:Type0) (#r:q -> Type0)
  (p:O.code q r a) (step' step:E.handler q r s)
  (inv:s -> prop) (phi:s -> Tot real) (delta:real) (n:nat) (st:s)
  : Lemma
      (requires potential_step step' step inv phi delta /\ nonneg_fn phi /\ 0.0R <=. delta /\
        inv st /\ QB.bounded p n)
      (ensures D.mass (E.run p step st) <=. D.mass (E.run p step' st) +. bnd phi delta n st)
      (decreases p)
  = bnd_nonneg phi delta n st;
    match p with
    | O.Ret _ | O.Fail -> ()
    | O.Flip l r ->
      potential_loss l step' step inv phi delta n st;
      potential_loss r step' step inv phi delta n st
    | O.Choose w l r ->
      potential_loss l step' step inv phi delta n st;
      potential_loss r step' step inv phi delta n st;
      Dom.convex_le (D.weight_value w)
        (D.mass (E.run l step st)) (D.mass (E.run l step' st))
        (D.mass (E.run r step st)) (D.mass (E.run r step' st))
        (bnd phi delta n st)
    | O.Call x k ->
      let cont' = fun (vs:r x & s) -> E.run (k (fst vs)) step' (snd vs) in
      let cont = fun (vs:r x & s) -> E.run (k (fst vs)) step (snd vs) in
      let one = fun (_:E.result (a & s)) -> 1.0R in
      assert (E.run (O.Call x k) step' st ==
        E.bind (step' x st) (fun vs -> E.run (k (fst vs)) step' (snd vs)))
        by (FStar.Tactics.trefl ());
      assert (E.run (O.Call x k) step st ==
        E.bind (step x st) (fun vs -> E.run (k (fst vs)) step (snd vs)))
        by (FStar.Tactics.trefl ());
      E.expect_bind (step' x st) cont' one;
      E.expect_bind (step x st) cont one;
      let g' = fun (z:E.result (r x & s)) -> match z with
        | E.Win -> 1.0R | E.Normal vs -> D.mass (cont' vs) in
      let g = fun (z:E.result (r x & s)) -> match z with
        | E.Win -> 1.0R | E.Normal vs -> D.mass (cont vs) in
      D.expect_ext (step' x st)
        (fun z -> match z with | E.Win -> one E.Win | E.Normal v -> D.expect (cont' v) one) g';
      D.expect_ext (step x st)
        (fun z -> match z with | E.Win -> one E.Win | E.Normal v -> D.expect (cont v) one) g;
      let pointwise (z:E.result (r x & s))
        : Lemma (0.0R <=. g z /\ g z <=. 1.0R /\ 0.0R <=. g' z /\
            (inv_at inv z ==> g z <=. g' z +. bound_at phi delta (n-1) z))
        = match z with
          | E.Win -> ()
          | E.Normal vs ->
            Dom.mass_le_one (cont vs);
            Dom.mass_le_one (cont' vs);
            FStar.Classical.move_requires
              (potential_loss (k (fst vs)) step' step inv phi delta (n-1)) (snd vs) in
      FStar.Classical.forall_intro pointwise;
      assert (cont_ok inv phi delta (n-1) g g');
      use_step step' step inv phi delta x st (n-1) g g';
      bnd_succ phi delta n st

(* ---------------------------------------------------------------------- *)
(* Helpers for proving [potential_step].                                    *)

let add_split (#a:Type0) (d:D.dist a) (f g h:a -> Tot real)
  : Lemma (requires forall x. f x == g x +. h x)
      (ensures D.expect d f == D.expect d g +. D.expect d h)
  = D.expect_add d g h;
    D.expect_ext d f (fun x -> g x +. h x)

let scale_split (#a:Type0) (d:D.dist a) (f g:a -> Tot real) (c:real)
  : Lemma (requires forall x. f x == c *. g x)
      (ensures D.expect d f == c *. D.expect d g)
  = D.expect_scale d c g;
    D.expect_ext d f (fun x -> c *. g x)

let const_fn (#a:Type0) (c:real) (_:a) : real = c

let expect_const (#a:Type0) (d:D.dist a) (c:real)
  : Lemma (requires 0.0R <=. c) (ensures D.expect d (const_fn c) <=. c /\ 0.0R <=. D.expect d (const_fn c))
  = scale_split d (const_fn c) (fun _ -> 1.0R) c;
    Dom.mass_le_one d;
    Dom.scale_le c (D.mass d)

let mono_on (#a:Type0) (d:D.dist a) (p:a -> prop) (f g:a -> Tot real)
  : Lemma (requires D.supported d p /\ (forall x. p x ==> f x <=. g x))
      (ensures D.expect d f <=. D.expect d g)
  = D.supported_mono d p (fun x -> f x <=. g x);
    D.expect_mono d f g

let mono_all (#a:Type0) (d:D.dist a) (f g:a -> Tot real)
  : Lemma (requires forall x. f x <=. g x) (ensures D.expect d f <=. D.expect d g)
  = D.supported_all d (fun x -> f x <=. g x);
    D.expect_mono d f g

let phi_at (#a #s:Type0) (phi:s -> Tot real) (z:E.result (a & s)) : real =
  match z with E.Win -> 0.0R | E.Normal vs -> phi (snd vs)

let grow_rest (#a #s:Type0) (phi:s -> Tot real) (delta:real) (m:nat) (z:E.result (a & s)) : real =
  of_int m *. phi_at phi z +. of_int m *. of_int m *. delta

let grow_fn (#a #s:Type0) (g':E.result (a & s) -> Tot real) (phi:s -> Tot real) (delta:real) (m:nat)
  (z:E.result (a & s)) : real =
  g' z +. grow_rest phi delta m z

let bnd_arith (p e delta m:real)
  : Lemma (requires 0.0R <=. p /\ 0.0R <=. delta /\ 0.0R <=. m /\ e <=. p +. delta)
      (ensures m *. e +. m *. m *. delta <=. (m +. 1.0R) *. (p +. (m +. 1.0R) *. delta))
  = assert (m *. e <=. m *. (p +. delta));
    assert ((m +. 1.0R) *. (p +. (m +. 1.0R) *. delta) ==
      m *. p +. p +. m *. m *. delta +. 2.0R *. m *. delta +. delta)

(* A call whose two sides are the same distribution, growing the potential
   by at most delta in expectation. *)
let same_growth (#a #s:Type0) (d:D.dist (E.result (a & s))) (inv:s -> prop)
  (phi:s -> Tot real) (delta:real) (m:nat) (g g':E.result (a & s) -> Tot real) (st:s)
  : Lemma
      (requires cont_ok inv phi delta m g g' /\ D.supported d (inv_at inv) /\
        nonneg_fn phi /\ 0.0R <=. delta /\ 0.0R <=. phi st /\
        D.expect d (phi_at phi) <=. phi st +. delta)
      (ensures D.expect d g <=. D.expect d g' +. bnd phi delta (m+1) st)
  = let c = of_int m *. of_int m *. delta in
    prod_nonneg (of_int m) (of_int m);
    prod_nonneg (of_int m *. of_int m) delta;
    let pw (z:E.result (a & s))
      : Lemma (inv_at inv z ==> g z <=. grow_fn g' phi delta m z) =
      match z with
      | E.Win -> ()
      | E.Normal vs -> assert (bnd phi delta m (snd vs) == grow_rest phi delta m z) in
    FStar.Classical.forall_intro pw;
    mono_on d (inv_at inv) g (grow_fn g' phi delta m);
    add_split d (grow_fn g' phi delta m) g' (grow_rest phi delta m);
    add_split d (grow_rest phi delta m) (fun z -> of_int m *. phi_at phi z) (const_fn c);
    scale_split d (fun z -> of_int m *. phi_at phi z) (phi_at phi) (of_int m);
    expect_const d c;
    bnd_arith (phi st) (D.expect d (phi_at phi)) delta (of_int m)

(* A call that loses mass on a bad event of probability at most phi st,
   without changing the potential. *)
let bad_growth (#c:Type0) (d:D.dist c) (f f' bad:c -> Tot real) (b:real)
  : Lemma (requires (forall x. f x <=. f' x +. bad x +. b) /\ 0.0R <=. b)
      (ensures D.expect d f <=. D.expect d f' +. D.expect d bad +. b)
  = mono_all d f (fun x -> (f' x +. bad x) +. const_fn b x);
    add_split d (fun x -> (f' x +. bad x) +. const_fn b x) (fun x -> f' x +. bad x) (const_fn b);
    add_split d (fun x -> f' x +. bad x) f' bad;
    expect_const d b

let bnd_step (#s:Type0) (phi:s -> Tot real) (delta:real) (m:nat) (st:s)
  : Lemma (requires 0.0R <=. phi st /\ 0.0R <=. delta)
      (ensures phi st +. bnd phi delta m st <=. bnd phi delta (m+1) st)
  = prod_nonneg (of_int m) delta;
    assert (bnd phi delta (m+1) st ==
      of_int m *. phi st +. phi st +. of_int m *. of_int m *. delta +. 2.0R *. of_int m *. delta +. delta);
    assert (bnd phi delta m st == of_int m *. phi st +. of_int m *. of_int m *. delta)
