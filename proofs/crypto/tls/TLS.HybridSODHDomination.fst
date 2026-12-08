module TLS.HybridSODHDomination

(* Generic up-to-abort reasoning for stopped SSProve games.

   [dominated d' d]: every non-negative test has smaller expectation under
   d' than under d (d' is d with some mass removed, e.g. turned into Abort).

   - [gap_of_domination]: if d' is dominated by both d and e, then
     |Pr_d[ev] - Pr_e[ev]| <= (mass d - mass d') + (mass e - mass d').
   - [run_dominated]: pointwise handler domination lifts to whole runs.
   - [run_mass_loss]: if each call loses at most delta mass, a program
     making at most n calls loses at most n * delta.
   Together they discharge "abort on bad event" hops (e.g. KEM decryption
   failure, share collisions) without constructing couplings. *)

open FStar.Real
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module G = SSProve.Game
module QB = SSProve.QueryBound

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let nonneg (#a:Type0) (f:a -> Tot real) : prop = forall x. 0.0R <=. f x

let dominated (#a:Type0) (d' d:D.dist a) : prop =
  forall (f:a -> Tot real). nonneg f ==> D.expect d' f <=. D.expect d f

let rec expect_nonneg (#a:Type0) (d:D.dist a) (f:a -> Tot real)
  : Lemma (requires nonneg f) (ensures 0.0R <=. D.expect d f)
  = match d with
    | D.Return _ | D.Abort -> ()
    | D.Choice l r | D.Weighted _ l r -> expect_nonneg l f; expect_nonneg r f

let rec expect_le_mass (#a:Type0) (d:D.dist a) (f:a -> Tot real)
  : Lemma (requires forall x. f x <=. 1.0R) (ensures D.expect d f <=. D.mass d)
  = match d with
    | D.Return _ | D.Abort -> ()
    | D.Choice l r | D.Weighted _ l r -> expect_le_mass l f; expect_le_mass r f

let mass_le_one (#a:Type0) (d:D.dist a) : Lemma (0.0R <=. D.mass d /\ D.mass d <=. 1.0R)
  = D.expect_bounds d (fun _ -> 1.0R)

(* For 0 <= f <= 1: E_d' f <= E_d f <= E_d' f + (mass d - mass d'). *)
let dominated_unit_test (#a:Type0) (d' d:D.dist a) (f:a -> Tot real)
  : Lemma
      (requires dominated d' d /\ (forall x. 0.0R <=. f x /\ f x <=. 1.0R))
      (ensures D.expect d' f <=. D.expect d f /\
               D.expect d f <=. D.expect d' f +. (D.mass d -. D.mass d'))
  = let g = fun (x:a) -> 1.0R -. f x in
    assert (nonneg f);
    assert (nonneg g);
    D.expect_add d f g;
    D.expect_add d' f g;
    D.expect_ext d (fun x -> f x +. g x) (fun _ -> 1.0R);
    D.expect_ext d' (fun x -> f x +. g x) (fun _ -> 1.0R)

let gap_of_domination (#a:Type0) (d' d e:D.dist a) (event:a -> Tot bool)
  : Lemma
      (requires dominated d' d /\ dominated d' e)
      (ensures G.indistinguishable d e event
        ((D.mass d -. D.mass d') +. (D.mass e -. D.mass d')))
  = dominated_unit_test d' d (D.indicator event);
    dominated_unit_test d' e (D.indicator event)

let dominated_refl (#a:Type0) (d:D.dist a) : Lemma (dominated d d) = ()

let dominated_trans (#a:Type0) (d1 d2 d3:D.dist a)
  : Lemma (requires dominated d1 d2 /\ dominated d2 d3) (ensures dominated d1 d3)
  = ()

let abort_dominated (#a:Type0) (d:D.dist a) : Lemma (dominated D.Abort d)
  = let aux (f:a -> Tot real) : Lemma (nonneg f ==> D.expect D.Abort f <=. D.expect d f)
      = FStar.Classical.move_requires (expect_nonneg d) f in
    FStar.Classical.forall_intro aux

(* Pointwise domination of a handler. *)
let handler_dominated (#q #s:Type0) (#r:q -> Type0) (step' step:E.handler q r s) : prop =
  forall (x:q) (state:s). dominated (step' x state) (step x state)

let rec run_dominated_test (#q #a #s:Type0) (#r:q -> Type0)
  (p:O.code q r a) (step' step:E.handler q r s) (state:s)
  (f:E.result (a & s) -> Tot real)
  : Lemma
      (requires handler_dominated step' step /\ nonneg f)
      (ensures D.expect (E.run p step' state) f <=. D.expect (E.run p step state) f)
      (decreases p)
  = match p with
    | O.Ret _ | O.Fail -> ()
    | O.Flip l r | O.Choose _ l r ->
      run_dominated_test l step' step state f;
      run_dominated_test r step' step state f
    | O.Call x k ->
      let cont' = fun (vs:r x & s) -> E.run (k (fst vs)) step' (snd vs) in
      let cont = fun (vs:r x & s) -> E.run (k (fst vs)) step (snd vs) in
      assert (E.run (O.Call x k) step' state ==
        E.bind (step' x state) (fun vs -> E.run (k (fst vs)) step' (snd vs)))
        by (FStar.Tactics.trefl ());
      assert (E.run (O.Call x k) step state ==
        E.bind (step x state) (fun vs -> E.run (k (fst vs)) step (snd vs)))
        by (FStar.Tactics.trefl ());
      E.expect_bind (step' x state) cont' f;
      E.expect_bind (step x state) cont f;
      let g' = fun (z:E.result (r x & s)) -> match z with
        | E.Win -> f E.Win | E.Normal vs -> D.expect (cont' vs) f in
      let g = fun (z:E.result (r x & s)) -> match z with
        | E.Win -> f E.Win | E.Normal vs -> D.expect (cont vs) f in
      let pointwise (z:E.result (r x & s)) : Lemma (g' z <=. g z /\ 0.0R <=. g z)
        = match z with
          | E.Win -> ()
          | E.Normal vs ->
            run_dominated_test (k (fst vs)) step' step (snd vs) f;
            expect_nonneg (cont vs) f in
      FStar.Classical.forall_intro pointwise;
      D.supported_all (step' x state) (fun z -> g' z <=. g z);
      D.expect_mono (step' x state) g' g;
      assert (nonneg g)

let run_dominated (#q #a #s:Type0) (#r:q -> Type0)
  (p:O.code q r a) (step' step:E.handler q r s) (state:s)
  : Lemma
      (requires handler_dominated step' step)
      (ensures dominated (E.run p step' state) (E.run p step state))
  = let aux (f:E.result (a & s) -> Tot real)
      : Lemma (nonneg f ==> D.expect (E.run p step' state) f <=. D.expect (E.run p step state) f)
      = FStar.Classical.move_requires (run_dominated_test p step' step state) f in
    FStar.Classical.forall_intro aux

let nonneg_product (m:nat) (delta:real)
  : Lemma (requires 0.0R <=. delta) (ensures 0.0R <=. of_int m *. delta)
  = ()

let scale_le (c m:real)
  : Lemma (requires 0.0R <=. c /\ 0.0R <=. m /\ m <=. 1.0R) (ensures c *. m <=. c)
  = ()

let succ_product (m:nat) (delta:real)
  : Lemma (of_int (m+1) *. delta == of_int m *. delta +. delta)
  = ()

let mul_nonneg_nonpos (w x:real)
  : Lemma (requires 0.0R <=. w /\ x <=. 0.0R) (ensures w *. x <=. 0.0R)
  = ()

let convex_le (w a a' b b' x:real)
  : Lemma
      (requires 0.0R <=. w /\ w <=. 1.0R /\ a <=. a' +. x /\ b <=. b' +. x)
      (ensures w *. a +. (1.0R -. w) *. b <=. w *. a' +. (1.0R -. w) *. b' +. x)
  = mul_nonneg_nonpos w (a -. a' -. x);
    mul_nonneg_nonpos (1.0R -. w) (b -. b' -. x)

(* Each call loses at most [delta] mass. *)
let unit_fn (#a:Type0) (_:a) : real = 1.0R

[@@"opaque_to_smt"]
let total_mass (#a:Type0) (d:D.dist a) : real = D.expect d unit_fn

let total_mass_mass (#a:Type0) (d:D.dist a)
  : Lemma (total_mass d == D.mass d)
  = reveal_opaque (`%total_mass) (total_mass #a);
    D.expect_ext d unit_fn (fun _ -> 1.0R)

let per_call_loss (#q #s:Type0) (#r:q -> Type0) (step' step:E.handler q r s) (delta:real) : prop =
  forall (x:q) (state:s). total_mass (step x state) <=. total_mass (step' x state) +. delta

let rec run_mass_loss (#q #a #s:Type0) (#r:q -> Type0)
  (p:O.code q r a) (step' step:E.handler q r s) (delta:real) (n:nat) (state:s)
  : Lemma
      (requires handler_dominated step' step /\ per_call_loss step' step delta /\
        0.0R <=. delta /\ QB.bounded p n)
      (ensures D.mass (E.run p step state) <=. D.mass (E.run p step' state) +. of_int n *. delta)
      (decreases p)
  = match p with
    | O.Ret _ | O.Fail -> ()
    | O.Flip l r ->
      run_mass_loss l step' step delta n state;
      run_mass_loss r step' step delta n state
    | O.Choose w l r ->
      run_mass_loss l step' step delta n state;
      run_mass_loss r step' step delta n state;
      convex_le (D.weight_value w)
        (D.mass (E.run l step state)) (D.mass (E.run l step' state))
        (D.mass (E.run r step state)) (D.mass (E.run r step' state))
        (of_int n *. delta)
    | O.Call x k ->
      let cont' = fun (vs:r x & s) -> E.run (k (fst vs)) step' (snd vs) in
      let cont = fun (vs:r x & s) -> E.run (k (fst vs)) step (snd vs) in
      let one = fun (_:E.result (a & s)) -> 1.0R in
      assert (E.run (O.Call x k) step' state ==
        E.bind (step' x state) (fun vs -> E.run (k (fst vs)) step' (snd vs)))
        by (FStar.Tactics.trefl ());
      assert (E.run (O.Call x k) step state ==
        E.bind (step x state) (fun vs -> E.run (k (fst vs)) step (snd vs)))
        by (FStar.Tactics.trefl ());
      E.expect_bind (step' x state) cont' one;
      E.expect_bind (step x state) cont one;
      let g' = fun (z:E.result (r x & s)) -> match z with
        | E.Win -> 1.0R | E.Normal vs -> D.mass (cont' vs) in
      let g = fun (z:E.result (r x & s)) -> match z with
        | E.Win -> 1.0R | E.Normal vs -> D.mass (cont vs) in
      D.expect_ext (step' x state)
        (fun z -> match z with | E.Win -> one E.Win | E.Normal v -> D.expect (cont' v) one) g';
      D.expect_ext (step x state)
        (fun z -> match z with | E.Win -> one E.Win | E.Normal v -> D.expect (cont v) one) g;
      let c = of_int (n-1) *. delta in
      let pointwise (z:E.result (r x & s))
        : Lemma (0.0R <=. g z /\ g z <=. 1.0R /\ g z <=. g' z +. c)
        = match z with
          | E.Win -> ()
          | E.Normal vs ->
            mass_le_one (cont vs);
            run_mass_loss (k (fst vs)) step' step delta (n-1) (snd vs) in
      FStar.Classical.forall_intro pointwise;
      (* E_h g <= E_h' g + (mass h - mass h') <= E_h' g + delta *)
      dominated_unit_test (step' x state) (step x state) g;
      (* E_h' g <= E_h' (g' + c) = E_h' g' + c * mass h' <= E_h' g' + c *)
      D.supported_all (step' x state) (fun z -> g z <=. g' z +. c);
      D.expect_mono (step' x state) g (fun z -> g' z +. c);
      D.expect_add (step' x state) g' (fun _ -> c);
      D.expect_scale (step' x state) c (fun _ -> 1.0R);
      D.expect_ext (step' x state) (fun _ -> c *. 1.0R) (fun _ -> c);
      mass_le_one (step' x state);
      assert (n > 0);
      nonneg_product (n-1) delta;
      scale_le c (D.mass (step' x state));
      succ_product (n-1) delta;
      assert (total_mass (step x state) <=. total_mass (step' x state) +. delta);
      total_mass_mass (step x state);
      total_mass_mass (step' x state);
      let h = step x state in
      let h' = step' x state in
      assert (D.mass h <=. D.mass h' +. delta);
      assert (D.expect h g <=. D.expect h' g +. delta);
      assert (D.expect h' g <=. D.expect h' g' +. c);
      assert (D.mass (E.run (O.Call x k) step state) == D.expect h g);
      assert (D.mass (E.run (O.Call x k) step' state) == D.expect h' g')

(* Observation-level consequences. *)
let observe_dominated (#q #s:Type0) (#r:q -> Type0)
  (p:O.code q r bool) (step' step:E.handler q r s) (state:s) (on_win:bool)
  : Lemma
      (requires handler_dominated step' step)
      (ensures dominated (E.observe p step' (D.Return state) on_win)
                         (E.observe p step (D.Return state) on_win))
  = let aux (f:bool -> Tot real)
      : Lemma (requires nonneg f) (ensures
          D.expect (E.observe p step' (D.Return state) on_win) f <=.
          D.expect (E.observe p step (D.Return state) on_win) f)
      = E.observe_return p step' state on_win;
        E.observe_return p step state on_win;
        D.expect_map (E.run p step' state) (E.resolve on_win) f;
        D.expect_map (E.run p step state) (E.resolve on_win) f;
        let g = fun (x:E.result (bool & s)) -> f (E.resolve on_win x) in
        let pos (x:E.result (bool & s)) : Lemma (0.0R <=. g x) =
          match x with
          | E.Win -> assert (0.0R <=. f on_win)
          | E.Normal (b,_) -> assert (0.0R <=. f b) in
        FStar.Classical.forall_intro pos;
        run_dominated_test p step' step state g in
    FStar.Classical.forall_intro (FStar.Classical.move_requires aux)

let observe_mass (#q #s:Type0) (#r:q -> Type0)
  (p:O.code q r bool) (step:E.handler q r s) (state:s) (on_win:bool)
  : Lemma (D.mass (E.observe p step (D.Return state) on_win) == D.mass (E.run p step state))
  = E.observe_return p step state on_win;
    D.expect_map (E.run p step state) (E.resolve on_win) (fun _ -> 1.0R)

(* Up-to-abort hop: [step'] is [step] with bad outcomes turned into
   aborts (losing at most delta per call), and [step'] is also dominated
   by a second handler [other].  Then the two original games differ by at
   most the total aborted mass on each side. *)
let up_to_abort (#q #s:Type0) (#r:q -> Type0)
  (p:O.code q r bool) (step' step other:E.handler q r s) (state:s) (on_win:bool)
  (delta delta':real) (n:nat)
  : Lemma
      (requires handler_dominated step' step /\ handler_dominated step' other /\
        per_call_loss step' step delta /\ per_call_loss step' other delta' /\
        0.0R <=. delta /\ 0.0R <=. delta' /\ QB.bounded p n)
      (ensures G.indistinguishable
        (E.observe p step (D.Return state) on_win)
        (E.observe p other (D.Return state) on_win)
        (fun b -> b) (of_int n *. delta +. of_int n *. delta'))
  = observe_dominated p step' step state on_win;
    observe_dominated p step' other state on_win;
    observe_mass p step' state on_win;
    observe_mass p step state on_win;
    observe_mass p other state on_win;
    run_mass_loss p step' step delta n state;
    run_mass_loss p step' other delta' n state;
    gap_of_domination (E.observe p step' (D.Return state) on_win)
      (E.observe p step (D.Return state) on_win)
      (E.observe p other (D.Return state) on_win) (fun b -> b)

(* One-sided version: d' is d with some mass removed. *)
let gap_of_removal (#a:Type0) (d' d:D.dist a) (event:a -> Tot bool)
  : Lemma
      (requires dominated d' d)
      (ensures G.indistinguishable d d' event (D.mass d -. D.mass d'))
  = dominated_unit_test d' d (D.indicator event)

(* Up-to-abort for a linked implementation: if the lifted handler of [impl']
   is dominated by that of [impl] and loses at most delta per call, then
   for an adversary making at most n calls the observed games differ by at
   most n * delta. *)
let linked_removal (#q #q' #s:Type0) (#r:q -> Type0) (#r':q' -> Type0)
  (p:O.code q r bool) (impl' impl:(x:q -> O.code q' r' (r x)))
  (step:E.handler q' r' s) (state:s) (on_win:bool) (delta:real) (n:nat)
  : Lemma
      (requires
        handler_dominated (fun x st -> E.run (impl' x) step st) (fun x st -> E.run (impl x) step st) /\
        per_call_loss (fun x st -> E.run (impl' x) step st) (fun x st -> E.run (impl x) step st) delta /\
        0.0R <=. delta /\ QB.bounded p n)
      (ensures G.indistinguishable
        (E.observe (O.link p impl) step (D.Return state) on_win)
        (E.observe (O.link p impl') step (D.Return state) on_win)
        (fun b -> b) (of_int n *. delta))
  = let h' : E.handler q r s = fun x st -> E.run (impl' x) step st in
    let h : E.handler q r s = fun x st -> E.run (impl x) step st in
    E.observe_link p impl step state on_win (D.indicator (fun b -> b));
    E.observe_link p impl' step state on_win (D.indicator (fun b -> b));
    observe_dominated p h' h state on_win;
    observe_mass p h' state on_win;
    observe_mass p h state on_win;
    run_mass_loss p h' h delta n state;
    gap_of_removal (E.observe p h' (D.Return state) on_win)
      (E.observe p h (D.Return state) on_win) (fun b -> b)
