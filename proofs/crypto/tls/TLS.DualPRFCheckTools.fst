module TLS.DualPRFCheckTools

(* Generic tools for TLS.DualPRFCheckReduction.

   - [stops_run]: identical-until-win (SSProve.Stopping.run) with an
     invariant preserved by the stopped handler.
   - [win_extra]: if each call of [t] wins at most [delta] more often than
     the matching call of [t'] (uniformly over continuations), then a
     program making at most n calls wins at most n * delta more often.
   - [win_bound]: if each call wins with probability at most [delta], a
     program making at most n calls wins with probability at most n * delta.
   - [mem_prob]: a uniform w-bit string hits a given list of strings with
     probability at most (length list) * 2^-w. *)

open FStar.Real
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module ST = SSProve.Stopping
module QB = SSProve.QueryBound
module Hoare = SSProve.Hoare
module W = SSProve.Word
module Pot = TLS.HybridSODHPotential
module Dom = TLS.HybridSODHDomination

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let win_ind (#a:Type0) (x:E.result a) : real = if E.Win? x then 1.0R else 0.0R

let pwin (#a:Type0) (d:D.dist (E.result a)) : real = D.expect d win_ind

let pwin_bounds (#a:Type0) (d:D.dist (E.result a))
  : Lemma (0.0R <=. pwin d /\ pwin d <=. 1.0R)
  = D.expect_bounds d win_ind

(* ---------------------------------------------------------------------- *)
(* Stopping with an invariant.                                             *)

let post_inv (#a #s:Type0) (inv:s -> prop) (x:E.result (a & s)) : prop =
  match x with E.Win -> True | E.Normal vs -> inv (snd vs)

let rec stops_run (#q #a #s:Type0) (#r:q -> Type0)
  (program:O.code q r a) (left right:E.handler q r s) (inv:s -> prop)
  (law:(request:q -> state:s -> Lemma (requires inv state)
    (ensures ST.stops (left request state) (right request state) /\
      D.supported (right request state) (post_inv #(r request) inv))))
  (state:s)
  : Lemma (requires inv state)
      (ensures ST.stops (E.run program left state) (E.run program right state))
      (decreases program)
  = let per_test (f:ST.test (a & s)) : Lemma
      (D.expect (E.run program right state) (ST.resolve f 0.0R) <=. D.expect (E.run program left state) f /\
        D.expect (E.run program left state) f <=. D.expect (E.run program right state) (ST.resolve f 1.0R))
      = match program with
        | O.Ret _ | O.Fail -> ST.self (E.run program left state); ST.at (E.run program left state) (E.run program left state) f
        | O.Flip p1 p2 ->
          stops_run p1 left right inv law state;
          stops_run p2 left right inv law state;
          ST.choice (E.run p1 left state) (E.run p2 left state) (E.run p1 right state) (E.run p2 right state);
          ST.at (E.run program left state) (E.run program right state) f
        | O.Choose w p1 p2 ->
          stops_run p1 left right inv law state;
          stops_run p2 left right inv law state;
          ST.weighted w (E.run p1 left state) (E.run p2 left state) (E.run p1 right state) (E.run p2 right state);
          ST.at (E.run program left state) (E.run program right state) f
        | O.Call request cont ->
          assert (E.run (O.Call request cont) left state ==
            E.bind (left request state) (fun xs -> E.run (cont (fst xs)) left (snd xs)))
            by (FStar.Tactics.trefl ());
          assert (E.run (O.Call request cont) right state ==
            E.bind (right request state) (fun xs -> E.run (cont (fst xs)) right (snd xs)))
            by (FStar.Tactics.trefl ());
          let next = fun (x:E.result (r request & s)) -> match x with
            | E.Win -> f E.Win
            | E.Normal (value,state') -> D.expect (E.run (cont value) left state') f in
          let bounded (x:E.result (r request & s)) : Lemma (0.0R <=. next x /\ next x <=. 1.0R)
            = match x with
              | E.Win -> ()
              | E.Normal (value,state') -> D.expect_bounds (E.run (cont value) left state') f in
          FStar.Classical.forall_intro bounded;
          law request state;
          assert (D.expect (right request state) (ST.resolve next 0.0R) <=. D.expect (left request state) next /\
            D.expect (left request state) next <=. D.expect (right request state) (ST.resolve next 1.0R));
          let low = fun (x:E.result (r request & s)) -> match x with
            | E.Win -> 0.0R
            | E.Normal (value,state') -> D.expect (E.run (cont value) right state') (ST.resolve f 0.0R) in
          let high = fun (x:E.result (r request & s)) -> match x with
            | E.Win -> 1.0R
            | E.Normal (value,state') -> D.expect (E.run (cont value) right state') (ST.resolve f 1.0R) in
          let per_value (x:E.result (r request & s)) : Lemma
            (requires post_inv #(r request) inv x)
            (ensures low x <=. ST.resolve next 0.0R x /\ ST.resolve next 1.0R x <=. high x)
            = match x with
              | E.Win -> ()
              | E.Normal (value,state') -> stops_run (cont value) left right inv law state' in
          FStar.Classical.forall_intro (FStar.Classical.move_requires per_value);
          Pot.mono_on (right request state) (post_inv #(r request) inv) low (ST.resolve next 0.0R);
          Pot.mono_on (right request state) (post_inv #(r request) inv) (ST.resolve next 1.0R) high;
          E.expect_bind (left request state) (fun xs -> E.run (cont (fst xs)) left (snd xs)) f;
          E.expect_bind (right request state) (fun xs -> E.run (cont (fst xs)) right (snd xs)) (ST.resolve f 0.0R);
          E.expect_bind (right request state) (fun xs -> E.run (cont (fst xs)) right (snd xs)) (ST.resolve f 1.0R);
          D.expect_ext (left request state)
            (fun x -> match x with | E.Win -> f E.Win
             | E.Normal xs -> D.expect (E.run (cont (fst xs)) left (snd xs)) f) next;
          D.expect_ext (right request state)
            (fun x -> match x with | E.Win -> ST.resolve f 0.0R E.Win
             | E.Normal xs -> D.expect (E.run (cont (fst xs)) right (snd xs)) (ST.resolve f 0.0R)) low;
          D.expect_ext (right request state)
            (fun x -> match x with | E.Win -> ST.resolve f 1.0R E.Win
             | E.Normal xs -> D.expect (E.run (cont (fst xs)) right (snd xs)) (ST.resolve f 1.0R)) high in
    FStar.Classical.forall_intro per_test

(* ---------------------------------------------------------------------- *)
(* Win accounting.                                                         *)

let const_le (#a:Type0) (d:D.dist a) (g g':a -> Tot real) (c:real) (p:a -> prop)
  : Lemma (requires D.supported d p /\ 0.0R <=. c /\ (forall x. p x ==> g x <=. g' x +. c))
      (ensures D.expect d g <=. D.expect d g' +. c)
  = Pot.mono_on d p g (fun x -> g' x +. c);
    D.expect_add d g' (Pot.const_fn c);
    D.expect_ext d (fun x -> g' x +. c) (fun x -> g' x +. Pot.const_fn c x);
    Pot.expect_const d c

let call_win (#q #a #s:Type0) (#r:q -> Type0) (x:q) (k:r x -> O.code q r a)
  (t:E.handler q r s) (st:s)
  : Lemma (pwin (E.run (O.Call x k) t st) ==
      D.expect (t x st) (fun o -> match o with
        | E.Win -> 1.0R
        | E.Normal v -> pwin (E.run (k (fst v)) t (snd v))))
  = assert (E.run (O.Call x k) t st ==
      E.bind (t x st) (fun ys -> E.run (k (fst ys)) t (snd ys)))
      by (FStar.Tactics.trefl ());
    E.expect_bind (t x st) (fun ys -> E.run (k (fst ys)) t (snd ys)) win_ind;
    D.expect_ext (t x st)
      (fun o -> match o with
        | E.Win -> win_ind #(a & s) E.Win
        | E.Normal v -> D.expect (E.run (k (fst v)) t (snd v)) win_ind)
      (fun o -> match o with
        | E.Win -> 1.0R
        | E.Normal v -> pwin (E.run (k (fst v)) t (snd v)))

let weighted_le (w:D.weight) (x y c:real)
  : Lemma (requires x <=. c /\ y <=. c)
      (ensures D.weight_value w *. x +. (1.0R -. D.weight_value w) *. y <=. c)
  = let v = D.weight_value w in
    assert (v *. x <=. v *. c);
    assert ((1.0R -. v) *. y <=. (1.0R -. v) *. c)

let weighted_le2 (w:D.weight) (x y x' y' c:real)
  : Lemma (requires x <=. x' +. c /\ y <=. y' +. c)
      (ensures D.weight_value w *. x +. (1.0R -. D.weight_value w) *. y <=.
        (D.weight_value w *. x' +. (1.0R -. D.weight_value w) *. y') +. c)
  = let v = D.weight_value w in
    assert (v *. x <=. v *. (x' +. c));
    assert ((1.0R -. v) *. y <=. (1.0R -. v) *. (y' +. c))

let nat_step (n:pos) (delta:real) : Lemma (of_int (n-1) *. delta +. delta == of_int n *. delta) = ()

let rec win_bound (#q #a #s:Type0) (#r:q -> Type0)
  (p:O.code q r a) (t:E.handler q r s) (inv:nat -> s -> prop) (delta:real)
  (law:(x:q -> b:nat -> st:s -> Lemma (requires inv (b+1) st)
    (ensures pwin (t x st) <=. delta /\ D.supported (t x st) (post_inv #(r x) (inv b)))))
  (n:nat) (st:s)
  : Lemma (requires QB.bounded p n /\ inv n st /\ 0.0R <=. delta)
      (ensures pwin (E.run p t st) <=. of_int n *. delta)
      (decreases p)
  = match p with
    | O.Ret _ | O.Fail -> ()
    | O.Flip l r' ->
      win_bound l t inv delta law n st;
      win_bound r' t inv delta law n st;
      assert (E.run (O.Flip l r') t st == D.Choice (E.run l t st) (E.run r' t st)) by (FStar.Tactics.trefl ())
    | O.Choose w l r' ->
      win_bound l t inv delta law n st;
      win_bound r' t inv delta law n st;
      assert (E.run (O.Choose w l r') t st == D.Weighted w (E.run l t st) (E.run r' t st)) by (FStar.Tactics.trefl ());
      weighted_le w (pwin (E.run l t st)) (pwin (E.run r' t st)) (of_int n *. delta)
    | O.Call x k ->
      let b : nat = n - 1 in
      law x b st;
      call_win x k t st;
      let g = fun (o:E.result (r x & s)) -> match o with
        | E.Win -> 1.0R
        | E.Normal v -> pwin (E.run (k (fst v)) t (snd v)) in
      Pot.prod_nonneg (of_int b) delta;
      let per (o:E.result (r x & s)) : Lemma (requires post_inv #(r x) (inv b) o)
        (ensures g o <=. win_ind o +. of_int b *. delta)
        = match o with
          | E.Win -> ()
          | E.Normal v -> win_bound (k (fst v)) t inv delta law b (snd v) in
      FStar.Classical.forall_intro (FStar.Classical.move_requires per);
      const_le (t x st) g win_ind (of_int b *. delta) (post_inv #(r x) (inv b));
      nat_step n delta

let rec win_extra (#q #a #s:Type0) (#r:q -> Type0)
  (p:O.code q r a) (t t':E.handler q r s) (inv:nat -> s -> prop) (delta:real)
  (law:(x:q -> b:nat -> st:s -> f:ST.test (r x & s) -> Lemma (requires inv (b+1) st)
    (ensures D.expect (t x st) (ST.resolve f 1.0R) <=. D.expect (t' x st) (ST.resolve f 1.0R) +. delta /\
      D.supported (t x st) (post_inv #(r x) (inv b)))))
  (n:nat) (st:s)
  : Lemma (requires QB.bounded p n /\ inv n st /\ 0.0R <=. delta)
      (ensures pwin (E.run p t st) <=. pwin (E.run p t' st) +. of_int n *. delta)
      (decreases p)
  = match p with
    | O.Ret _ | O.Fail -> ()
    | O.Flip l r' ->
      win_extra l t t' inv delta law n st;
      win_extra r' t t' inv delta law n st;
      assert (E.run (O.Flip l r') t st == D.Choice (E.run l t st) (E.run r' t st)) by (FStar.Tactics.trefl ());
      assert (E.run (O.Flip l r') t' st == D.Choice (E.run l t' st) (E.run r' t' st)) by (FStar.Tactics.trefl ())
    | O.Choose w l r' ->
      win_extra l t t' inv delta law n st;
      win_extra r' t t' inv delta law n st;
      assert (E.run (O.Choose w l r') t st == D.Weighted w (E.run l t st) (E.run r' t st)) by (FStar.Tactics.trefl ());
      assert (E.run (O.Choose w l r') t' st == D.Weighted w (E.run l t' st) (E.run r' t' st)) by (FStar.Tactics.trefl ());
      weighted_le2 w (pwin (E.run l t st)) (pwin (E.run r' t st))
        (pwin (E.run l t' st)) (pwin (E.run r' t' st)) (of_int n *. delta)
    | O.Call x k ->
      let b : nat = n - 1 in
      call_win x k t st;
      call_win x k t' st;
      let g = fun (o:E.result (r x & s)) -> match o with
        | E.Win -> 1.0R
        | E.Normal v -> pwin (E.run (k (fst v)) t (snd v)) in
      let g' = fun (o:E.result (r x & s)) -> match o with
        | E.Win -> 1.0R
        | E.Normal v -> pwin (E.run (k (fst v)) t' (snd v)) in
      let fb (o:E.result (r x & s)) : Lemma (0.0R <=. g' o /\ g' o <=. 1.0R)
        = match o with E.Win -> () | E.Normal v -> pwin_bounds (E.run (k (fst v)) t' (snd v)) in
      FStar.Classical.forall_intro fb;
      let f : ST.test (r x & s) = g' in
      law x b st f;
      D.expect_ext (t x st) (ST.resolve f 1.0R) g';
      D.expect_ext (t' x st) (ST.resolve f 1.0R) g';
      Pot.prod_nonneg (of_int b) delta;
      let per (o:E.result (r x & s)) : Lemma (requires post_inv #(r x) (inv b) o)
        (ensures g o <=. g' o +. of_int b *. delta)
        = match o with
          | E.Win -> ()
          | E.Normal v -> win_extra (k (fst v)) t t' inv delta law b (snd v) in
      FStar.Classical.forall_intro (FStar.Classical.move_requires per);
      const_le (t x st) g g' (of_int b *. delta) (post_inv #(r x) (inv b));
      nat_step n delta

(* ---------------------------------------------------------------------- *)
(* Uniform strings.                                                         *)

let zero_expect (#a:Type0) (d:D.dist a) (f:a -> Tot real)
  : Lemma (requires forall x. f x == 0.0R) (ensures D.expect d f == 0.0R)
  = D.expect_scale d 0.0R (fun _ -> 1.0R);
    D.expect_ext d f (fun x -> 0.0R *. 1.0R)

let point_prob (w:nat) (k0:secret)
  : Lemma (D.probability (uniform w) (fun k -> k = k0) <=. W.point_mass w)
  = W.point_mass_bounds w;
    D.expect_map #(W.word w) #secret (W.uniform w) (fun x -> x) (D.indicator (fun k -> k = k0));
    if L.length k0 = w then (
      let t : W.word w = k0 in
      W.uniform_point #w t;
      D.expect_ext (W.uniform w) (fun x -> D.indicator #secret (fun k -> k = k0) x)
        (D.indicator #(W.word w) (fun x -> x = t))
    ) else
      zero_expect (W.uniform w) (fun x -> D.indicator #secret (fun k -> k = k0) x)

let rec mem_prob (w:nat) (keys:list secret)
  : Lemma (ensures D.probability (uniform w) (fun k -> L.mem k keys) <=.
      of_int (L.length keys) *. W.point_mass w)
      (decreases keys)
  = match keys with
    | [] -> zero_expect (uniform w) (D.indicator (fun k -> L.mem k keys))
    | k0::rest ->
      mem_prob w rest;
      point_prob w k0;
      D.expect_add (uniform w) (D.indicator (fun k -> k = k0)) (D.indicator (fun k -> L.mem k rest));
      Pot.mono_all (uniform w) (D.indicator (fun k -> L.mem k keys))
        (fun k -> D.indicator (fun k -> k = k0) k +. D.indicator (fun k -> L.mem k rest) k)

let rec point_mass_pow (n:nat)
  : Lemma (ensures W.point_mass n *. of_int (pow2 n) == 1.0R) (decreases n)
  = if n = 0 then ()
    else (
      point_mass_pow (n-1);
      assert (pow2 n == 2 * pow2 (n-1));
      assert (of_int (pow2 n) == 2.0R *. of_int (pow2 (n-1)))
    )

(* ---------------------------------------------------------------------- *)
(* Observed probabilities.                                                  *)

let vprob (#q #s:Type0) (#r:q -> Type0) (adv:O.code q r bool) (h:E.handler q r s) (y:s) (w:bool)
  : real = D.probability (E.observe adv h (D.Return y) w) (fun b -> b)

let vprob_run (#q #s:Type0) (#r:q -> Type0) (adv:O.code q r bool) (h:E.handler q r s) (y:s) (w:bool)
  : Lemma (vprob adv h y w == D.expect (E.run adv h y) (fun z -> D.indicator (fun b -> b) (E.resolve w z)))
  = E.observe_return adv h y w;
    D.expect_map (E.run adv h y) (E.resolve w) (D.indicator (fun b -> b))

let out_test (#s:Type0) (z:E.result (bool & s)) : real =
  match z with E.Win -> 0.0R | E.Normal (b,_) -> if b then 1.0R else 0.0R

let stops_gap (#q #s:Type0) (#r:q -> Type0) (adv:O.code q r bool) (left right:E.handler q r s) (y:s)
  : Lemma (requires ST.stops (E.run adv left y) (E.run adv right y))
      (ensures vprob adv right y false <=. vprob adv left y false /\
        vprob adv left y false <=. vprob adv right y false +. pwin (E.run adv right y))
  = let fb : ST.test (bool & s) = out_test #s in
    ST.at (E.run adv left y) (E.run adv right y) fb;
    vprob_run adv left y false;
    vprob_run adv right y false;
    D.expect_ext (E.run adv left y) (fun z -> D.indicator (fun b -> b) (E.resolve false z)) fb;
    D.expect_ext (E.run adv right y) (fun z -> D.indicator (fun b -> b) (E.resolve false z))
      (ST.resolve fb 0.0R);
    Pot.add_split (E.run adv right y) (ST.resolve fb 1.0R) (ST.resolve fb 0.0R) win_ind

let silence_win (#q #s:Type0) (#r:q -> Type0) (adv:O.code q r bool) (h:E.handler q r s) (y:s)
  : Lemma (vprob (O.bind adv (fun _ -> O.Ret #q #r false)) h y true == pwin (E.run adv h y))
  = let k = fun (_:bool) -> O.Ret #q #r false in
    vprob_run (O.bind adv k) h y true;
    E.run_bind adv k h y (fun z -> D.indicator (fun b -> b) (E.resolve true z));
    E.expect_bind (E.run adv h y) (fun xs -> E.run (k (fst xs)) h (snd xs))
      (fun z -> D.indicator (fun b -> b) (E.resolve true z));
    D.expect_ext (E.run adv h y)
      (fun x -> match x with
        | E.Win -> D.indicator (fun b -> b) (E.resolve true (E.Win #(bool & s)))
        | E.Normal v -> D.expect (E.run (k (fst v)) h (snd v)) (fun z -> D.indicator (fun b -> b) (E.resolve true z)))
      win_ind
