module TLS.HybridSODHProjection

(* Generic tools for the coupled (simulation) hops of the hybrid SODH proof.

   1. [run] / [observe]: a projection-with-invariant simulation lemma.  A
      handler [right] on states [t] simulates a handler [left] on states [s]
      through [project : t -> s] as long as an invariant [inv] holds.  The
      per-call law is stated for every continuation [big] that agrees with
      [test . project] on invariant-satisfying outcomes, so invariant
      preservation is proven pointwise together with the distribution law
      (no separate support reasoning).

   2. [frame_run]: Core code that never touches DH exponents commutes with
      overwriting the exponent table of the Core state. *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module P = SSProve.Projection
module A = SSProve.Access
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module C = TLS.Crypto
module B = TLS.Components

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold let post_inv (#a #t:Type0) (inv:t -> prop) (x:E.result (a & t)) : prop =
  match x with | E.Win -> True | E.Normal (_,y) -> inv y

let agrees (#a #s #t:Type0) (inv:t -> prop) (project:t -> s)
  (big:E.result (a & t) -> Tot real) (test:E.result (a & s) -> Tot real) : prop =
  forall (x:E.result (a & t)). post_inv inv x ==> big x == test (P.result project x)

let rec run (#q #a #s #t:Type0) (#r:q -> Type0)
  (p:O.code q r a) (left:E.handler q r s) (right:E.handler q r t)
  (project:t -> s) (inv:t -> prop)
  (law:(x:q -> y:t -> big:(E.result (r x & t) -> Tot real) ->
    test:(E.result (r x & s) -> Tot real) ->
    Lemma (requires inv y /\ agrees inv project big test)
      (ensures D.expect (right x y) big == D.expect (left x (project y)) test)))
  (y:t) (test:E.result (a & s) -> Tot real)
  : Lemma
      (requires inv y)
      (ensures
        D.expect (E.run p right y) (fun z -> test (P.result project z)) ==
        D.expect (E.run p left (project y)) test)
      (decreases p)
  = match p with
    | O.Ret _ | O.Fail -> ()
    | O.Flip l r | O.Choose _ l r ->
      run l left right project inv law y test;
      run r left right project inv law y test
    | O.Call x cont ->
      assert (E.run (O.Call x cont) right y ==
        E.bind (right x y) (fun vs -> E.run (cont (fst vs)) right (snd vs)))
        by (FStar.Tactics.trefl ());
      assert (E.run (O.Call x cont) left (project y) ==
        E.bind (left x (project y)) (fun vs -> E.run (cont (fst vs)) left (snd vs)))
        by (FStar.Tactics.trefl ());
      E.expect_bind (right x y)
        (fun vs -> E.run (cont (fst vs)) right (snd vs))
        (fun z -> test (P.result project z));
      E.expect_bind (left x (project y))
        (fun vs -> E.run (cont (fst vs)) left (snd vs)) test;
      let big = fun (z:E.result (r x & t)) -> match z with
        | E.Win -> test (P.result project (E.Win #(a & t)))
        | E.Normal vs -> D.expect (E.run (cont (fst vs)) right (snd vs))
            (fun z -> test (P.result project z)) in
      let test' = fun (z:E.result (r x & s)) -> match z with
        | E.Win -> test E.Win
        | E.Normal vs -> D.expect (E.run (cont (fst vs)) left (snd vs)) test in
      let per_response (z:E.result (r x & t))
        : Lemma (post_inv inv z ==> big z == test' (P.result project z))
        = match z with
          | E.Win -> ()
          | E.Normal (v,next) ->
            FStar.Classical.move_requires
              (run (cont v) left right project inv law next) test in
      FStar.Classical.forall_intro per_response;
      law x y big test';
      D.expect_ext (right x y)
        (fun z -> match z with
          | E.Win -> test (P.result project (E.Win #(a & t)))
          | E.Normal vs -> D.expect (E.run (cont (fst vs)) right (snd vs))
              (fun z -> test (P.result project z))) big;
      D.expect_ext (left x (project y))
        (fun z -> match z with
          | E.Win -> test E.Win
          | E.Normal vs -> D.expect (E.run (cont (fst vs)) left (snd vs)) test) test'

let observe (#q #s #t:Type0) (#r:q -> Type0)
  (p:O.code q r bool) (left:E.handler q r s) (right:E.handler q r t)
  (project:t -> s) (inv:t -> prop)
  (law:(x:q -> y:t -> big:(E.result (r x & t) -> Tot real) ->
    test:(E.result (r x & s) -> Tot real) ->
    Lemma (requires inv y /\ agrees inv project big test)
      (ensures D.expect (right x y) big == D.expect (left x (project y)) test)))
  (y:t) (on_win:bool) (test:bool -> Tot real)
  : Lemma
      (requires inv y)
      (ensures
        D.expect (E.observe p right (D.Return y) on_win) test ==
        D.expect (E.observe p left (D.Return (project y)) on_win) test)
  = E.observe_return p right y on_win;
    E.observe_return p left (project y) on_win;
    D.expect_map (E.run p right y) (E.resolve on_win) test;
    D.expect_map (E.run p left (project y)) (E.resolve on_win) test;
    run p left right project inv law y (fun x -> test (E.resolve on_win x));
    let per (x:E.result (bool & t))
      : Lemma (test (E.resolve on_win x) == test (E.resolve on_win (P.result project x)))
      = match x with | E.Win | E.Normal _ -> () in
    FStar.Classical.forall_intro per;
    D.expect_ext (E.run p right y)
      (fun x -> test (E.resolve on_win x))
      (fun x -> test (E.resolve on_win (P.result project x)))

(* ---------------------------------------------------------------------- *)
(* Exponent frame.                                                          *)

let set_exp (xs:nat -> option nat) (s:B.state) : B.state = {s with B.exponents=xs}

let frame_allowed (q:B.request) : bool =
  not (B.ReadExponent? q || B.WriteExponent? q)

let set_exp_replace (xs:nat -> option nat) (s:B.state) (n:name) (next:K.state n)
  : Lemma (B.replace (set_exp xs s) n next == set_exp xs (B.replace s n next))
  = assert (B.replace (set_exp xs s) n next == set_exp xs (B.replace s n next))
      by (FStar.Tactics.norm [delta_only [`%B.replace; `%set_exp]; iota; zeta; primops];
          FStar.Tactics.trefl ())

let after (#a:Type0) (xs:nat -> option nat) (test:E.result (a & B.state) -> Tot real)
  (x:E.result (a & B.state)) : real = test (P.result (set_exp xs) x)

let frame_get (p:C.primitives) (policy:B.policy) (xs:nat -> option nat)
  (n:name) (h:H.handle) (s:B.state)
  (test:E.result ((K.tagged & bool) & B.state) -> Tot real)
  : Lemma (D.expect (B.step p policy (B.Get n h) s) (after xs test) ==
           D.expect (B.step p policy (B.Get n h) (set_exp xs s)) test)
  = D.expect_ext (B.step p policy (B.Get n h) s) (after xs test) (fun x -> test (P.result (set_exp xs) x));
    D.expect_map (K.get h (s.B.stores n)) (fun v -> E.Normal (v,s))
      (fun x -> test (P.result (set_exp xs) x));
    D.expect_map (K.get h (s.B.stores n)) (fun v -> E.Normal (v,set_exp xs s)) test;
    D.expect_ext (K.get h (s.B.stores n))
      (fun v -> test (P.result (set_exp xs) (E.Normal (v,s))))
      (fun v -> test (E.Normal (v,set_exp xs s)))

let lifted (s:B.state) (n:name) (outcome:E.result (H.handle & K.state n))
  : E.result (H.handle & B.state) = B.lift_store s n outcome

let frame_set (p:C.primitives) (policy:B.policy) (xs:nat -> option nat)
  (n:name) (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (s:B.state)
  (test:E.result (B.response (B.Set n level h honest key) & B.state) -> Tot real)
  : Lemma (D.expect (B.step p policy (B.Set n level h honest key) s)
             (after xs test) ==
           D.expect (B.step p policy (B.Set n level h honest key) (set_exp xs s)) test)
  = D.expect_ext (B.step p policy (B.Set n level h honest key) s) (after xs test) (fun x -> test (P.result (set_exp xs) x));
    let d = K.set (policy.B.ideal n (H.level h)) (policy.B.pattern n) (policy.B.mapping n)
      level h honest key (s.B.stores n) in
    assert (D.expect (B.step p policy (B.Set n level h honest key) s)
             (fun x -> test (P.result (set_exp xs) x)) ==
      D.expect #(E.result (H.handle & B.state)) (D.map #(E.result (H.handle & K.state n)) #(E.result (H.handle & B.state)) (lifted s n) (K.set (policy.B.ideal n (H.level h)) (policy.B.pattern n) (policy.B.mapping n)
        level h honest key (s.B.stores n))) (fun x -> test (P.result (set_exp xs) x)))
      by (FStar.Tactics.norm [delta_only [`%B.step; `%lifted]; iota; zeta]; FStar.Tactics.trefl ());
    assert (D.expect (B.step p policy (B.Set n level h honest key) (set_exp xs s)) test ==
      D.expect #(E.result (H.handle & B.state)) (D.map #(E.result (H.handle & K.state n)) #(E.result (H.handle & B.state)) (lifted (set_exp xs s) n) (K.set (policy.B.ideal n (H.level h)) (policy.B.pattern n) (policy.B.mapping n)
        level h honest key (s.B.stores n))) test)
      by (FStar.Tactics.norm [delta_only [`%B.step; `%lifted; `%set_exp]; iota; zeta]; FStar.Tactics.trefl ());
    D.expect_map d (lifted s n) (fun x -> test (P.result (set_exp xs) x));
    D.expect_map d (lifted (set_exp xs s) n) test;
    assert (D.expect (B.step p policy (B.Set n level h honest key) s)
             (fun x -> test (P.result (set_exp xs) x)) ==
            D.expect d (fun x -> test (P.result (set_exp xs) (lifted s n x))));
    assert (D.expect (B.step p policy (B.Set n level h honest key) (set_exp xs s)) test ==
            D.expect d (fun x -> test (lifted (set_exp xs s) n x)));
    let per (x:E.result (H.handle & K.state n))
      : Lemma (test (P.result (set_exp xs) (lifted s n x)) ==
               test (lifted (set_exp xs s) n x))
      = match x with
        | E.Win -> ()
        | E.Normal (_,next) -> set_exp_replace xs s n next in
    FStar.Classical.forall_intro per;
    D.expect_ext d
      (fun x -> test (P.result (set_exp xs) (lifted s n x)))
      (fun x -> test (lifted (set_exp xs s) n x))

let frame_unique (p:C.primitives) (policy:B.policy) (xs:nat -> option nat)
  (n:name) (h:Log.named_handle n) (honest:bool) (key:secret) (s:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma (D.expect (B.step p policy (B.Unique n h honest key) s)
             (after xs test) ==
           D.expect (B.step p policy (B.Unique n h honest key) (set_exp xs s)) test)
  = D.expect_ext (B.step p policy (B.Unique n h honest key) s) (after xs test) (fun x -> test (P.result (set_exp xs) x));
    match Log.unq (policy.B.pattern n) (policy.B.mapping n) h honest key (s.B.stores n).K.log with
    | Log.Rejected | Log.Won -> ()
    | Log.Logged _ log -> set_exp_replace xs s n {(s.B.stores n) with K.log=log}

let frame_law (p:C.primitives) (policy:B.policy) (xs:nat -> option nat)
  (q:B.request{frame_allowed q}) (s:B.state)
  (test:E.result (B.response q & B.state) -> Tot real)
  : Lemma (D.expect (B.step p policy q s) (fun x -> test (P.result (set_exp xs) x)) ==
           D.expect (B.step p policy q (set_exp xs s)) test)
  = D.expect_ext (B.step p policy q s) (fun x -> test (P.result (set_exp xs) x)) (after xs test);
    match q with
    | B.Get n h -> frame_get p policy xs n h s test
    | B.Set n level h honest key -> frame_set p policy xs n level h honest key s test
    | B.QueryLog _ _ -> ()
    | B.Unique n h honest key -> frame_unique p policy xs n h honest key s test
    | B.Eval x -> ()

let frame_run (#a:Type0) (p:C.primitives) (policy:B.policy) (xs:nat -> option nat)
  (code:O.code B.request B.response a) (s:B.state)
  (test:E.result (a & B.state) -> Tot real)
  : Lemma
      (requires A.uses code frame_allowed)
      (ensures
        D.expect (E.run code (B.step p policy) s) (fun x -> test (P.result (set_exp xs) x)) ==
        D.expect (E.run code (B.step p policy) (set_exp xs s)) test)
  = A.run_projection code frame_allowed (B.step p policy) (B.step p policy) (set_exp xs)
      (frame_law p policy xs) s test
