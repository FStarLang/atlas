module TLS.CollisionReduction

open FStar.Real
open TLS.Types
open TLS.Secrets
module C = TLS.Crypto
module B = TLS.Components
module K = TLS.Store
module Log = TLS.Log
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Context = SSProve.Context
module Projection = SSProve.Projection
module G = SSProve.Game
module Core = TLS.Core
module Check = TLS.Check

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold let response (_:C.input) : Type0 = secret

let primitive (p:C.primitives) (reject:C.kind -> bool) (x:C.input) (history:C.table)
  : D.dist (E.result (secret & C.table)) =
  let value = C.evaluate p x in
  if reject (C.kind_of x) && C.collision x value history then D.Abort
  else D.Return (E.Normal (value,C.record x value history))

let implementation (p:C.primitives) (policy:B.policy) (q:B.request) (local:B.state)
  : O.code C.input response (E.result (B.response q & B.state)) =
  match q as q' returns O.code C.input response (E.result (B.response q' & B.state)) with
  | B.Eval x -> O.Call x (fun value -> O.Ret (E.Normal (value,local)))
  | _ -> O.sample (B.step p policy q local)

let join (state:B.state & C.table) : B.state = {fst state with crypto=snd state}

let unique_frame (local:B.state) (history:C.table) (n:name) (answer:Log.answer n)
  (test:E.result (TLS.Handles.handle & B.state) -> Tot real)
  : Lemma
      (D.expect (B.unique_result {local with crypto=history} n answer) test ==
       D.expect (B.unique_result local n answer)
         (fun x -> test (Projection.result (fun (s:B.state) -> {s with crypto=history}) x)))
  = match answer with
    | Log.Rejected | Log.Won -> ()
    | Log.Logged target log ->
      assert (D.expect (B.unique_result {local with crypto=history} n (Log.Logged target log)) test ==
        D.expect (B.unique_result local n (Log.Logged target log))
          (fun x -> test (Projection.result (fun (s:B.state) -> {s with crypto=history}) x)))
        by (FStar.Tactics.trefl ())

let frame (p:C.primitives) (policy:B.policy) (q:B.request{not (B.Eval? q)})
  (local:B.state) (history:C.table)
  : test:(E.result (B.response q & B.state) -> Tot real) ->
    Lemma
      (D.expect (B.step p policy q {local with crypto=history}) test ==
        D.expect (B.step p policy q local)
          (fun x -> test (Projection.result (fun (s:B.state) -> {s with crypto=history}) x)))
  = match q as q' returns
      (test:(E.result (B.response q' & B.state) -> Tot real) ->
       Lemma (D.expect (B.step p policy q' {local with crypto=history}) test ==
         D.expect (B.step p policy q' local)
           (fun x -> test (Projection.result (fun (s:B.state) -> {s with crypto=history}) x)))) with
    | B.Get n h -> fun test ->
      D.expect_map (K.get h (local.stores n)) (fun v -> E.Normal (v,{local with crypto=history})) test;
      D.expect_map (K.get h (local.stores n)) (fun v -> E.Normal (v,local))
        (fun x -> test (Projection.result (fun (s:B.state) -> {s with crypto=history}) x))
    | B.Set n level h honest key -> fun test ->
      let d = K.set (policy.ideal n (TLS.Handles.level h)) (policy.pattern n)
        (policy.mapping n) level h honest key (local.stores n) in
      assert (B.step p policy (B.Set n level h honest key) local ==
        D.map (B.lift_store local n)
          (K.set (policy.ideal n (TLS.Handles.level h)) (policy.pattern n)
            (policy.mapping n) level h honest key (local.stores n)))
        by (FStar.Tactics.trefl ());
      assert (B.step p policy (B.Set n level h honest key) {local with crypto=history} ==
        D.map (B.lift_store {local with crypto=history} n)
          (K.set (policy.ideal n (TLS.Handles.level h)) (policy.pattern n)
            (policy.mapping n) level h honest key (local.stores n)))
        by (FStar.Tactics.trefl ());
      D.expect_map d (B.lift_store {local with crypto=history} n) test;
      D.expect_map d (B.lift_store local n)
        (fun x -> test (Projection.result (fun (s:B.state) -> {s with crypto=history}) x));
      let per_store (x:E.result (TLS.Handles.handle & K.state n)) : Lemma
        (B.lift_store {local with crypto=history} n x ==
         Projection.result (fun (s:B.state) -> {s with crypto=history}) (B.lift_store local n x))
        = match x with
          | E.Win -> ()
          | E.Normal (h,next) ->
            assert (B.lift_store {local with crypto=history} n (E.Normal (h,next)) ==
              Projection.result (fun (s:B.state) -> {s with crypto=history})
                (B.lift_store local n (E.Normal (h,next))))
              by (FStar.Tactics.trefl ()) in
      FStar.Classical.forall_intro per_store;
      D.expect_ext d
        (fun x -> test (B.lift_store {local with crypto=history} n x))
        (fun x -> test (Projection.result (fun (s:B.state) -> {s with crypto=history}) (B.lift_store local n x)))
    | B.Unique n h honest key -> fun test ->
      unique_frame local history n
        (Log.unq (policy.pattern n) (policy.mapping n) h honest key (local.stores n).log) test
    | B.QueryLog _ _ | B.ReadExponent _ -> fun _ -> ()
    | B.WriteExponent x e -> fun test ->
      assert (D.expect (B.step p policy (B.WriteExponent x e) {local with crypto=history}) test ==
        D.expect (B.step p policy (B.WriteExponent x e) local)
          (fun x -> test (Projection.result (fun (s:B.state) -> {s with crypto=history}) x)))
        by (FStar.Tactics.norm [delta_only [`%B.step; `%Projection.result; `%D.expect]; iota; zeta];
            FStar.Tactics.trefl ())
    | B.Eval _ -> fun _ -> ()

let with_reject (policy:B.policy) (reject:C.kind -> bool) : B.policy =
  {policy with reject_collision=reject}

let local_step_independent (p:C.primitives) (policy:B.policy) (reject:C.kind -> bool)
  (q:B.request{not (B.Eval? q)}) (s:B.state)
  : Lemma (B.step p (with_reject policy reject) q s == B.step p policy q s)
  = match q with
    | B.Get _ _ | B.Set _ _ _ _ _ | B.QueryLog _ _ | B.Unique _ _ _ _
    | B.ReadExponent _ | B.WriteExponent _ _ -> ()

let step_correspondence (p:C.primitives) (policy:B.policy) (reject:C.kind -> bool) (q:B.request)
  (state:B.state & C.table) (test:E.result (B.response q & B.state) -> Tot real)
  : Lemma
      (D.expect
        (Context.interpret (implementation p policy) (primitive p reject) q state)
        (fun x -> test (Projection.result join x)) ==
       D.expect (B.step p (with_reject policy reject) q (join state)) test)
  = let local,history = state in
    D.expect_map
      (E.run (implementation p policy q local) (primitive p reject) history)
      Context.merge (fun x -> test (Projection.result join x));
    match q with
    | B.Eval x ->
      if reject (C.kind_of x) && C.collision x (C.evaluate p x) history
      then ()
      else ()
    | _ ->
      assert (implementation p policy q local == O.sample (B.step p policy q local));
      assert (join state == {local with crypto=history});
      local_step_independent p policy reject q (join state);
      E.run_sample #C.input #(E.result (B.response q & B.state)) #C.table #response
        (B.step p policy q local) (primitive p reject) history
        (fun x -> test (Projection.result join (Context.merge x)));
      frame p policy q local history test;
      D.expect_ext (B.step p policy q local)
        (fun x -> test (Projection.result join (Context.merge (E.Normal (x,history)))))
        (fun x -> test (Projection.result (fun (s:B.state) -> {s with crypto=history}) x))

let reduction_sound (p:C.primitives) (policy:B.policy) (reject:C.kind -> bool)
  (adversary:O.code B.request B.response bool)
  (test:E.result (bool & B.state) -> Tot real)
  : Lemma
      (D.expect
        (E.run (Context.reduce adversary (implementation p policy) B.initial)
          (primitive p reject) [])
        (fun x -> test (Projection.result join (Context.merge x))) ==
       D.expect (E.run adversary (B.step p (with_reject policy reject)) B.initial) test)
  = Context.sound adversary (implementation p policy) (primitive p reject)
      B.initial [] (fun x -> test (Projection.result join x));
    Projection.run adversary (B.step p (with_reject policy reject))
      (Context.interpret (implementation p policy) (primitive p reject))
      join (step_correspondence p policy reject) (B.initial,[]) test

let adversary (p:C.primitives) (policy:B.policy)
  (a:O.code B.request B.response bool) (on_win:bool) : O.code C.input response bool =
  O.bind (Context.reduce a (implementation p policy) B.initial)
    (fun outcome -> O.Ret (E.resolve on_win outcome))

let primitive_observe (p:C.primitives) (reject:C.kind -> bool)
  (a:O.code C.input response bool) (on_win:bool) : D.dist bool =
  E.observe a (primitive p reject) (D.Return []) on_win

let observe (p:C.primitives) (policy:B.policy) (reject:C.kind -> bool)
  (a:O.code B.request B.response bool) (on_win:bool) : D.dist bool =
  E.observe a (B.step p (with_reject policy reject)) (D.Return B.initial) on_win

let probability_correspondence (p:C.primitives) (policy:B.policy) (reject:C.kind -> bool)
  (a:O.code B.request B.response bool) (on_win:bool)
  : Lemma
      (D.probability (primitive_observe p reject (adversary p policy a on_win) on_win) (fun b -> b) ==
       D.probability (observe p policy reject a on_win) (fun b -> b))
  = let score = fun (x:E.result (bool & B.state)) ->
        D.indicator (fun b -> b) (E.resolve on_win x) in
    assert (primitive_observe p reject (adversary p policy a on_win) on_win ==
      D.map (E.resolve on_win) (E.run (adversary p policy a on_win) (primitive p reject) []))
      by (FStar.Tactics.trefl ());
    assert (observe p policy reject a on_win ==
      D.map (E.resolve on_win) (E.run a (B.step p (with_reject policy reject)) B.initial))
      by (FStar.Tactics.trefl ());
    assert (adversary p policy a on_win ==
      O.bind (Context.reduce a (implementation p policy) B.initial)
        (fun outcome -> O.Ret (E.resolve on_win outcome)))
      by (FStar.Tactics.trefl ());
    D.expect_map (E.run (adversary p policy a on_win) (primitive p reject) [])
      (E.resolve on_win) (D.indicator (fun b -> b));
    D.expect_map (E.run a (B.step p (with_reject policy reject)) B.initial)
      (E.resolve on_win) (D.indicator (fun b -> b));
    E.run_bind (Context.reduce a (implementation p policy) B.initial)
      (fun outcome -> O.Ret (E.resolve on_win outcome))
      (primitive p reject) [] (fun x -> D.indicator (fun b -> b) (E.resolve on_win x));
    E.expect_bind
      (E.run (Context.reduce a (implementation p policy) B.initial) (primitive p reject) [])
      (fun vs -> E.run (O.Ret (E.resolve on_win (fst vs))) (primitive p reject) (snd vs))
      (fun x -> D.indicator (fun b -> b) (E.resolve on_win x));
    reduction_sound p policy reject a score;
    let per_result (x:E.result (E.result (bool & B.state) & C.table)) : Lemma
      ((match x with
        | E.Win -> D.indicator (fun b -> b) on_win
        | E.Normal vs -> D.expect
            (E.run (O.Ret (E.resolve on_win (fst vs))) (primitive p reject) (snd vs))
            (fun z -> D.indicator (fun b -> b) (E.resolve on_win z))) ==
       score (Projection.result join (Context.merge x)))
      = match x with
        | E.Win | E.Normal (E.Win,_) | E.Normal (E.Normal _,_) -> () in
    FStar.Classical.forall_intro per_result;
    D.expect_ext
      (E.run (Context.reduce a (implementation p policy) B.initial) (primitive p reject) [])
      (fun x -> match x with
        | E.Win -> D.indicator (fun b -> b) on_win
        | E.Normal vs -> D.expect
            (E.run (O.Ret (E.resolve on_win (fst vs))) (primitive p reject) (snd vs))
            (fun z -> D.indicator (fun b -> b) (E.resolve on_win z)))
      (fun x -> score (Projection.result join (Context.merge x)))

let collision_hop (p:C.primitives) (policy:B.policy)
  (reject0 reject1:C.kind -> bool) (a:O.code B.request B.response bool)
  (on_win:bool) (epsilon:real)
  : Lemma
      (requires G.indistinguishable
        (primitive_observe p reject0 (adversary p policy a on_win) on_win)
        (primitive_observe p reject1 (adversary p policy a on_win) on_win)
        (fun b -> b) epsilon)
      (ensures G.indistinguishable
        (observe p policy reject0 a on_win) (observe p policy reject1 a on_win)
        (fun b -> b) epsilon)
  = probability_correspondence p policy reject0 a on_win;
    probability_correspondence p policy reject1 a on_win

let tls_adversary (p:C.primitives) (policy:B.policy) (parse:Check.transcript)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (a:O.code Core.request Core.response bool) (on_win:bool)
  : O.code C.input response bool =
  adversary p policy
    (O.link a (Check.implementation parse dh randomize_dh max_level)) on_win

let tls_collision_hop (p:C.primitives) (policy:B.policy) (parse:Check.transcript)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (reject0 reject1:C.kind -> bool) (a:O.code Core.request Core.response bool)
  (on_win:bool) (epsilon:real)
  : Lemma
      (requires G.indistinguishable
        (primitive_observe p reject0
          (tls_adversary p policy parse dh randomize_dh max_level a on_win) on_win)
        (primitive_observe p reject1
          (tls_adversary p policy parse dh randomize_dh max_level a on_win) on_win)
        (fun b -> b) epsilon)
      (ensures G.indistinguishable
        (Check.observe p parse dh (with_reject policy reject0) randomize_dh max_level a on_win)
        (Check.observe p parse dh (with_reject policy reject1) randomize_dh max_level a on_win)
        (fun b -> b) epsilon)
  = collision_hop p policy reject0 reject1
      (O.link a (Check.implementation parse dh randomize_dh max_level)) on_win epsilon
