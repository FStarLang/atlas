module TLS.OutputPrivateSimulation

open FStar.Real
open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Dep = TLS.Dependencies
module Map = TLS.Mapping
module EP = TLS.EndpointPolicies
module Ideal = TLS.OutputFunctionality
module Simulator = TLS.OutputSimulator
module State = TLS.OutputSimulatorState
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module G = SSProve.Game
module R = SSProve.Relational
module Hoare = SSProve.Hoare
module Projection = SSProve.Projection
module Context = SSProve.Context
module Simulation = SSProve.StoppedSimulation

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let allowed (q:B.request) : bool =
  match q with
  | B.Get n _ | B.Set n _ _ _ _ | B.QueryLog n _ -> not (Dep.is_output n)
  | B.Unique _ _ _ _ -> false
  | _ -> true

let unchanged (before after:B.state) : prop =
  forall (n:Dep.output_name). after.stores n == before.stores n

let replace (s:B.state) (n:name{not (Dep.is_output n)}) (next:K.state n)
  : Lemma (unchanged s (B.replace s n next))
  = FStar.Classical.forall_intro (fun (other:Dep.output_name) -> B.replace_frame s n other next H.ZeroSalt)

let frame (p:C.primitives) (policy:B.policy) (q:B.request) (s:B.state)
  : Lemma
      (requires allowed q)
      (ensures D.supported (B.step p policy q s) (Hoare.outcome #(B.response q) (fun _ next -> unchanged s next)))
  = match q with
    | B.Set n level h honest key ->
      let d = K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n) level h honest key (s.stores n) in
      let per_result (x:E.result (H.handle & K.state n)) : Lemma
        (Hoare.outcome #H.handle (fun _ next -> unchanged s next) (B.lift_store s n x))
        = match x with | E.Win -> () | E.Normal (_,next) -> replace s n next in
      FStar.Classical.forall_intro per_result;
      D.supported_all d (fun x -> Hoare.outcome #H.handle (fun _ next -> unchanged s next) (B.lift_store s n x));
      D.supported_map d (B.lift_store s n) (Hoare.outcome #H.handle (fun _ next -> unchanged s next));
      B.set_step p policy n level h honest key s;
      D.supported_mono (B.step p policy q s)
        (Hoare.outcome #H.handle (fun _ next -> unchanged s next))
        (Hoare.outcome #(B.response q) (fun _ next -> unchanged s next))
    | B.Get n h ->
      D.supported_all (K.get h (s.stores n))
        (fun value -> Hoare.outcome #(K.tagged & bool) (fun _ next -> unchanged s next) (E.Normal (value,s)));
      D.supported_map (K.get h (s.stores n)) (fun value -> E.Normal (value,s))
        (Hoare.outcome #(K.tagged & bool) (fun _ next -> unchanged s next))
    | B.Eval input ->
      if policy.reject_collision (C.kind_of input) && C.collision input (C.evaluate p input) s.crypto then () else ()
    | B.WriteExponent x e -> B.write_exponent_step p policy x e s
    | B.QueryLog _ _ | B.ReadExponent _ | B.Unique _ _ _ _ -> ()

let set_projection (p:C.primitives) (policy:B.policy) (n:name{not (Dep.is_output n)})
  (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (s:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (D.expect (B.step p policy (B.Set n level h honest key) s) (fun x -> test (Projection.result State.hide x)) ==
        D.expect (B.step p policy (B.Set n level h honest key) (State.hide s)) test)
  = let d = K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n) level h honest key (s.stores n) in
    B.set_step p policy n level h honest key s;
    B.set_step p policy n level h honest key (State.hide s);
    D.expect_map d (B.lift_store s n) (fun x -> test (Projection.result State.hide x));
    D.expect_map d (B.lift_store (State.hide s) n) test;
    let per_result (x:E.result (H.handle & K.state n)) : Lemma
      (test (Projection.result State.hide (B.lift_store s n x)) == test (B.lift_store (State.hide s) n x))
      = match x with | E.Win -> () | E.Normal (_,next) -> State.replace s n next in
    FStar.Classical.forall_intro per_result;
    D.expect_ext d (fun x -> test (Projection.result State.hide (B.lift_store s n x)))
      (fun x -> test (B.lift_store (State.hide s) n x))

let projection (p:C.primitives) (policy:B.policy) (q:B.request) (s:B.state)
  (test:E.result (B.response q & B.state) -> Tot real)
  : Lemma
      (requires allowed q)
      (ensures D.expect (B.step p policy q s) (fun x -> test (Projection.result State.hide x)) ==
        D.expect (B.step p policy q (State.hide s)) test)
  = (match q as request returns
      (test:(E.result (B.response request & B.state) -> Tot real) ->
        Lemma (requires allowed request)
          (ensures D.expect (B.step p policy request s) (fun x -> test (Projection.result State.hide x)) ==
            D.expect (B.step p policy request (State.hide s)) test)) with
    | B.Set n level h honest key -> fun test -> set_projection p policy n level h honest key s test
    | B.Get n h -> fun test ->
      D.expect_map (K.get h (s.stores n)) (fun value -> E.Normal (value,s))
        (fun x -> test (Projection.result State.hide x));
      D.expect_map (K.get h (s.stores n)) (fun value -> E.Normal (value,State.hide s)) test;
      D.expect_ext (K.get h (s.stores n))
        (fun value -> test (Projection.result State.hide (E.Normal (value,s))))
        (fun value -> test (E.Normal (value,State.hide s)))
    | B.Eval input -> fun test ->
      if policy.reject_collision (C.kind_of input) && C.collision input (C.evaluate p input) s.crypto then ()
      else assert (State.hide {s with crypto=C.record input (C.evaluate p input) s.crypto} ==
        {State.hide s with crypto=C.record input (C.evaluate p input) s.crypto}) by (FStar.Tactics.trefl ())
    | B.WriteExponent x e -> fun test ->
      B.write_exponent_step p policy x e s;
      B.write_exponent_step p policy x e (State.hide s);
      assert (State.hide {s with exponents=(fun other -> if other = x then Some e else s.exponents other)} ==
        {State.hide s with exponents=(fun other -> if other = x then Some e else (State.hide s).exponents other)})
        by (FStar.Tactics.trefl ())
    | B.QueryLog _ _ | B.ReadExponent _ | B.Unique _ _ _ _ -> fun test -> ()) test

let attach (#a:Type0) (remote:Ideal.state) (x:E.result (a & B.state)) : E.result (a & (B.state & Ideal.state)) =
  match x with | E.Win -> E.Win | E.Normal (value,local) -> E.Normal (value,(local,remote))

let project (#a:Type0) (remote:Ideal.state) (x:E.result (a & B.state)) : E.result (a & (B.state & Ideal.state)) =
  attach remote (Projection.result State.hide x)

let program (p:C.primitives) (limit:nat) (original:Core.request) (q:B.request) (local:B.state)
  : Lemma
      (requires allowed q)
      (ensures Simulator.backend p limit original q local == O.sample (B.step p (EP.endpoint limit) q local))
  = match q with | B.Set _ _ _ _ _ | B.Get _ _ | B.QueryLog _ _ | B.Unique _ _ _ _
    | B.Eval _ | B.ReadExponent _ | B.WriteExponent _ _ -> ()

let correspondence (p:C.primitives) (limit:nat) (original:Core.request) (q:B.request) (s:B.state)
  (remote:Ideal.state) (test:E.result (B.response q & (B.state & Ideal.state)) -> Tot real)
  : Lemma
      (requires allowed q)
      (ensures D.expect (Context.interpret (Simulator.backend p limit original) Ideal.simulator_step
          q (State.hide s,remote)) test ==
        D.expect (D.map (project remote) (B.step p (EP.endpoint limit) q s)) test)
  = program p limit original q (State.hide s);
    D.expect_map (E.run (Simulator.backend p limit original q (State.hide s)) Ideal.simulator_step remote)
      Context.merge test;
    Context.sample_sound (B.step p (EP.endpoint limit) q (State.hide s)) Ideal.simulator_step remote test;
    D.expect_ext (B.step p (EP.endpoint limit) q (State.hide s))
      (fun x -> match x with | E.Win -> test E.Win | E.Normal (value,next) -> test (E.Normal (value,(next,remote))))
      (fun x -> test (attach remote x));
    projection p (EP.endpoint limit) q s (fun x -> test (attach remote x));
    D.expect_map (B.step p (EP.endpoint limit) q s) (project remote) test;
    D.expect_ext (B.step p (EP.endpoint limit) q s)
      (fun x -> test (attach remote (Projection.result State.hide x)))
      (fun x -> test (project remote x))

let joint (p:C.primitives) (limit:nat) (q:B.request) (s:B.state) (remote:Ideal.state) =
  D.map (fun x -> x,project remote x) (B.step p (EP.endpoint limit) q s)

let call (p:C.primitives) (limit:nat) (original:Core.request) (q:B.request)
  (m:Map.table) (s:B.state) (local:B.state) (remote:Ideal.state)
  : Lemma
      (requires allowed q /\ State.backend m s (local,remote))
      (ensures G.joint_valid (B.step p (EP.endpoint limit) q s)
        (Context.interpret (Simulator.backend p limit original) Ideal.simulator_step q (local,remote))
        (joint p limit q s remote) (Simulation.related (State.backend m)))
  = frame p (EP.endpoint limit) q s;
    let per_result (x:E.result (B.response q & B.state){Hoare.outcome (fun _ next -> unchanged s next) x}) : Lemma
      (Simulation.related (State.backend m) x (project remote x))
      = match x with | E.Win -> () | E.Normal (_,_) -> () in
    FStar.Classical.forall_intro per_result;
    D.supported_mono (B.step p (EP.endpoint limit) q s) (Hoare.outcome (fun _ next -> unchanged s next))
      (fun x -> Simulation.related (State.backend m) x (project remote x));
    R.diagonal_map (B.step p (EP.endpoint limit) q s) (project remote) (Simulation.related (State.backend m));
    FStar.Classical.forall_intro (fun test -> correspondence p limit original q s remote test);
    R.equivalent_marginals (B.step p (EP.endpoint limit) q s) (B.step p (EP.endpoint limit) q s)
      (D.map (project remote) (B.step p (EP.endpoint limit) q s))
      (Context.interpret (Simulator.backend p limit original) Ideal.simulator_step q (local,remote))
      (joint p limit q s remote) (Simulation.related (State.backend m))

let support (p:C.primitives) (limit:nat) (q:B.request) (s:B.state) (remote:Ideal.state)
  (post:E.result (B.response q & B.state) -> prop)
  : Lemma
      (requires D.supported (B.step p (EP.endpoint limit) q s) post)
      (ensures D.supported (joint p limit q s remote) (fun pair -> post (fst pair)))
  = D.supported_mono (B.step p (EP.endpoint limit) q s) post
      (fun x -> post (fst (x,project remote x)));
    D.supported_map (B.step p (EP.endpoint limit) q s) (fun x -> x,project remote x)
      (fun pair -> post (fst pair))
