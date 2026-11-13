module TLS.OutputIdealSemantics

open FStar.Real
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module Map = TLS.Mapping
module Ideal = TLS.OutputFunctionality
module Simulator = TLS.OutputSimulator
module Read = TLS.OutputReadSimulation
module Front = TLS.OutputFrontSimulation
module Execution = TLS.OutputMappedExecution
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module Hoare = SSProve.Hoare
module Context = SSProve.Context
module Equivalence = SSProve.InvariantEquivalence

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let interface_call (q:Ideal.simulator_request) (state:Ideal.state)
  : Lemma (E.run (Ideal.simulator_interface q) Ideal.step state == Ideal.simulator_step q state)
  = match q with
    | Ideal.Sample h -> E.run_invoke (Ideal.Fresh h) Ideal.step state
    | Ideal.Supply h value -> E.run_invoke (Ideal.Chosen h value) Ideal.step state
    | Ideal.Binder h -> E.run_invoke (Ideal.Read h) Ideal.step state

let interface_run (#a:Type0) (program:O.code Ideal.simulator_request Ideal.simulator_response a)
  (state:Ideal.state) (test:E.result (a & Ideal.state) -> Tot real)
  : Lemma
      (D.expect (E.run (O.link program Ideal.simulator_interface) Ideal.step state) test ==
        D.expect (E.run program Ideal.simulator_step state) test)
  = E.run_link program Ideal.simulator_interface Ideal.step state test;
    Equivalence.run program (fun q s -> E.run (Ideal.simulator_interface q) Ideal.step s) Ideal.simulator_step
      (fun _ -> True)
      (fun q s -> D.supported_all (Ideal.simulator_step q s) (Hoare.outcome (fun _ _ -> True)))
      (fun q s _ -> interface_call q s) state test

let step (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (q:Core.request) (state:(Map.table & B.state) & Ideal.state)
  : D.dist (E.result (Core.response q & ((Map.table & B.state) & Ideal.state))) =
  Context.interpret #Core.request #Ideal.request #(Map.table & B.state) #Ideal.state #Core.response #Ideal.response
    (Ideal.implementation #(Map.table & B.state) (Simulator.simulate p dh original_limit limit parse)) Ideal.step q state

let nonpublic (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (q:Core.request{not (Core.GetOutput? q)}) (local:Map.table & B.state) (remote:Ideal.state)
  (test:E.result (Core.response q & ((Map.table & B.state) & Ideal.state)) -> Tot real)
  : Lemma
      (D.expect (step p dh original_limit limit parse q (local,remote)) test ==
        D.expect (Front.right_step p dh original_limit limit parse q (local,remote)) test)
  = assert (Ideal.implementation #(Map.table & B.state) (Simulator.simulate p dh original_limit limit parse) q local ==
      O.link (Simulator.simulate p dh original_limit limit parse q local) Ideal.simulator_interface);
    assert (step p dh original_limit limit parse q (local,remote) ==
      D.map Context.merge (E.run
        (Ideal.implementation #(Map.table & B.state) (Simulator.simulate p dh original_limit limit parse) q local) Ideal.step remote))
      by (FStar.Tactics.trefl ());
    assert (Simulator.simulate p dh original_limit limit parse q local ==
      Context.reduce (Check.front parse q) (Simulator.mapped p dh original_limit limit) local)
      by (FStar.Tactics.trefl ());
    D.expect_map
      (E.run (Ideal.implementation #(Map.table & B.state) (Simulator.simulate p dh original_limit limit parse) q local) Ideal.step remote)
      Context.merge test;
    assert (D.expect (step p dh original_limit limit parse q (local,remote)) test ==
      D.expect (E.run (O.link (Simulator.simulate p dh original_limit limit parse q local) Ideal.simulator_interface)
        Ideal.step remote)
        (fun (x:E.result (E.result (Core.response q & (Map.table & B.state)) & Ideal.state)) -> test (Context.merge x)));
    interface_run #(E.result (Core.response q & (Map.table & B.state)))
      (Simulator.simulate p dh original_limit limit parse q local) remote (fun x -> test (Context.merge x));
    assert (D.expect (step p dh original_limit limit parse q (local,remote)) test ==
      D.expect (E.run (Simulator.simulate p dh original_limit limit parse q local) Ideal.simulator_step remote)
        (fun (x:E.result (E.result (Core.response q & (Map.table & B.state)) & Ideal.state)) -> test (Context.merge x)));
    Context.sound #Core.request #Ideal.simulator_request #(Core.response q) #(Map.table & B.state) #Ideal.state
      #Core.response #Ideal.simulator_response (Check.front parse q) (Simulator.mapped p dh original_limit limit)
      Ideal.simulator_step local remote test;
    D.expect_ext (E.run (Simulator.simulate p dh original_limit limit parse q local) Ideal.simulator_step remote)
      (fun (x:E.result (E.result (Core.response q & Simulator.state) & Ideal.state)) -> test (Context.merge x))
      (fun (x:E.result (E.result (Core.response q & (Map.table & B.state)) & Ideal.state)) -> test (Context.merge x));
    assert (Execution.step p dh original_limit limit ==
      Context.interpret #Core.request #Ideal.simulator_request #(Map.table & B.state) #Ideal.state
        #Core.response #Ideal.simulator_response (Simulator.mapped p dh original_limit limit) Ideal.simulator_step)
      by (FStar.Tactics.trefl ());
    assert (D.expect (E.run (Simulator.simulate p dh original_limit limit parse q local) Ideal.simulator_step remote)
      (fun (x:E.result (E.result (Core.response q & (Map.table & B.state)) & Ideal.state)) -> test (Context.merge x)) ==
      D.expect (E.run (Check.front parse q) (Execution.step p dh original_limit limit) (local,remote)) test);
    assert (Front.right_step p dh original_limit limit parse q (local,remote) ==
      E.run (Check.front parse q) (Execution.step p dh original_limit limit) (local,remote))

let call (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (q:Core.request) (state:(Map.table & B.state) & Ideal.state)
  (test:E.result (Core.response q & ((Map.table & B.state) & Ideal.state)) -> Tot real)
  : Lemma
      (D.expect (step p dh original_limit limit parse q state) test ==
        D.expect (Front.right_step p dh original_limit limit parse q state) test)
  = (match q as request returns
      (test:(E.result (Core.response request & ((Map.table & B.state) & Ideal.state)) -> Tot real) ->
        Lemma (D.expect (step p dh original_limit limit parse request state) test ==
          D.expect (Front.right_step p dh original_limit limit parse request state) test)) with
    | Core.GetOutput h -> fun _ -> Read.public_read p dh original_limit limit parse h (fst state) (snd state)
    | _ -> fun test -> nonpublic p dh original_limit limit parse q (fst state) (snd state) test) test

let run (#a:Type0) (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (program:O.code Core.request Core.response a) (state:(Map.table & B.state) & Ideal.state)
  (test:E.result (a & ((Map.table & B.state) & Ideal.state)) -> Tot real)
  : Lemma
      (D.expect (E.run program (step p dh original_limit limit parse) state) test ==
        D.expect (E.run program (Front.right_step p dh original_limit limit parse) state) test)
  = Equivalence.run program (step p dh original_limit limit parse) (Front.right_step p dh original_limit limit parse)
      (fun _ -> True)
      (fun q s -> D.supported_all (Front.right_step p dh original_limit limit parse q s) (Hoare.outcome (fun _ _ -> True)))
      (fun q s test -> call p dh original_limit limit parse q s test) state test
