module TLS.OutputFrontSimulation

open FStar.Real
open TLS.Types
module H = TLS.Handles
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module Map = TLS.Mapping
module Front = TLS.MappingFront
module Ideal = TLS.OutputFunctionality
module Mapped = TLS.OutputMappedSimulation
module Execution = TLS.OutputMappedExecution
module Read = TLS.OutputReadSimulation
module Checks = TLS.OutputCheckSimulation
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module G = SSProve.Game
module R = SSProve.Relational
module Simulation = SSProve.StoppedSimulation

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let left_step (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (q:Core.request) (state:Map.table & B.state) =
  E.run (Check.front parse q) (Front.handler p dh original_limit limit) state

let right_step (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (q:Core.request) (state:(Map.table & B.state) & Ideal.state) =
  match q as request returns D.dist (E.result (Core.response request & ((Map.table & B.state) & Ideal.state))) with
  | Core.GetOutput h -> Read.remote_read h (fst state) (snd state)
  | _ -> E.run (Check.front parse q) (Execution.step p dh original_limit limit) state

let mapped_joint (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (q:Core.request)
  (left:Map.table & B.state) (right:(Map.table & B.state) & Ideal.state) =
  Execution.joint p dh original_limit limit q (fst left) (snd left) (snd (fst right),snd right)

let after_check (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (q:Core.request)
  (pair:E.result (unit & (Map.table & B.state)) & E.result (unit & ((Map.table & B.state) & Ideal.state))) =
  match pair with
  | E.Win,E.Win -> D.Return (E.Win #(Core.response q & (Map.table & B.state)),
      E.Win #(Core.response q & ((Map.table & B.state) & Ideal.state)))
  | E.Normal (_,left),E.Normal (_,right) -> mapped_joint p dh original_limit limit q left right
  | _ -> D.Abort

let joint (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (q:Core.request) (left:Map.table & B.state) (right:(Map.table & B.state) & Ideal.state) =
  match q as request returns D.dist (E.result (Core.response request & (Map.table & B.state)) &
    E.result (Core.response request & ((Map.table & B.state) & Ideal.state))) with
  | Core.GetOutput h -> Read.joint h (fst left) (snd left) (snd (fst right)) (snd right)
  | Core.Expand n parent resuming args ->
    D.bind (Checks.check_joint parse n parent resuming args left right)
      (after_check p dh original_limit limit (Core.Expand n parent resuming args))
  | _ -> mapped_joint p dh original_limit limit q left right

let continuation (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (q:Core.request{not (Core.GetOutput? q)})
  (left:E.result (unit & (Map.table & B.state))) (right:E.result (unit & ((Map.table & B.state) & Ideal.state)))
  : Lemma
      (requires Simulation.related (Checks.approved parse limit q) left right)
      (ensures G.joint_valid
        (E.finish (fun pair -> Front.handler p dh original_limit limit q (snd pair)) left)
        (E.finish (fun pair -> Execution.step p dh original_limit limit q (snd pair)) right)
        (after_check p dh original_limit limit q (left,right))
        (Simulation.related (Mapped.relation parse limit)))
  = match left,right with
    | E.Win,E.Win ->
      R.return_rule (E.Win #(Core.response q & (Map.table & B.state)))
        (E.Win #(Core.response q & ((Map.table & B.state) & Ideal.state)))
        (Simulation.related (Mapped.relation parse limit))
    | E.Normal (_,l),E.Normal (_,r) ->
      Mapped.call p dh original_limit limit parse q (fst l) (snd l) (snd (fst r)) (snd r)
    | _ -> ()

let normalized (#s:Type0) (parse:Check.transcript) (n:name) (parent:H.handle) (resuming:bool) (args:bytes)
  (step:E.handler Core.request Core.response s) (state:s)
  : Lemma
      (D.equivalent
        (E.bind (E.run (Check.check parse n parent resuming args) step state)
          (fun pair -> step (Core.Expand n parent resuming args) (snd pair)))
        (E.run (Check.front parse (Core.Expand n parent resuming args)) step state))
  = assert (Check.front parse (Core.Expand n parent resuming args) ==
      O.bind #Core.request #Core.response #unit #H.handle (Check.check parse n parent resuming args)
        (fun _ -> O.invoke (Core.Expand n parent resuming args))) by (FStar.Tactics.trefl ());
    let per_result (x:E.result (unit & s)) : Lemma
      (E.finish (fun pair -> E.run (O.invoke (Core.Expand n parent resuming args)) step (snd pair)) x ==
        E.finish (fun pair -> step (Core.Expand n parent resuming args) (snd pair)) x)
      = match x with | E.Win -> () | E.Normal (_,next) -> E.run_invoke (Core.Expand n parent resuming args) step next in
    FStar.Classical.forall_intro per_result;
    D.bind_ext (E.run (Check.check parse n parent resuming args) step state)
      (E.finish (fun pair -> E.run (O.invoke (Core.Expand n parent resuming args)) step (snd pair)))
      (E.finish (fun pair -> step (Core.Expand n parent resuming args) (snd pair)));
    let per_test (test:E.result (H.handle & s) -> Tot real) : Lemma
      (D.expect (E.bind (E.run (Check.check parse n parent resuming args) step state)
          (fun pair -> step (Core.Expand n parent resuming args) (snd pair))) test ==
        D.expect (E.run (Check.front parse (Core.Expand n parent resuming args)) step state) test)
      = E.run_bind (Check.check parse n parent resuming args)
          (fun _ -> O.invoke (Core.Expand n parent resuming args)) step state test in
    FStar.Classical.forall_intro per_test

#push-options "--fuel 1 --ifuel 1"
let expand (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (n:name) (parent:H.handle) (resuming:bool) (args:bytes)
  (left:Map.table & B.state) (right:(Map.table & B.state) & Ideal.state)
  : Lemma
      (requires Mapped.relation parse limit left right)
      (ensures G.joint_valid
        (left_step p dh original_limit limit parse (Core.Expand n parent resuming args) left)
        (right_step p dh original_limit limit parse (Core.Expand n parent resuming args) right)
        (joint p dh original_limit limit parse (Core.Expand n parent resuming args) left right)
        (Simulation.related (Mapped.relation parse limit)))
  = Checks.check p dh original_limit limit parse n parent resuming args left right;
    let first = E.run (Check.check parse n parent resuming args) (Front.handler p dh original_limit limit) left in
    let second = E.run (Check.check parse n parent resuming args) (Execution.step p dh original_limit limit) right in
    let pairs = Checks.check_joint parse n parent resuming args left right in
    let per_pair (x:E.result (unit & (Map.table & B.state)))
      (y:E.result (unit & ((Map.table & B.state) & Ideal.state)){
        Simulation.related (Checks.approved parse limit (Core.Expand n parent resuming args)) x y})
      : Lemma (G.joint_valid
        (E.finish (fun pair -> Front.handler p dh original_limit limit (Core.Expand n parent resuming args) (snd pair)) x)
        (E.finish (fun pair -> Execution.step p dh original_limit limit (Core.Expand n parent resuming args) (snd pair)) y)
        (after_check p dh original_limit limit (Core.Expand n parent resuming args) (x,y))
        (Simulation.related (Mapped.relation parse limit)))
      = continuation p dh original_limit limit parse (Core.Expand n parent resuming args) x y in
    FStar.Classical.forall_intro (fun x -> FStar.Classical.forall_intro (per_pair x));
    R.bind_rule first second pairs (Simulation.related (Checks.approved parse limit (Core.Expand n parent resuming args)))
      (E.finish (fun pair -> Front.handler p dh original_limit limit (Core.Expand n parent resuming args) (snd pair)))
      (E.finish (fun pair -> Execution.step p dh original_limit limit (Core.Expand n parent resuming args) (snd pair)))
      (after_check p dh original_limit limit (Core.Expand n parent resuming args)) (Simulation.related (Mapped.relation parse limit));
    normalized parse n parent resuming args (Front.handler p dh original_limit limit) left;
    normalized parse n parent resuming args (Execution.step p dh original_limit limit) right;
    assert (joint p dh original_limit limit parse (Core.Expand n parent resuming args) left right ==
      D.bind (Checks.check_joint parse n parent resuming args left right)
        (after_check p dh original_limit limit (Core.Expand n parent resuming args))) by (FStar.Tactics.trefl ());
    R.equivalent_marginals
      (E.bind first (fun pair -> Front.handler p dh original_limit limit (Core.Expand n parent resuming args) (snd pair)))
      (left_step p dh original_limit limit parse (Core.Expand n parent resuming args) left)
      (E.bind second (fun pair -> Execution.step p dh original_limit limit (Core.Expand n parent resuming args) (snd pair)))
      (right_step p dh original_limit limit parse (Core.Expand n parent resuming args) right)
      (D.bind pairs (after_check p dh original_limit limit (Core.Expand n parent resuming args)))
      (Simulation.related (Mapped.relation parse limit))
#pop-options

let call (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (q:Core.request) (left:Map.table & B.state) (right:(Map.table & B.state) & Ideal.state)
  : Lemma
      (requires Mapped.relation parse limit left right)
      (ensures G.joint_valid (left_step p dh original_limit limit parse q left)
        (right_step p dh original_limit limit parse q right)
        (joint p dh original_limit limit parse q left right) (Simulation.related (Mapped.relation parse limit)))
  = (match q as request returns
      (left:(Map.table & B.state) -> right:((Map.table & B.state) & Ideal.state){
          Mapped.relation parse limit left right} ->
        Lemma (G.joint_valid (left_step p dh original_limit limit parse request left)
          (right_step p dh original_limit limit parse request right)
          (joint p dh original_limit limit parse request left right) (Simulation.related (Mapped.relation parse limit)))) with
    | Core.Expand n parent resuming args -> fun left right ->
      expand p dh original_limit limit parse n parent resuming args left right
    | Core.GetOutput h -> fun left right ->
      E.run_invoke (Core.GetOutput h) (Front.handler p dh original_limit limit) left;
      Read.call p dh original_limit limit parse h (fst left) (snd left) (snd (fst right)) (snd right)
    | _ -> fun left right ->
      E.run_invoke q (Front.handler p dh original_limit limit) left;
      E.run_invoke q (Execution.step p dh original_limit limit) right;
      Mapped.call p dh original_limit limit parse q (fst left) (snd left) (snd (fst right)) (snd right)) left right
