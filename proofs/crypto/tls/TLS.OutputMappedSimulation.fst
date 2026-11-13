module TLS.OutputMappedSimulation

module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module Map = TLS.Mapping
module Front = TLS.MappingFront
module Checked = TLS.MappingCheckedState
module Evidence = TLS.MappingEvidence
module Ideal = TLS.OutputFunctionality
module State = TLS.OutputSimulatorState
module Preparation = TLS.OutputMapPreparation
module Post = TLS.OutputMappingPost
module Execution = TLS.OutputMappedExecution
module D = SSProve.Distribution
module E = SSProve.Stopped
module G = SSProve.Game
module R = SSProve.Relational
module Hoare = SSProve.Hoare
module Simulation = SSProve.StoppedSimulation

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let relation (parse:Check.transcript) (limit:nat)
  (canonical:Map.table & B.state) (simulated:(Map.table & B.state) & Ideal.state) : prop =
  Checked.invariant parse limit canonical /\ State.relation canonical simulated

let preserved (#a:Type0) (parse:Check.transcript) (limit:nat) (prepared:Map.table)
  (_:a) (next:Map.table & B.state) : prop =
  Checked.invariant parse limit next /\ Post.agrees prepared (fst next)

let upgrade (#a:Type0) (parse:Check.transcript) (limit:nat) (prepared:Map.table)
  (left:E.result (a & (Map.table & B.state)))
  (right:E.result (a & ((Map.table & B.state) & Ideal.state)))
  : Lemma
      (requires Simulation.related (Execution.pending prepared) left right /\
        Hoare.outcome (preserved #a parse limit prepared) left)
      (ensures Simulation.related (relation parse limit) left right)
  = match left,right with
    | E.Win,E.Win -> ()
    | E.Normal (_,canonical),E.Normal (_,simulated) ->
      State.congruent prepared (fst canonical) (snd canonical) (snd (fst simulated),snd simulated)
    | _ -> ()

let strengthen (#a:Type0) (parse:Check.transcript) (limit:nat) (prepared:Map.table)
  (left:D.dist (E.result (a & (Map.table & B.state))))
  (right:D.dist (E.result (a & ((Map.table & B.state) & Ideal.state))))
  (pairs:D.dist (E.result (a & (Map.table & B.state)) & E.result (a & ((Map.table & B.state) & Ideal.state))))
  : Lemma
      (requires G.joint_valid left right pairs (Simulation.related (Execution.pending prepared)) /\
        D.supported pairs (fun pair -> Hoare.outcome (preserved #a parse limit prepared) (fst pair)))
      (ensures G.joint_valid left right pairs (Simulation.related (relation parse limit)))
  = R.support_rule left right pairs (Simulation.related (Execution.pending prepared))
      (Hoare.outcome (preserved #a parse limit prepared)) (Simulation.related (relation parse limit))
      (fun x y -> upgrade parse limit prepared x y)

let call (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (q:Core.request{not (Core.GetOutput? q)}) (m:Map.table) (s:B.state) (local:B.state) (remote:Ideal.state)
  : Lemma
      (requires Checked.invariant parse limit (m,s) /\ Evidence.approved parse m s q /\
        State.backend m s (local,remote))
      (ensures G.joint_valid (Front.handler p dh original_limit limit q (m,s))
        (Execution.step p dh original_limit limit q ((m,local),remote))
        (Execution.joint p dh original_limit limit q m s (local,remote))
        (Simulation.related (relation parse limit)))
  = Execution.call p dh original_limit limit parse q m s local remote;
    Checked.mapped p dh original_limit limit parse q (m,s);
    Post.step p dh original_limit limit q m s;
    Hoare.join (Front.handler p dh original_limit limit q (m,s))
      (fun _ next -> Checked.invariant parse limit next)
      (fun _ next -> Post.agrees (Preparation.prepared m q) (fst next))
      (preserved #(Core.response q) parse limit (Preparation.prepared m q));
    Execution.support p dh original_limit limit parse q m s local remote
      (Hoare.outcome (preserved #(Core.response q) parse limit (Preparation.prepared m q)));
    strengthen parse limit (Preparation.prepared m q)
      (Front.handler p dh original_limit limit q (m,s))
      (Execution.step p dh original_limit limit q ((m,local),remote))
      (Execution.joint p dh original_limit limit q m s (local,remote))
