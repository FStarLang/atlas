module TLS.OutputCheckSimulation

open TLS.Types
module H = TLS.Handles
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module Map = TLS.Mapping
module Front = TLS.MappingFront
module Evidence = TLS.MappingEvidence
module Ideal = TLS.OutputFunctionality
module Mapped = TLS.OutputMappedSimulation
module Execution = TLS.OutputMappedExecution
module Read = TLS.OutputReadSimulation
module D = SSProve.Distribution
module E = SSProve.Stopped
module G = SSProve.Game
module R = SSProve.Relational
module Hoare = SSProve.Hoare
module Access = SSProve.Access
module Simulation = SSProve.StoppedSimulation
module Coupled = SSProve.CoupledExecution

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let allowed (q:Core.request) : bool =
  match q with | Core.GetOutput h -> H.name_of h = BINDER | _ -> false

let joint (q:Core.request) (left:Map.table & B.state) (right:(Map.table & B.state) & Ideal.state) =
  match q as request returns
    D.dist (E.result (Core.response request & (Map.table & B.state)) &
      E.result (Core.response request & ((Map.table & B.state) & Ideal.state))) with
  | Core.GetOutput h -> Read.joint h (fst left) (snd left) (snd (fst right)) (snd right)
  | _ -> D.Abort

let call (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (q:Core.request{allowed q}) (left:Map.table & B.state) (right:(Map.table & B.state) & Ideal.state)
  : Lemma
      (requires Mapped.relation parse limit left right)
      (ensures G.joint_valid (Front.handler p dh original_limit limit q left)
        (Execution.step p dh original_limit limit q right) (joint q left right)
        (Simulation.related (Mapped.relation parse limit)))
  = match q with
    | Core.GetOutput h ->
      Read.call p dh original_limit limit parse h (fst left) (snd left) (snd (fst right)) (snd right);
      Read.binder_read p dh original_limit limit h (fst left) (snd left) (snd (fst right)) (snd right)
    | _ -> ()

let support (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (q:Core.request{allowed q}) (left:Map.table & B.state) (right:(Map.table & B.state) & Ideal.state)
  (post:E.result (Core.response q & (Map.table & B.state)) -> prop)
  : Lemma
      (requires Mapped.relation parse limit left right /\
        D.supported (Front.handler p dh original_limit limit q left) post)
      (ensures D.supported (joint q left right) (fun pair -> post (fst pair)))
  = (match q as request returns
      (predicate:(E.result (Core.response request & (Map.table & B.state)) -> prop) ->
        Lemma
          (requires allowed request /\ Mapped.relation parse limit left right /\
            D.supported (Front.handler p dh original_limit limit request left) predicate)
          (ensures D.supported (joint request left right) (fun pair -> predicate (fst pair)))) with
    | Core.GetOutput h -> fun predicate ->
      Read.support p dh original_limit limit h (fst left) (snd left) (snd (fst right)) (snd right) predicate
    | _ -> fun _ -> ()) post

let binder_access (parse:Check.transcript) (parent:H.handle) (args:bytes)
  : Lemma (Access.uses (Check.check_binder parse parent args) allowed)
  = match Check.early_secret parent,parse.binder args with
    | Some _,Some _ -> ()
    | _ -> ()

let check_access (parse:Check.transcript) (n:name) (parent:H.handle) (resuming:bool) (args:bytes)
  : Lemma (Access.uses (Check.check parse n parent resuming args) allowed)
  = binder_access parse parent args;
    (match parse.mode args with
     | Some Check.WithPSK | Some (Check.WithoutPSK _) | None -> ());
    assert (Access.uses (Check.authenticate parse parent args) allowed);
    if n = BIND then ()
    else if not (Check.separation n) then ()
    else if Check.early n then ()
    else match Check.dh_handle parent,parse.shares args with | Some _,Some _ -> () | _ -> ()

let approved (parse:Check.transcript) (limit:nat) (q:Core.request)
  (left:Map.table & B.state) (right:(Map.table & B.state) & Ideal.state) : prop =
  Mapped.relation parse limit left right /\ Evidence.approved parse (fst left) (snd left) q

let check_joint (parse:Check.transcript) (n:name) (parent:H.handle) (resuming:bool) (args:bytes)
  (left:Map.table & B.state) (right:(Map.table & B.state) & Ideal.state) =
  Coupled.run (Check.check parse n parent resuming args) joint left right

let checked (#a:Type0) (parse:Check.transcript) (q:Core.request) (initial:Map.table & B.state)
  (_:a) (next:Map.table & B.state) : prop =
  next == initial /\ Evidence.approved parse (fst initial) (snd initial) q

let upgrade (#a:Type0) (parse:Check.transcript) (limit:nat) (q:Core.request) (initial:Map.table & B.state)
  (left:E.result (a & (Map.table & B.state))) (right:E.result (a & ((Map.table & B.state) & Ideal.state)))
  : Lemma
      (requires Simulation.related (Mapped.relation parse limit) left right /\
        Hoare.outcome (checked #a parse q initial) left)
      (ensures Simulation.related (approved parse limit q) left right)
  = match left,right with | E.Win,E.Win | E.Normal _,E.Normal _ -> () | _ -> ()

let check (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (n:name) (parent:H.handle) (resuming:bool) (args:bytes)
  (left:Map.table & B.state) (right:(Map.table & B.state) & Ideal.state)
  : Lemma
      (requires Mapped.relation parse limit left right)
      (ensures G.joint_valid
        (E.run (Check.check parse n parent resuming args) (Front.handler p dh original_limit limit) left)
        (E.run (Check.check parse n parent resuming args) (Execution.step p dh original_limit limit) right)
        (check_joint parse n parent resuming args left right)
        (Simulation.related (approved parse limit (Core.Expand n parent resuming args))))
  = check_access parse n parent resuming args;
    Coupled.valid (Check.check parse n parent resuming args) allowed
      (Front.handler p dh original_limit limit) (Execution.step p dh original_limit limit)
      (Mapped.relation parse limit) joint
      (fun q l r -> call p dh original_limit limit parse q l r) left right;
    Front.check p dh original_limit limit parse n parent resuming args (fst left) (snd left);
    Hoare.sound (Check.check parse n parent resuming args) (Front.handler p dh original_limit limit)
      (fun _ next -> next == (fst left,snd left) /\
        Evidence.approved parse (fst left) (snd left) (Core.Expand n parent resuming args)) left;
    D.supported_mono
      (E.run (Check.check parse n parent resuming args) (Front.handler p dh original_limit limit) left)
      (Hoare.outcome #unit (fun _ next -> next == (fst left,snd left) /\
        Evidence.approved parse (fst left) (snd left) (Core.Expand n parent resuming args)))
      (Hoare.outcome (checked #unit parse (Core.Expand n parent resuming args) left));
    Coupled.support (Check.check parse n parent resuming args) allowed
      (Front.handler p dh original_limit limit) (Execution.step p dh original_limit limit)
      (Mapped.relation parse limit) joint
      (fun q l r -> call p dh original_limit limit parse q l r)
      (fun q l r post -> support p dh original_limit limit parse q l r post) left right
      (Hoare.outcome (checked #unit parse (Core.Expand n parent resuming args) left));
    R.support_rule
      (E.run (Check.check parse n parent resuming args) (Front.handler p dh original_limit limit) left)
      (E.run (Check.check parse n parent resuming args) (Execution.step p dh original_limit limit) right)
      (check_joint parse n parent resuming args left right) (Simulation.related (Mapped.relation parse limit))
      (Hoare.outcome (checked #unit parse (Core.Expand n parent resuming args) left))
      (Simulation.related (approved parse limit (Core.Expand n parent resuming args)))
      (fun x y -> upgrade parse limit (Core.Expand n parent resuming args) left x y)
