module TLS.MappingCheckedState

module H = TLS.Handles
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module Map = TLS.Mapping
module History = TLS.MappingEndpointHistory
module Front = TLS.MappingFront
module Evidence = TLS.MappingEvidence
module State = TLS.EndpointState
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution
module Context = SSProve.Context
module Hoare = SSProve.Hoare
module Prefix = SSProve.HoarePrefix

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let invariant (parse:Check.transcript) (limit:nat) (state:Map.table & B.state) : prop =
  History.invariant limit (fst state) (snd state) /\ Evidence.invariant parse (fst state) (snd state)

let mapped (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (q:Core.request) (state:Map.table & B.state)
  : Lemma
      (requires invariant parse limit state /\ Evidence.approved parse (fst state) (snd state) q)
      (ensures D.supported (Front.handler p dh original_limit limit q state)
        (Hoare.outcome #(Core.response q) (fun _ next -> invariant parse limit next)))
  = let m,s = state in
    let program = Map.implementation original_limit q m in
    let d = E.run program (History.core_step p dh limit) s in
    History.implementation p dh original_limit limit q m s;
    Hoare.sound program (History.core_step p dh limit) (History.post #(Core.response q) limit m s q) s;
    let per_result (x:E.result (E.result (Core.response q & Map.table) & B.state){
        Hoare.outcome (History.post #(Core.response q) limit m s q) x}) : Lemma
      (Hoare.outcome #(Core.response q) (fun _ next -> invariant parse limit next) (Context.merge x))
      = match x with
        | E.Win | E.Normal (E.Win,_) -> ()
        | E.Normal (E.Normal (_,next_m),next) -> Evidence.advance parse m next_m s next q in
    FStar.Classical.forall_intro per_result;
    D.supported_mono d (Hoare.outcome (History.post #(Core.response q) limit m s q))
      (fun x -> Hoare.outcome #(Core.response q) (fun _ next -> invariant parse limit next) (Context.merge x));
    D.supported_map d Context.merge (Hoare.outcome #(Core.response q) (fun _ next -> invariant parse limit next))

let invoke (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (q:Core.request) (state:Map.table & B.state)
  : Lemma
      (requires invariant parse limit state /\ Evidence.approved parse (fst state) (snd state) q)
      (ensures Hoare.wp (O.invoke q) (Front.handler p dh original_limit limit)
        (fun _ next -> invariant parse limit next) state)
  = mapped p dh original_limit limit parse q state;
    Hoare.invoke q (Front.handler p dh original_limit limit) (fun _ next -> invariant parse limit next) state

let front (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (q:Core.request) (state:Map.table & B.state)
  : Lemma
      (requires invariant parse limit state)
      (ensures Hoare.wp (Check.front parse q) (Front.handler p dh original_limit limit)
        (fun _ next -> invariant parse limit next) state)
  = (match q as request returns
      (state:(Map.table & B.state){invariant parse limit state} ->
        Lemma (Hoare.wp (Check.front parse request) (Front.handler p dh original_limit limit)
          (fun _ next -> invariant parse limit next) state)) with
    | Core.Expand n parent resuming args -> fun state ->
      let m,s = state in
      Front.check p dh original_limit limit parse n parent resuming args m s;
      assert (Check.front parse (Core.Expand n parent resuming args) ==
        O.bind #Core.request #Core.response #unit #H.handle (Check.check parse n parent resuming args)
          (fun _ -> O.invoke (Core.Expand n parent resuming args))) by (FStar.Tactics.trefl ());
      Hoare.bind_rule (Check.check parse n parent resuming args)
        (fun _ -> O.invoke (Core.Expand n parent resuming args)) (Front.handler p dh original_limit limit)
        (fun _ next -> next == (m,s) /\ Evidence.approved parse m s (Core.Expand n parent resuming args))
        (fun _ next -> invariant parse limit next)
        (fun _ next -> invoke p dh original_limit limit parse (Core.Expand n parent resuming args) next) state
    | _ -> fun state -> invoke p dh original_limit limit parse q state) state

let initialized (#a:Type0) (p:C.primitives) (dh:Core.dh) (original_limit limit:nat)
  (parse:Check.transcript) (adversary:O.code Core.request Core.response a)
  : Lemma
      (D.supported
        (E.run (O.link adversary (Check.front parse)) (Front.handler p dh original_limit limit) (Map.initial,B.initial))
        (Hoare.outcome #a (fun _ next -> invariant parse limit next)))
  = State.initial limit;
    TLS.MappingHistory.initial ();
    TLS.MappingCoverage.initial ();
    Evidence.initial parse;
    Prefix.link_invariant adversary (Check.front parse) (Front.handler p dh original_limit limit)
      (invariant parse limit) (fun q state -> front p dh original_limit limit parse q state) (Map.initial,B.initial);
    Hoare.sound (O.link adversary (Check.front parse)) (Front.handler p dh original_limit limit)
      (fun _ next -> invariant parse limit next) (Map.initial,B.initial)
