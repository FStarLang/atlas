module Atlas.KeySchedule.ActivePairPrivateReduction

module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution
module X = SSProve.Context
module A = SSProve.Access
module B = TLS.Components
module F = TLS.OutputFunctionality
module Private = TLS.OutputPrivateSimulation
module Sim = TLS.OutputSimulator

#set-options "--z3rlimit 10"

let rec compose (#q #a #b:Type0) (#r:q -> Type0) (d:D.dist a) (k:a -> O.code q r b)
  (j:a -> D.dist b) :
  Lemma (requires forall v. k v == O.sample (j v))
    (ensures O.bind (O.sample d) k == O.sample (D.bind d j)) (decreases d) =
  match d with | D.Abort | D.Return _ -> ()
  | D.Choice l r | D.Weighted _ l r -> compose l k j; compose r k j

let rec sampled (#q #q' #a #s:Type0) (#r:q -> Type0) (#r':q' -> Type0)
  (p:O.code q r a) (impl:(x:q -> s -> O.code q' r' (E.result (r x & s))))
  (step:E.handler q r s) (allowed:q -> bool)
  (law:(x:q{allowed x} -> st:s -> Lemma (impl x st == O.sample (step x st)))) (st:s) :
  Lemma (requires A.uses p allowed)
    (ensures X.reduce p impl st == O.sample (E.run p step st)) (decreases p) =
  match p with | O.Fail | O.Ret _ -> ()
  | O.Flip l r | O.Choose _ l r -> sampled l impl step allowed law st; sampled r impl step allowed law st
  | O.Call req k ->
    let cont (z:E.result (r req & s)) : O.code q' r' (E.result (a & s)) =
      match z with | E.Win -> O.Ret E.Win | E.Normal (v,t) -> X.reduce (k v) impl t in
    let next (vs:r req & s) = E.run (k (fst vs)) step (snd vs) in
    let each (z:E.result (r req & s)) : Lemma (cont z == O.sample (E.finish next z)) =
      match z with | E.Win -> () | E.Normal (v,t) -> sampled (k v) impl step allowed law t in
    FStar.Classical.forall_intro each;
    law req st; compose (step req st) cont (E.finish next);
    assert (X.reduce (O.Call req k) impl st == O.bind (impl req st) (fun z ->
      match z with | E.Win -> O.Ret E.Win | E.Normal (v,t) -> X.reduce (k v) impl t)) by (FStar.Tactics.trefl ());
    assert (E.run (O.Call req k) step st == D.bind (step req st)
      (E.finish (fun vs -> E.run (k (fst vs)) step (snd vs)))) by (FStar.Tactics.trefl ())

let canonical (pr:TLS.Crypto.primitives) (dh:TLS.Core.dh) (limit:nat) (q orig:TLS.Core.request) (s:B.state) :
  Lemma (requires A.uses (TLS.Core.implementation dh true limit q) Private.allowed)
    (ensures Sim.canonical pr dh limit orig q s ==
      O.sample (E.run (TLS.Core.implementation dh true limit q) (B.step pr (TLS.EndpointPolicies.endpoint limit)) s)) =
  sampled (TLS.Core.implementation dh true limit q) (Sim.backend pr limit orig)
    (B.step pr (TLS.EndpointPolicies.endpoint limit)) Private.allowed (fun req st -> Private.program pr limit orig req st) s
