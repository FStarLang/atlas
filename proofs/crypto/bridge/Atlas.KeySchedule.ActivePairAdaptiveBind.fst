module Atlas.KeySchedule.ActivePairAdaptiveBind

open FStar.Real
module V = Atlas.KeySchedule.ActivePairAdaptiveScore
module A = Atlas.KeySchedule.Adaptive
module I = Atlas.KeySchedule.ActivePairIdealPrefix
module Sim = TLS.OutputSimulator
module F = TLS.OutputFunctionality
module Core = TLS.Core
module E = SSProve.Stopped
module O = SSProve.Oracle
module D = SSProve.Distribution
module X = SSProve.Context

#set-options "--z3rlimit 10"

type both = Sim.state & F.state
let step (m:V.model) : E.handler Core.request Core.response both = X.interpret (V.impl m) F.step
let bit (z:E.result (bool & both)) = D.indicator (fun b -> b) (E.resolve false z)

let joint (m:V.model) (p:A.code) (s:Sim.state) (store:F.state) :
  Lemma (V.score m p s store == D.expect (E.run p (step m) (s,store)) bit) =
  let prog = X.reduce p (V.impl m) s in let full = V.run m p s in
  assert (V.run m p s == O.bind (X.reduce p (V.impl m) s) (fun z -> O.Ret (E.resolve false z))) by (FStar.Tactics.trefl ());
  X.resolve_observe prog F.step store false (D.indicator (fun b -> b));
  E.observe_return full F.step store false;
  D.expect_map_as (E.run full F.step store) (E.resolve false) (D.indicator (fun b -> b)) (D.indicator I.bit);
  X.sound p (V.impl m) F.step s store bit;
  D.expect_ext (E.run prog F.step store) (fun z -> D.indicator (fun b -> b) (E.resolve false (X.merge z)))
    (fun z -> bit (X.merge z));
  calc (==) {
    V.score m p s store;
    == {} D.probability (E.observe full F.step (D.Return store) false) (fun b -> b);
    == {} D.expect (E.run prog F.step store) (fun z -> D.indicator (fun b -> b) (E.resolve false (X.merge z)));
    == {} D.expect (E.run prog F.step store) (fun z -> bit (X.merge z));
    == {} D.expect (E.run p (step m) (s,store)) bit;
  }

let tail (#a:Type0) (m:V.model) (k:a -> A.code) (z:E.result (a & both)) : real =
  match z with | E.Win -> 0.0R | E.Normal (v,(s,store)) -> V.score m (k v) s store

let bind (#a:Type0) (m:V.model) (p:O.code Core.request Core.response a) (k:a -> A.code) (s:Sim.state) (store:F.state) :
  Lemma (V.score m (O.bind p k) s store == D.expect (E.run p (step m) (s,store)) (tail m k)) =
  joint m (O.bind p k) s store;
  E.run_bind p k (step m) (s,store) bit;
  E.expect_bind (E.run p (step m) (s,store)) (fun vs -> E.run (k (fst vs)) (step m) (snd vs)) bit;
  let obs = fun (z:E.result (a & both)) -> match z with | E.Win -> bit E.Win
    | E.Normal vs -> D.expect (E.run (k (fst vs)) (step m) (snd vs)) bit in
  let one (z:E.result (a & both)) : Lemma (obs z == tail m k z) =
    match z with | E.Win -> () | E.Normal (v,(t,u)) -> joint m (k v) t u in
  FStar.Classical.forall_intro one; D.expect_ext (E.run p (step m) (s,store)) obs (tail m k)

let observed (#a:Type0) (m:V.model) (k:a -> A.code) (store:F.state) (z:E.result (a & Sim.state)) =
  match z with | E.Win -> 0.0R | E.Normal (v,s) -> V.score m (k v) s store

let private_bind (#a:Type0) (m:V.model) (p:O.code Core.request Core.response a) (k:a -> A.code)
  (s:Sim.state) (store:F.state) (d:D.dist (E.result (a & Sim.state))) :
  Lemma (requires X.reduce p (V.impl m) s == O.sample d)
    (ensures V.score m (O.bind p k) s store == D.expect d (observed m k store)) =
  bind m p k s store;
  X.sound p (V.impl m) F.step s store (tail m k);
  X.sample_sound #F.request #a #Sim.state #F.state #F.response d F.step store (tail m k);
  D.expect_ext d (fun z -> match z with | E.Win -> tail m k (E.Win #(a & (Sim.state & F.state)))
    | E.Normal (v,t) -> tail m k (E.Normal #(a & (Sim.state & F.state)) (v,(t,store)))) (observed m k store);
  calc (==) {
    V.score m (O.bind p k) s store;
    == {} D.expect (E.run p (step m) (s,store)) (tail m k);
    == {} D.expect (E.run (X.reduce p (V.impl m) s) F.step store) (fun z -> tail m k (X.merge z));
    == {} D.expect (E.run (O.sample #F.request #F.response d) F.step store) (fun z -> tail m k (X.merge z));
    == {} D.expect d (fun z -> match z with | E.Win -> tail m k (E.Win #(a & (Sim.state & F.state)))
      | E.Normal (v,t) -> tail m k (E.Normal #(a & (Sim.state & F.state)) (v,(t,store))));
    == {} D.expect d (observed m k store);
  }
