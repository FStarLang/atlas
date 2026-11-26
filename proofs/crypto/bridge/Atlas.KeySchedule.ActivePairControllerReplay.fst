module Atlas.KeySchedule.ActivePairControllerReplay

open FStar.Real
module Gen = Atlas.KeySchedule.ActivePairPrivateGenerate
module Sc = Atlas.KeySchedule.ActivePairSimulatorScore
module Reads = Atlas.KeySchedule.ActivePairAdaptiveReads
module V = Atlas.KeySchedule.ActivePairAdaptiveScore
module A = Atlas.KeySchedule.Adaptive
module R = Atlas.KeySchedule.ActivePairIdealReads
module I = Atlas.KeySchedule.ActivePairIdealPrefix
module Index = Atlas.KeySchedule.ActiveIssuanceIndex
module Install = Atlas.KeySchedule.ActiveAppInstall
module N = Atlas.KeySchedule.NoPSKExecution
module F = TLS.OutputFunctionality
module Sim = TLS.OutputSimulator
module H = TLS.Handles
module K = TLS.Store
module S = TLS.Secrets
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution

#set-options "--z3rlimit 10"

let recorded (r:N.nodes) (kc ks:R.answer) : F.state =
  Install.install (Sc.server r) (Install.install (Sc.client r) F.initial (fst kc).value) (fst ks).value

let replay (r:N.nodes) (go:Sc.resume) (kc ks:R.answer) : A.code =
  O.sample (D.map I.bit (E.run (go kc ks) F.step (recorded r kc ks)))

let real_bit (z:E.result (bool & TLS.Components.state)) : bool = E.resolve false z

let real_leaf (r:N.nodes) (go:Sc.resume) (kc ks:R.answer)
  (step:E.handler TLS.Core.request TLS.Core.response TLS.Components.state) (s:TLS.Components.state) :
  Lemma (D.probability (E.run (replay r go kc ks) step s) real_bit ==
    Gen.probability (go kc ks) (recorded r kc ks)) =
  let d = E.run (go kc ks) F.step (recorded r kc ks) in
  E.run_sample (D.map I.bit d) step s (D.indicator real_bit);
  D.expect_map_as d I.bit (fun bit -> D.indicator real_bit (E.Normal (bit,s))) (D.indicator I.bit)

private let rec sample (m:V.model) (d:D.dist bool) (st:Sim.state) (store:F.state) :
  Lemma (ensures V.score m (O.sample d) st store == D.probability d (fun b -> b)) (decreases d) =
  match d with | D.Return _ | D.Abort -> () | D.Choice l r | D.Weighted _ l r -> sample m l st store; sample m r st store

let leaf (m:V.model) (r:N.nodes) (go:Sc.resume) (kc ks:R.answer) (st:Sim.state) (store:F.state) :
  Lemma (V.score m (replay r go kc ks) st store == Gen.probability (go kc ks) (recorded r kc ks)) =
  let d = E.run (go kc ks) F.step (recorded r kc ks) in
  sample m (D.map I.bit d) st store;
  D.expect_map_as d I.bit (D.indicator (fun b -> b)) (D.indicator I.bit)

private let once (h:Install.output0) (store:F.state{store (H.name_of h) == K.empty (H.name_of h)})
  (k:unit -> R.program) :
  Lemma (Gen.probability (O.Call #F.request #F.response #bool (F.Fresh h) k) store ==
    D.expect (S.uniform (S.width TLS.Types.SHA256)) (fun key -> Gen.probability (k ()) (Install.install h store key))) =
  let q = F.Fresh h in let obs = Index.observe_call q k (D.indicator I.bit) in
  let draws = S.uniform (S.width TLS.Types.SHA256) in
  let branch (key:S.secret) : D.dist (E.result (unit & F.state)) =
    match TLS.Log.collision_action TLS.Log.F 0 true key (store (H.name_of h)).log.entries with
    | TLS.Log.Allow -> D.Return (E.Normal ((),Install.install h store key)) | TLS.Log.Abort -> D.Abort | TLS.Log.Win -> D.Return E.Win in
  Install.fresh h store;
  assert (F.step (F.Fresh h) store == D.bind (S.uniform (S.width TLS.Types.SHA256)) branch);
  Index.call q k store (D.indicator I.bit) (O.Call #F.request #F.response #bool q k);
  D.expect_bind draws branch obs;
  let each (v:S.secret) : Lemma (D.expect (branch v) obs == Gen.probability (k ()) (Install.install h store v)) =
    assert (branch v == D.Return (E.Normal ((),Install.install h store v))) in
  FStar.Classical.forall_intro each;
  D.expect_ext draws (fun v -> D.expect (branch v) obs) (fun key -> Gen.probability (k ()) (Install.install h store key))

private let read (r:N.nodes) (go:Sc.resume) (u v:S.secret) :
  Lemma (let kc = R.honest u in let ks = R.honest v in let st = recorded r kc ks in
    Gen.probability (Reads.reads r go) st == Gen.probability (go kc ks) st) =
  let c = Sc.client r in let h = Sc.server r in let kc = R.honest u in let ks = R.honest v in
  let first = Install.install c F.initial u in let s = Install.install h first v in
  Install.installed c F.initial u; Install.installed h first v;
  assert (s (H.name_of c) == first (H.name_of c));
  Install.read c u s; Install.read h v s;
  E.call_normal #F.request #bool #F.state #F.response (F.Read c)
    (fun kc -> O.Call (F.Read h) (fun ks -> go kc ks)) F.step s s kc;
  E.call_normal #F.request #bool #F.state #F.response (F.Read h) (fun ks -> go kc ks) F.step s s ks

let inner (r:N.nodes) (go:Sc.resume) (u v:S.secret) =
  Gen.probability (go (R.honest u) (R.honest v)) (recorded r (R.honest u) (R.honest v))

private let draws = S.uniform (S.width TLS.Types.SHA256)
private let following (r:N.nodes) (go:Sc.resume) (_:unit) = Reads.reads r go
private let second (r:N.nodes) (go:Sc.resume) (_:unit) : R.program =
  O.Call #F.request #F.response #bool (F.Fresh (Sc.server r)) (following r go)

let average (r:N.nodes) (go:Sc.resume) :
  Lemma (Gen.probability (Reads.trial r go) F.initial ==
    D.expect draws (fun u -> D.expect draws (inner r go u))) =
  let each (u:S.secret) : Lemma (Gen.probability (second r go ()) (Install.install (Sc.client r) F.initial u) == D.expect draws (inner r go u)) =
    let first = Install.install (Sc.client r) F.initial u in
    calc (==) {
      Gen.probability (second r go ()) first;
      == {once (Sc.server r) first (following r go)}
      D.expect draws (fun v -> Gen.probability (following r go ()) (Install.install (Sc.server r) first v));
      == {let per (v:S.secret) : Lemma (Gen.probability (following r go ()) (Install.install (Sc.server r) first v) == inner r go u v) = read r go u v in
          FStar.Classical.forall_intro per;
          D.expect_ext draws (fun v -> Gen.probability (following r go ()) (Install.install (Sc.server r) first v)) (inner r go u)}
      D.expect draws (inner r go u);
    } in
  calc (==) {
    Gen.probability (Reads.trial r go) F.initial;
    == {assert (Reads.trial r go == O.Call #F.request #F.response #bool (F.Fresh (Sc.client r)) (second r go)) by (FStar.Tactics.trefl ());
        once (Sc.client r) F.initial (second r go)}
    D.expect draws (fun u -> Gen.probability (second r go ()) (Install.install (Sc.client r) F.initial u));
    == {FStar.Classical.forall_intro each;
        D.expect_ext draws (fun u -> Gen.probability (second r go ()) (Install.install (Sc.client r) F.initial u)) (fun u -> D.expect draws (inner r go u))}
    D.expect draws (fun u -> D.expect draws (inner r go u));
  }

let simulated (m:V.model) (r:N.nodes) (go:Sc.resume) (st:Sim.state) : Sc.resume =
  fun kc ks -> V.run m (replay r go kc ks) st

let equivalent (m:V.model) (r:N.nodes) (go:Sc.resume) (st:Sim.state) :
  Lemma (let sim = simulated m r go st in
    Gen.probability (Reads.trial r sim) F.initial == Gen.probability (Reads.trial r go) F.initial) =
  let sim = simulated m r go st in
  average r sim; average r go;
  let each (u:S.secret) : Lemma (D.expect draws (inner r sim u) == D.expect draws (inner r go u)) =
    let per (v:S.secret) : Lemma (inner r sim u v == inner r go u v) =
      leaf m r go (R.honest u) (R.honest v) st (recorded r (R.honest u) (R.honest v)) in
    FStar.Classical.forall_intro per; D.expect_ext draws (inner r sim u) (inner r go u) in
  FStar.Classical.forall_intro each;
  D.expect_ext draws (fun u -> D.expect draws (inner r sim u)) (fun u -> D.expect draws (inner r go u))

let normalized (r:N.nodes) (go:Sc.resume) :
  Lemma (Gen.probability (Reads.trial r go) F.initial ==
    Gen.probability (Sc.ideal (Sc.client r) (Sc.server r) go) F.initial) =
  Sc.ideal_eta (Sc.client r) (Sc.server r) go F.initial

let upper (r:N.nodes) (go:Sc.resume) (cost:real{0.0R <=. cost}) :
  Lemma (requires forall u v. inner r go u v <=. cost)
    (ensures Gen.probability (Sc.ideal (Sc.client r) (Sc.server r) go) F.initial <=. cost) =
  let each u : Lemma (D.expect draws (inner r go u) <=. cost) =
    introduce forall v. inner r go u v <=. cost with (eliminate forall u v. inner r go u v <=. cost with u v);
    D.supported_all draws (fun v -> inner r go u v <=. cost); V.upper draws (inner r go u) cost in
  FStar.Classical.forall_intro each;
  D.supported_all draws (fun u -> D.expect draws (inner r go u) <=. cost);
  V.upper draws (fun u -> D.expect draws (inner r go u)) cost;
  normalized r go; average r go

let ext (r:N.nodes) (f g:Sc.resume) (eq:(u:S.secret -> v:S.secret -> Lemma (inner r f u v == inner r g u v))) :
  Lemma (Gen.probability (Sc.ideal (Sc.client r) (Sc.server r) f) F.initial ==
    Gen.probability (Sc.ideal (Sc.client r) (Sc.server r) g) F.initial) =
  normalized r f; normalized r g; average r f; average r g;
  let each (u:S.secret) : Lemma (D.expect draws (inner r f u) == D.expect draws (inner r g u)) =
    FStar.Classical.forall_intro (eq u); D.expect_ext draws (inner r f u) (inner r g u) in
  FStar.Classical.forall_intro each;
  D.expect_ext draws (fun u -> D.expect draws (inner r f u)) (fun u -> D.expect draws (inner r g u))

let ideal (m:V.model) (r:N.nodes) (go:Sc.resume) (st:Sim.state) :
  Lemma (let sim = simulated m r go st in
    Gen.probability (Sc.ideal (Sc.client r) (Sc.server r) sim) F.initial ==
    Gen.probability (Sc.ideal (Sc.client r) (Sc.server r) go) F.initial) =
  normalized r go; normalized r (simulated m r go st);
  equivalent m r go st
