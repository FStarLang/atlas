module Atlas.KeySchedule.ActivePairPrivateScore

open FStar.Real
module Prefix = Atlas.KeySchedule.ActivePairPrivatePrefix
module DHProof = Atlas.KeySchedule.ActivePairPrivateDH
module S = Atlas.KeySchedule.ActivePairSimulatorScore
module I = Atlas.KeySchedule.ActivePairIdealPrefix
module R = Atlas.KeySchedule.ActivePairIdealReads
module N = Atlas.KeySchedule.NoPSKExecution
module Plan = Atlas.KeySchedule.Plan
module P = Atlas.KeySchedule.ActivePairSimulatorPrefix
module DHX = Atlas.KeySchedule.DHExecution
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module F = TLS.OutputFunctionality
module Sim = TLS.OutputSimulator
module Map = TLS.Mapping
module Core = TLS.Core
module H = TLS.Handles
module B = TLS.Components
module C = TLS.Crypto
module E = SSProve.Stopped
module O = SSProve.Oracle
module D = SSProve.Distribution
module Ho = SSProve.Hoare
module CT = SSProve.Context
module Cmd = Atlas.KeySchedule.ActivePairPrivateCommands

#set-options "--z3rlimit 10"

let resume (pr:C.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (limit:nat)
  (r:N.nodes) (go:S.resume) (z:E.result (unit & Sim.state)) : R.program =
  match z with | E.Win -> O.Ret false | E.Normal (_,st) -> S.experiment pr dh parse limit r st go

private let convex (w a b z:real) : Lemma (requires 0.0R <=. w /\ w <=. 1.0R /\ a <=. z /\ b <=. z)
  (ensures w *. a +. (1.0R -. w) *. b <=. z) = ()

private let score (#a:Type0) (d:D.dist a) (k:a -> R.program) (store:F.state) =
  D.probability (E.run (O.bind (O.sample d) k) F.step store) I.bit

private let rec sampled (#a:Type0) (d:D.dist a) (pred:a -> prop) (k:a -> R.program) (store:F.state) (bound:real) :
  Lemma (requires D.supported d pred /\ 0.0R <=. bound /\
    (forall z. pred z ==> D.probability (E.run (k z) F.step store) I.bit <=. bound))
    (ensures score d k store <=. bound) (decreases d) =
  match d with | D.Abort | D.Return _ -> ()
  | D.Choice l r -> sampled l pred k store bound; sampled r pred k store bound;
    assert (score d k store == (score l k store +. score r k store) /. 2.0R)
  | D.Weighted w l r -> sampled l pred k store bound; sampled r pred k store bound;
    let p = D.weight_value w in
    assert (score d k store == p *. score l k store +. (1.0R -. p) *. score r k store);
    convex p (score l k store) (score r k store) bound

let setup (pr:C.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (limit:nat) (r:N.nodes)
  (st:Sim.state) (go:S.resume) : R.program =
  O.bind (CT.reduce (Plan.program (P.first r)) (F.implementation (Sim.simulate pr dh 0 limit parse)) st)
    (resume pr dh parse limit r go)

let bound_setup (pr:C.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (limit x y:nat)
  (hello fin:TLS.Types.bytes) (r:N.nodes{N.layout x y hello fin r /\ N.compatible parse x y hello hello})
  (shared:SSProve.Word.word 256) (s:B.state{N.initial s x y shared}) (go:S.resume) (store:F.state) :
  Lemma (let h = H.dh_handle x y in let st = Map.put Map.initial h h,s in
    D.probability (E.run (setup pr dh parse limit r st go) F.step store) I.bit <=.
    D.probability (E.run (S.ideal (S.client r) (S.server r) go) F.step store) I.bit) =
  let h = H.dh_handle x y in let st:Sim.state = Map.put Map.initial h h,s in
  let c = S.client r in let sh = S.server r in let key = Plan.address r.handshake in
  let p = Plan.program (P.first r) in let d = E.run p (Cmd.local pr dh 0 limit) st in
  let bound = D.probability (E.run (S.ideal c sh go) F.step store) I.bit in
  let k = resume pr dh parse limit r go in
  D.probability_bounds (E.run (S.ideal c sh go) F.step store) I.bit;
  Prefix.checked pr dh 0 limit parse x y shared hello fin r s;
  let each (z:E.result (unit & Sim.state){Ho.outcome (Prefix.honest r) z}) :
    Lemma (D.probability (E.run (k z) F.step store) I.bit <=. bound) =
    match z with
    | E.Win -> ()
    | E.Normal ((),(m,t)) ->
      assert (Prefix.honest r () (m,t));
      assert (Atlas.KeySchedule.ActivePairPrivateMappedPlan.self m (Plan.address r.handshake));
      let unpack (h:H.handle) : Lemma (requires Atlas.KeySchedule.ActivePairPrivateMappedPlan.self m h)
        (ensures m h == Some h) = () in
      unpack (Plan.address r.handshake);
      match (t.stores TLS.Types.HS).keys (Plan.address r.handshake) with | None -> () | Some v ->
        S.compare pr dh parse limit x y hello fin r (Plan.address r.handshake) m t v.TLS.Store.value store go in
  FStar.Classical.forall_intro each;
  sampled d (Ho.outcome (Prefix.honest r)) k store bound

let after_combine (pr:C.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (limit:nat) (r:N.nodes)
  (go:S.resume) (z:E.result (H.handle & Sim.state)) : R.program =
  match z with | E.Win -> O.Ret false | E.Normal (_,st) -> setup pr dh parse limit r st go

let experiment (pr:C.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (limit x y:nat) (r:N.nodes)
  (st:Sim.state) (go:S.resume) : R.program =
  O.bind (F.implementation (Sim.simulate pr dh 0 limit parse) (Core.Combine x y) st)
    (after_combine pr dh parse limit r go)

let simulator (pr:C.primitives) (parse:TLS.Check.transcript) (limit:nat) (f:X.functions{X.realizes f})
  (client server:DHProof.seed) (hello fin:TLS.Types.bytes)
  (r:N.nodes{let x = DH.encode (f.public client) in let y = DH.encode (f.public server) in
    N.layout x y hello fin r /\ N.compatible parse x y hello hello}) :
  g:S.game (S.client r) (S.server r){forall go. g.run go == experiment pr (DH.completion f) parse limit
    (DH.encode (f.public client)) (DH.encode (f.public server)) r
    (Map.initial,DHX.written f server (DHX.written f client B.initial)) go} =
  let x = DH.encode (f.public client) in let y = DH.encode (f.public server) in let dh = DH.completion f in
  let t = DHX.combined f client server in let s = DHX.written f server (DHX.written f client B.initial) in
  let run = experiment pr dh parse limit x y r (Map.initial,s) in
  let law (go:S.resume) (store:F.state) : Lemma (D.probability (E.run (run go) F.step store) I.bit <=.
    D.probability (E.run (S.ideal (S.client r) (S.server r) go) F.step store) I.bit) =
    DHProof.checked pr 0 limit parse f client server;
    bound_setup pr dh parse limit x y hello fin r (DH.shared f (DH.encode client) y) t go store in
  {S.run=run; S.bound=law}
