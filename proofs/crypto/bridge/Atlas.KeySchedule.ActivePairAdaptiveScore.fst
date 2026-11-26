module Atlas.KeySchedule.ActivePairAdaptiveScore

open FStar.Real
module Gen = Atlas.KeySchedule.ActivePairPrivateGenerate
module Cmd = Atlas.KeySchedule.ActivePairPrivateCommands
module PD = Atlas.KeySchedule.ActivePairPrivateDH
module DH = Atlas.KeySchedule.DH
module DX = Atlas.KeySchedule.DHExecution
module X = Atlas.KeySchedule.X25519
module U = Atlas.KeySchedule.Entropy
module S = Atlas.KeySchedule.ActiveFocusedStartup
module R = Atlas.KeySchedule.ActiveFocusedRefresh
module A = Atlas.KeySchedule.Adaptive
module K = Atlas.KeySchedule.ActivePairKeyGame
module HK = Atlas.KeySchedule.ActivePairHandshakeKeys
module G = Atlas.KeySchedule.ActivePairHelloGame
module Start = Atlas.KeySchedule.ActivePairStartupGame
module Core = TLS.Core
module F = TLS.OutputFunctionality
module Sim = TLS.OutputSimulator
module B = TLS.Components
module Map = TLS.Mapping
module CT = SSProve.Context
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution

#set-options "--z3rlimit 10"

noeq type model = {pr:TLS.Crypto.primitives; f:X.functions; parse:TLS.Check.transcript; limit:nat}
let impl (m:model) = F.implementation (Sim.simulate m.pr (DH.completion m.f) 0 m.limit m.parse)
let finish (z:E.result (bool & Sim.state)) : Atlas.KeySchedule.ActivePairIdealReads.program =
  O.Ret (E.resolve false z)
let run (m:model) (p:A.code) (s:Sim.state) = O.bind (CT.reduce p (impl m) s) finish
let score (m:model) (p:A.code) (s:Sim.state) (store:F.state) = Gen.probability (run m p s) store

let rec samples (#v:Type0) (m:model) (d:D.dist v) (k:v -> A.code) (s:Sim.state) (store:F.state) :
  Lemma (ensures score m (O.bind (O.sample d) k) s store == D.expect d (fun a -> score m (k a) s store)) (decreases d) =
  match d with | D.Abort | D.Return _ -> ()
  | D.Weighted _ l r | D.Choice l r -> samples m l k s store; samples m r k s store

let choice (m:model) (w:D.weight) (p q:A.code) (s:Sim.state) (store:F.state) :
  Lemma (score m (O.Choose w p q) s store == D.weight_value w *. score m p s store +.
    (1.0R -. D.weight_value w) *. score m q s store) = ()

private let cont (m:model) (k:nat -> A.code) (z:E.result (nat & Sim.state)) =
  match z with | E.Win -> O.Ret E.Win | E.Normal (v,t) -> CT.reduce (k v) (impl m) t

let gen (m:model) (k:nat -> A.code) (tab:Map.table) (s:B.state) (store:F.state) :
  Lemma (score m (O.Call (Core.Generate DH.group_id) k) (tab,s) store == D.expect (U.sample 32)
    (fun seed -> score m (k (DH.encode (m.f.public seed))) (tab,DX.written m.f seed s) store)) =
  let dh = DH.completion m.f in let q = Core.Generate DH.group_id in
  let st:Sim.state = tab,s in let d = Cmd.local m.pr dh 0 m.limit (Core.Generate DH.group_id) st in
  let resume = cont m k in
  let rec distribute (d:D.dist (E.result (nat & Sim.state))) :
    Lemma (ensures Gen.probability (O.bind (O.bind (O.sample d) resume) finish) store ==
      D.expect d (fun z -> Gen.probability (O.bind (resume z) finish) store)) (decreases d) =
    match d with | D.Abort | D.Return _ -> () | D.Weighted _ l r | D.Choice l r -> distribute l; distribute r in
  assert (CT.reduce (O.Call #Core.request #Core.response #bool (Core.Generate DH.group_id) k) (impl m) st ==
    O.bind (impl m (Core.Generate DH.group_id) st) (cont m k)) by (FStar.Tactics.trefl ());
  Cmd.checked m.pr dh 0 m.limit m.parse (Core.Generate DH.group_id) st;
  distribute d;
  PD.generated m.pr 0 m.limit m.f tab s (fun z -> Gen.probability (O.bind (resume z) finish) store);
  D.expect_ext (U.sample 32)
    (fun seed -> Gen.probability (O.bind (resume (E.Normal (DH.encode (m.f.public seed),(tab,DX.written m.f seed s)))) finish) store)
    (fun seed -> score m (k (DH.encode (m.f.public seed))) (tab,DX.written m.f seed s) store)

private let convex (w:D.weight) (a b c:real) :
  Lemma (requires a <=. c /\ b <=. c) (ensures D.weight_value w *. a +. (1.0R -. D.weight_value w) *. b <=. c) = ()

let rec upper (#v:Type0) (d:D.dist v) (f:v -> Tot real) (c:real{0.0R <=. c}) :
  Lemma (requires D.supported d (fun x -> f x <=. c)) (ensures D.expect d f <=. c) (decreases d) =
  match d with | D.Return _ | D.Abort -> () | D.Choice l r -> upper l f c; upper r f c
  | D.Weighted w l r -> upper l f c; upper r f c; convex w (D.expect l f) (D.expect r f) c

let sampled (#v:Type0) (m:model) (d:D.dist v) (k:v -> A.code) (s:Sim.state) (store:F.state) (c:real{0.0R <=. c}) :
  Lemma (requires D.supported d (fun v -> score m (k v) s store <=. c))
    (ensures score m (O.bind (O.sample d) k) s store <=. c) =
  samples m d k s store; upper d (fun v -> score m (k v) s store) c

private let all (#v:Type0) (m:model) (d:D.dist v) (k:v -> A.code) (s:Sim.state) (store:F.state) (c:real{0.0R <=. c})
  (law:(v:v -> Lemma (score m (k v) s store <=. c))) :
  Lemma (score m (O.bind (O.sample d) k) s store <=. c) =
  FStar.Classical.forall_intro law; D.supported_all d (fun v -> score m (k v) s store <=. c);
  sampled m d k s store c

let generated (m:model) (k:nat -> A.code) (tab:Map.table) (s:B.state) (store:F.state) (c:real{0.0R <=. c})
  (law:(x:PD.seed -> Lemma (score m (k (DH.encode (m.f.public x))) (tab,DX.written m.f x s) store <=. c))) :
  Lemma (score m (O.Call (Core.Generate DH.group_id) k) (tab,s) store <=. c) =
  let f = fun seed -> score m (k (DH.encode (m.f.public seed))) (tab,DX.written m.f seed s) store in
  FStar.Classical.forall_intro law; D.supported_all (U.sample 32) (fun seed -> f seed <=. c);
  upper (U.sample 32) f c; gen m k tab s store;
  D.expect_ext (U.sample 32) f (fun seed -> score m (k (DH.encode (m.f.public seed))) (tab,DX.written m.f seed s) store)

let startup (m:model) (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (h:S.hist) (k:S.next bool)
  (tab:Map.table) (s:B.state) (store:F.state) (c:real{0.0R <=. c})
  (law:(r:S.draw -> x:S.draw -> aux:S.draw -> Lemma
    (score m (k r (S.pk m.f x) aux) (tab,S.state m.f s x) store <=. c))) :
  Lemma (score m (S.startup policy h k) (tab,s) store <=. c) =
  let second (r:S.draw) : Lemma (score m (S.second policy h k r) (tab,s) store <=. c) =
    let hs = S.extend h (Some? r) in let w = policy hs 32 in
    let third (x:S.draw) : Lemma (score m (S.third policy hs k r (S.pk m.f x)) (tab,S.state m.f s x) store <=. c) =
      let pk = S.pk m.f x in
      all m (S.coins policy (S.extend hs (Some? pk))) (k r pk) (tab,S.state m.f s x) store c (law r x) in
    third None;
    let cont = S.generated policy hs k r in let fail = S.third policy hs k r None in
    let good = O.Call #Core.request #Core.response #bool (Core.Generate DH.group_id) cont in
    generated m cont tab s store c (fun v -> third (Some v));
    choice m w fail good (tab,s) store;
    convex w (score m fail (tab,s) store) (score m good (tab,s) store) c in
  all m (S.coins policy h) (S.second policy h k) (tab,s) store c second

let refresh (m:model) (w:D.weight) (fail:A.code) (k:R.next bool)
  (tab:Map.table) (s:B.state) (store:F.state) (c:real{0.0R <=. c})
  (law:(r:R.nonce -> x:PD.seed -> aux:R.aux -> Lemma
    (score m (k r (DH.encode (m.f.public x)) aux) (tab,DX.written m.f x s) store <=. c))) :
  Lemma (requires score m fail (tab,s) store <=. c) (ensures score m (R.refresh w fail k) (tab,s) store <=. c) =
  let fresh (r:R.nonce) : Lemma (score m (R.fresh k r) (tab,s) store <=. c) =
    let tail (x:PD.seed) : Lemma (score m (R.tail k r (DH.encode (m.f.public x))) (tab,DX.written m.f x s) store <=. c) =
      all m (U.sample 64) (k r (DH.encode (m.f.public x))) (tab,DX.written m.f x s) store c (law r x) in
    generated m (R.tail k r) tab s store c tail in
  all m (U.sample 32) (R.fresh k) (tab,s) store c fresh;
  let good = O.bind (O.sample (U.sample 32)) (R.fresh k) in
  choice m w fail good (tab,s) store;
  convex w (score m fail (tab,s) store) (score m good (tab,s) store) c
