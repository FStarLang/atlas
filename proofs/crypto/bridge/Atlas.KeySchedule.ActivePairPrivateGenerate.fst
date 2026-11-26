module Atlas.KeySchedule.ActivePairPrivateGenerate

open FStar.Real
module A = Atlas.KeySchedule.ActivePairPrivateDH
module Score = Atlas.KeySchedule.ActivePairPrivateScore
module Cmd = Atlas.KeySchedule.ActivePairPrivateCommands
module R = Atlas.KeySchedule.ActivePairIdealReads
module I = Atlas.KeySchedule.ActivePairIdealPrefix
module DH = Atlas.KeySchedule.DH
module DHX = Atlas.KeySchedule.DHExecution
module X = Atlas.KeySchedule.X25519
module Entropy = Atlas.KeySchedule.Entropy
module C = TLS.Crypto
module F = TLS.OutputFunctionality
module Core = TLS.Core
module Sim = TLS.OutputSimulator
module Map = TLS.Mapping
module B = TLS.Components
module E = SSProve.Stopped
module D = SSProve.Distribution
module O = SSProve.Oracle

#set-options "--z3rlimit 10"

type cont = nat -> Sim.state -> R.program
let after (k:cont) (z:E.result (nat & Sim.state)) : R.program =
  match z with | E.Win -> O.Ret false | E.Normal (v,st) -> k v st

let generate (pr:C.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (limit:nat) (st:Sim.state) (k:cont) : R.program =
  O.bind (F.implementation (Sim.simulate pr dh 0 limit parse) (Core.Generate DH.group_id) st) (after k)

let probability (p:R.program) (store:F.state) = D.probability (E.run p F.step store) I.bit

private let rec sampling (#a:Type0) (d:D.dist a) (k:a -> R.program) (store:F.state) :
  Lemma (ensures probability (O.bind (O.sample d) k) store == D.expect d (fun v -> probability (k v) store)) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> sampling l k store; sampling r k store

let one (pr:C.primitives) (f:X.functions) (parse:TLS.Check.transcript) (limit:nat) (m:Map.table) (s:B.state)
  (k:cont) (store:F.state) :
  Lemma (probability (generate pr (DH.completion f) parse limit (m,s) k) store ==
    D.expect (Entropy.sample 32) (fun a -> probability (k (DH.encode (f.public a)) (m,DHX.written f a s)) store)) =
  let dh = DH.completion f in let d = Cmd.local pr dh 0 limit (Core.Generate DH.group_id) (m,s) in
  Cmd.checked pr dh 0 limit parse (Core.Generate DH.group_id) (m,s);
  sampling d (after k) store;
  A.generated pr 0 limit f m s (fun z -> probability (after k z) store);
  D.expect_ext (Entropy.sample 32)
    (fun a -> probability (after k (E.Normal (DH.encode (f.public a),(m,DHX.written f a s)))) store)
    (fun a -> probability (k (DH.encode (f.public a)) (m,DHX.written f a s)) store)

type suffix = nat -> nat -> Sim.state -> R.program

let pair (pr:C.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (limit:nat) (s:Sim.state) (k:suffix) =
  generate pr dh parse limit s (fun x t -> generate pr dh parse limit t (k x))

let score (pr:C.primitives) (f:X.functions) (parse:TLS.Check.transcript) (limit:nat)
  (m:Map.table) (s:B.state) (k:suffix) (store:F.state) :
  Lemma (probability (pair pr (DH.completion f) parse limit (m,s) k) store ==
    D.expect (Entropy.independent 32 32) (fun (a,b) -> probability
      (k (DH.encode (f.public a)) (DH.encode (f.public b)) (m,DHX.written f b (DHX.written f a s))) store)) =
  let dh = DH.completion f in
  let first = fun x t -> generate pr dh parse limit t (k x) in
  one pr f parse limit m s first store;
  let inner = fun (a:A.seed) (b:A.seed) -> probability
    (k (DH.encode (f.public a)) (DH.encode (f.public b)) (m,DHX.written f b (DHX.written f a s))) store in
  let each (a:A.seed) : Lemma (probability (first (DH.encode (f.public a)) (m,DHX.written f a s)) store ==
    D.expect (Entropy.sample 32) (inner a)) =
    one pr f parse limit m (DHX.written f a s) (k (DH.encode (f.public a))) store;
    D.expect_ext (Entropy.sample 32)
      (fun b -> probability (k (DH.encode (f.public a)) (DH.encode (f.public b)) (m,DHX.written f b (DHX.written f a s))) store)
      (inner a) in
  FStar.Classical.forall_intro each;
  D.expect_ext (Entropy.sample 32) (fun a -> probability (first (DH.encode (f.public a)) (m,DHX.written f a s)) store)
    (fun a -> D.expect (Entropy.sample 32) (inner a));
  Entropy.independent_joint_expectation 32 32 inner;
  D.expect_ext (Entropy.independent 32 32) (fun (a,b) -> inner a b)
    (fun (a,b) -> probability (k (DH.encode (f.public a)) (DH.encode (f.public b)) (m,DHX.written f b (DHX.written f a s))) store)

module N = Atlas.KeySchedule.NoPSKExecution
module G = Atlas.KeySchedule.ActivePairSimulatorScore

let matches (parse:TLS.Check.transcript) (x y:nat) (a:TLS.Types.bytes) : b:bool{b <==> N.compatible parse x y a a} =
  parse.mode a = Some (TLS.Check.WithoutPSK TLS.Types.SHA256) && parse.shares a = Some (TLS.Handles.dh_handle x y)

let flight (pr:C.primitives) (f:X.functions) (parse:TLS.Check.transcript) (limit:nat)
  (hello:nat -> nat -> TLS.Types.bytes) (go:N.nodes -> G.resume) : suffix =
  fun x y st -> let msg = hello x y in
    if not (matches parse x y msg) then O.Ret false else
    let r = N.make_nodes x y msg [] in Score.experiment pr (DH.completion f) parse limit x y r st (go r)

private let rec upper (#a:Type0) (d:D.dist a) (c:real{0.0R <=. c}) :
  Lemma (ensures D.expect d (fun _ -> c) <=. c) (decreases d) =
  match d with | D.Return _ | D.Abort -> () | D.Choice l r | D.Weighted _ l r -> upper l c; upper r c

let from_initial (pr:C.primitives) (f:X.functions{X.realizes f}) (parse:TLS.Check.transcript)
  (limit:nat) (hello:nat -> nat -> TLS.Types.bytes) (go:N.nodes -> G.resume) (c:real{0.0R <=. c})
  (law:(r:N.nodes -> game:G.game (G.client r) (G.server r) -> Lemma (probability (game.run (go r)) F.initial <=. c))) :
  Lemma (probability (pair pr (DH.completion f) parse limit (Map.initial,B.initial) (flight pr f parse limit hello go)) F.initial <=. c) =
  let k = flight pr f parse limit hello go in
  let obs = fun (u,v) -> probability (k (DH.encode (f.public u)) (DH.encode (f.public v))
    (Map.initial,DHX.written f v (DHX.written f u B.initial))) F.initial in
  let each (seeds:A.seed & A.seed) : Lemma (obs seeds <=. c) =
    let u,v = seeds in let x = DH.encode (f.public u) in let y = DH.encode (f.public v) in let msg = hello x y in
    if matches parse x y msg then (
      let r = N.make_nodes x y msg [] in let game = Score.simulator pr parse limit f u v msg [] r in
      law r game;
      assert (game.run (go r) == Score.experiment pr (DH.completion f) parse limit x y r
        (Map.initial,DHX.written f v (DHX.written f u B.initial)) (go r))) in
  FStar.Classical.forall_intro each;
  let d = Entropy.independent 32 32 in
  D.supported_all d (fun seeds -> obs seeds <=. c);
  D.expect_mono d obs (fun _ -> c); upper d c;
  score pr f parse limit Map.initial B.initial k F.initial;
  D.expect_ext (Entropy.independent 32 32)
    (fun (u,v) -> probability (k (DH.encode (f.public u)) (DH.encode (f.public v))
      (Map.initial,DHX.written f v (DHX.written f u B.initial))) F.initial) obs
