module Atlas.KeySchedule.ActiveRecordDirections

open FStar.Real
module A = Atlas.KeySchedule.ActiveRecordInstallation
module F = Atlas.KeySchedule.ActiveRecordParallel
module X = Atlas.KeySchedule.ActiveRecordDuplex
module C = TLS13.Crypto.Spec
module T = Atlas.KeySchedule.ActiveTrafficFinished
module PRF = Atlas.KeySchedule.ActiveTrafficPRF
module I = Atlas.KeySchedule.ActiveRecordIntegrityOracle
module V = Atlas.KeySchedule.ActiveRecordPrivacy
module D = SSProve.Distribution
module G = Atlas.KeySchedule.ActiveGhostScore
module Game = SSProve.Game

noeq type script (a:eqtype) =
  | Done : bool -> script a
  | Install : a -> bool -> (C.aead_nonce -> script a) -> script a
  | Record : a -> bool -> X.request -> (X.reply -> script a) -> script a

type enabled (a:eqtype) = a -> bool -> bool
let start (#a:eqtype) : enabled a = fun _ _ -> false
let mark (#a:eqtype) (live:enabled a) (addr:a) (dir:bool) : enabled a =
  fun key side -> (key = addr && side = dir) || live key side
let iv (dir:bool) (v:A.ivs) = if dir then snd v else fst v

let rec compile (#a:eqtype) (p:script a) (live:enabled a) (steps:nat) : Tot (A.script a) (decreases steps) =
  match p with | Done b -> A.Done b | _ -> if steps = 0 then A.Done false else match p with
    | Install addr dir k -> A.Install addr (fun r -> match r with | None -> A.Done false
      | Some v -> compile (k (iv dir v)) (mark live addr dir) (steps-1))
    | Record addr dir q k -> if live addr dir then A.Record addr dir q (fun r -> compile (k r) live (steps-1))
      else compile (k None) live (steps-1)
    | Done b -> A.Done b

let next (#a:eqtype) (#n:nat) (t:A.table a n{t.next <= n}) (addr:a) :
  pair:(A.index n & A.table a n){let i,u = pair in A.install t addr == (Some i,u) /\
    u.lookup addr == Some i /\ u.next <= t.next+1 /\ (forall other. other <> addr ==> u.lookup other == t.lookup other)} =
  let r,u = A.install t addr in
  A.allocation t addr addr;
  introduce forall other. other <> addr ==> u.lookup other == t.lookup other with (A.allocation t addr other);
  let Some i = r in i,u

let tracks (#a:eqtype) (#n:nat) (live:enabled a) (t:A.table a n) =
  forall addr dir. live addr dir ==> Some? (t.lookup addr)

// A successful install has no capacity-failure branch. Each instruction
// can create at most one slot; opening the opposite direction reuses it.
let rec run (#a:eqtype) (#n:nat) (m:F.service (F.port n)) (pub:F.handles (F.port n))
  (p:script a) (live:enabled a) (t:A.table a n{tracks live t}) (logs:F.logs (F.port n))
  (steps:nat{t.next+steps <= n+1}) (budget:nat) : Tot bool (decreases steps) =
  match p with | Done b -> b | _ -> if steps = 0 then false else match p with
  | Install addr dir k -> let i,u = next t addr in let marked = mark live addr dir in
    introduce forall other side. marked other side ==> Some? (u.lookup other) with
      (if other <> addr then eliminate forall key side. live key side ==> Some? (t.lookup key) with other side);
    run m pub (k (pub (A.port n i dir))) marked u logs (steps-1) budget
  | Record addr dir q k -> if not (live addr dir) then run m pub (k None) live t logs (steps-1) budget
    else if budget = 0 then false else
    let Some i = t.lookup addr in let port = A.port n i dir in let r,log = m port q (logs port) in
    run m pub (k r) live t (F.update logs port log) (steps-1) (budget-1)
  | Done b -> b

let rec exact (#a:eqtype) (#n:nat) (m:F.service (F.port n)) (pub:F.handles (F.port n))
  (p:script a) (live:enabled a) (t:A.table a n{tracks live t}) (logs:F.logs (F.port n))
  (steps:nat{t.next+steps <= n+1}) (remaining:nat{steps <= remaining}) (budget:nat) :
  Lemma (run m pub p live t logs steps budget ==
    A.run m pub (compile p live steps) t logs remaining budget) (decreases steps) =
  match p with | Done _ -> () | _ -> if steps > 0 then match p with
  | Install addr dir k ->
    let i,u = next t addr in let marked = mark live addr dir in
    introduce forall other side. marked other side ==> Some? (u.lookup other) with
      (if other <> addr then eliminate forall key side. live key side ==> Some? (t.lookup key) with other side);
    exact m pub (k (pub (A.port n i dir))) marked u logs (steps-1) (remaining-1) budget
  | Record addr dir q k -> if not (live addr dir) then (
      exact m pub (k None) live t logs (steps-1) remaining budget)
    else if budget > 0 then (
      let Some i = t.lookup addr in let port = A.port n i dir in let r,log = m port q (logs port) in
      exact m pub (k r) live t (F.update logs port log) (steps-1) (remaining-1) (budget-1))
  | Done _ -> ()

let bit (#a:eqtype) (#n:nat) (#s:Type0) (bank:F.bundle (F.port n) s) (p:script a)
  (steps:nat{steps <= n+1}) (budget:nat) (ideal:bool) (v:s) =
  run (bank.machine ideal v) (bank.public v) p start (A.initial n) F.empty steps budget

let compiled (#a:eqtype) (#n:nat) (#s:Type0) (bank:F.bundle (F.port n) s) (p:script a)
  (steps:nat{steps <= n+1}) (budget:nat) (ideal:bool) :
  Lemma (G.probability bank.samples (bit #a #n #s bank p steps budget ideal) ==
    G.probability bank.samples (A.bit #a #n #s bank (compile p start steps) steps budget ideal)) =
  let one (v:s) : Lemma (bit #a #n #s bank p steps budget ideal v ==
    A.bit #a #n #s bank (compile p start steps) steps budget ideal v) =
    exact (bank.machine ideal v) (bank.public v) p start (A.initial n) F.empty steps steps budget in
  FStar.Classical.forall_intro one;
  X.ext bank.samples (G.indicator (bit #a #n #s bank p steps budget ideal))
    (G.indicator (A.bit #a #n #s bank (compile p start steps) steps budget ideal))

let transport (#a:eqtype) (#n:nat) (#s:Type0) (steps:nat{steps <= n+1}) (budget:nat) (loss:real)
  (bank:F.hybrid (F.port n) s budget loss) (p:script a) :
  Lemma (Game.gap_le (G.probability bank.actual.samples (bit #a #n #s bank.actual p steps budget false))
    (G.probability bank.target.samples (bit #a #n #s bank.target p steps budget true)) loss) =
  A.install_hybrid #a #n #s steps budget loss bank (compile p start steps);
  compiled #a #n #s bank.actual p steps budget false; compiled #a #n #s bank.target p steps budget true

let traffic_security (#a:eqtype) (alg:C.aead_alg) (x:T.expand alg{forall s l. x s l == T.native alg s l})
  (h:PRF.hash{PRF.realizes h}) (n:nat) (steps:nat{steps <= n+1}) (budget:nat) (p:script a)
  (prf:real{0.0R <=. prf /\ PRF.prf h 2 prf})
  (auth:real{0.0R <=. auth /\ I.int_ctxt alg (D.Return ()) budget auth})
  (priv:real{0.0R <=. priv /\ V.privacy alg (D.Return ()) budget priv}) :
  Lemma (let bank = F.traffic_replacement alg x h n budget prf auth priv in
    Game.gap_le (G.probability bank.actual.samples (bit #a #n #(F.coins alg n) bank.actual p steps budget false))
      (G.probability bank.target.samples (bit #a #n #(F.coins alg n) bank.target p steps budget true))
      (of_int (n+1) *. ((prf +. prf) +. 2.0R *. (of_int budget *. auth +. priv)))) =
  transport #a #n #(F.coins alg n) steps budget (of_int (n+1) *. ((prf +. prf) +. 2.0R *. (of_int budget *. auth +. priv)))
    (F.traffic_replacement alg x h n budget prf auth priv) p
