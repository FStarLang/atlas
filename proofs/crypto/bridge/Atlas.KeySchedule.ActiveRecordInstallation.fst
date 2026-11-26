module Atlas.KeySchedule.ActiveRecordInstallation

open FStar.Real
open FStar.Pervasives
module F = Atlas.KeySchedule.ActiveRecordParallel
module T = Atlas.KeySchedule.ActiveTrafficFinished
module PRF = Atlas.KeySchedule.ActiveTrafficPRF
module X = Atlas.KeySchedule.ActiveRecordDuplex
module C = TLS13.Crypto.Spec
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module Game = SSProve.Game
module I = Atlas.KeySchedule.ActiveRecordIntegrityOracle
module V = Atlas.KeySchedule.ActiveRecordPrivacy

type index (n:nat) = i:nat{i <= n}
type ivs = C.aead_nonce & C.aead_nonce

let rec port (n:nat) (i:index n) (dir:bool) : Tot (F.port n) (decreases n) =
  if n = 0 then dir else if i = 0 then Inl #bool #(F.port (n-1)) dir
  else Inr #bool #(F.port (n-1)) (port (n-1) (i-1) dir)

let rec distinct (n:nat) (i j:index n) (left right:bool) :
  Lemma (port n i left == port n j right <==> i == j /\ left == right) (decreases n) =
  if n > 0 && i > 0 && j > 0 then distinct (n-1) (i-1) (j-1) left right

noeq type table (a:eqtype) (n:nat) = {
  next:v:nat{v <= n+1};
  lookup:a -> option (index n);
  below:squash (forall addr (i:index n). lookup addr == Some i ==> i < next);
  unique:squash (forall a b (i:index n). lookup a == Some i /\ lookup b == Some i ==> a == b)
}

let initial (#a:eqtype) (n:nat) : table a n = {next=0;lookup=(fun _ -> None);below=();unique=()}
let insert (#a:eqtype) (#n:nat) (t:table a n) (addr:a{None? (t.lookup addr) /\ t.next <= n}) : table a n =
  let lookup (b:a) : option (index n) = if b = addr then Some t.next else t.lookup b in
  introduce forall a b (i:index n). lookup a == Some i /\ lookup b == Some i ==> a == b with (
    if a = addr || b = addr then () else ());
  {next=t.next+1;lookup;below=();unique=()}

let install (#a:eqtype) (#n:nat) (t:table a n) (addr:a) : option (index n) & table a n =
  match t.lookup addr with | Some i -> Some i,t
  | None -> if t.next <= n then Some t.next,insert t addr else None,t

let allocation (#a:eqtype) (#n:nat) (t:table a n) (addr other:a) :
  Lemma (let i,u = install t addr in u.lookup addr == i /\
    (Some? (t.lookup addr) ==> u == t) /\ (addr <> other ==> u.lookup other == t.lookup other) /\
    (None? i <==> None? (t.lookup addr) /\ t.next == n+1)) =
  match t.lookup addr with | Some _ -> () | None -> if t.next <= n then () else ()

noeq type script (a:eqtype) =
  | Done : bool -> script a
  | Install : a -> (option ivs -> script a) -> script a
  | Record : a -> bool -> X.request -> (X.reply -> script a) -> script a

let visible (#n:nat) (pub:F.handles (F.port n)) (i:option (index n)) : option ivs =
  match i with | None -> None | Some j -> Some (pub (port n j false),pub (port n j true))

// An instruction limit bounds local administrative work. Only dispatched
// seals/opens consume the independent record-query budget.
let rec compile (#a:eqtype) (#n:nat) (p:script a) (t:table a n) (steps:nat) (pub:F.handles (F.port n)) :
  Tot (X.script (F.port n)) (decreases steps) =
  match p with | Done b -> X.Done b
  | Install addr k -> if steps = 0 then X.Done false else
    let i,u = install t addr in compile (k (visible pub i)) u (steps-1) pub
  | Record addr dir q k -> if steps = 0 then X.Done false else
    match t.lookup addr with
    | None -> compile (k None) t (steps-1) pub
    | Some i -> X.Ask (port n i dir) q (fun r -> compile (k r) t (steps-1) pub)

let rec run (#a:eqtype) (#n:nat) (m:F.service (F.port n)) (pub:F.handles (F.port n))
  (p:script a) (t:table a n) (logs:F.logs (F.port n)) (steps budget:nat) : Tot bool (decreases steps) =
  match p with | Done b -> b
  | Install addr k -> if steps = 0 then false else
    let i,u = install t addr in run m pub (k (visible pub i)) u logs (steps-1) budget
  | Record addr dir q k -> if steps = 0 then false else
    match t.lookup addr with
    | None -> run m pub (k None) t logs (steps-1) budget
    | Some i -> if budget = 0 then false else
      let d = port n i dir in let r,next = m d q (logs d) in
      run m pub (k r) t (F.update logs d next) (steps-1) (budget-1)

let rec exact (#a:eqtype) (#n:nat) (m:F.service (F.port n)) (pub:F.handles (F.port n))
  (p:script a) (t:table a n) (logs:F.logs (F.port n)) (steps budget:nat) :
  Lemma (run m pub p t logs steps budget == F.run m (compile p t steps pub) logs budget) (decreases steps) =
  match p with | Done _ -> ()
  | Install addr k -> if steps > 0 then
    (let i,u = install t addr in exact m pub (k (visible pub i)) u logs (steps-1) budget)
  | Record addr dir q k -> if steps > 0 then
    (match t.lookup addr with | None -> exact m pub (k None) t logs (steps-1) budget
     | Some i -> if budget > 0 then (
       let d = port n i dir in let r,next = m d q (logs d) in
       exact m pub (k r) t (F.update logs d next) (steps-1) (budget-1)))

let bit (#a:eqtype) (#n:nat) (#s:Type0) (game:F.bundle (F.port n) s) (p:script a)
  (steps budget:nat) (ideal:bool) (x:s) =
  run (game.machine ideal x) (game.public x) p (initial n) F.empty steps budget

let compiled_score (#a:eqtype) (#n:nat) (#s:Type0) (game:F.bundle (F.port n) s) (p:script a)
  (steps budget:nat) (ideal:bool) :
  Lemma (G.probability game.samples (bit game p steps budget ideal) ==
    F.score game (compile p (initial n) steps) budget ideal) =
  let test = compile p (initial n) steps in
  let one (x:s) : Lemma (bit game p steps budget ideal x == F.bit game test budget ideal x) =
      exact (game.machine ideal x) (game.public x) p (initial n) F.empty steps budget in
  FStar.Classical.forall_intro one; X.ext game.samples (G.indicator (bit game p steps budget ideal))
      (G.indicator (F.bit game (compile p (initial n) steps) budget ideal))

let reduction (#a:eqtype) (#n:nat) (#s:Type0) (game:F.bundle (F.port n) s) (p:script a)
  (steps budget:nat) (loss:real) (secure:F.secure game budget loss) :
  Lemma (Game.gap_le (G.probability game.samples (bit game p steps budget false))
    (G.probability game.samples (bit game p steps budget true)) loss) =
  compiled_score game p steps budget false; compiled_score game p steps budget true; secure (compile p (initial n) steps)

let security (#a:eqtype) (alg:C.aead_alg) (n steps budget:nat) (p:script a)
  (auth:real{0.0R <=. auth /\ I.int_ctxt alg (D.Return ()) budget auth})
  (priv:real{0.0R <=. priv /\ V.privacy alg (D.Return ()) budget priv}) :
  Lemma (let bank = F.fleet alg n budget auth priv in
    Game.gap_le (G.probability bank.game.samples (bit bank.game p steps budget false))
      (G.probability bank.game.samples (bit bank.game p steps budget true))
      (of_int (n+1) *. (2.0R *. (of_int budget *. auth +. priv)))) =
  reduction #a #n #(F.coins alg n) (F.fleet alg n budget auth priv).game p steps budget
    (of_int (n+1) *. (2.0R *. (of_int budget *. auth +. priv))) (F.fleet alg n budget auth priv).bound

let install_hybrid (#a:eqtype) (#n:nat) (#s:Type0) (steps budget:nat) (loss:real)
  (bank:F.hybrid (F.port n) s budget loss) (p:script a) :
  Lemma (Game.gap_le (G.probability bank.actual.samples (bit bank.actual p steps budget false))
    (G.probability bank.target.samples (bit bank.target p steps budget true)) loss) =
  compiled_score bank.actual p steps budget false; compiled_score bank.target p steps budget true;
  bank.comparison (compile p (initial n) steps)

let traffic_security (#a:eqtype) (alg:C.aead_alg) (x:T.expand alg{forall s l. x s l == T.native alg s l})
  (h:PRF.hash{PRF.realizes h}) (n steps budget:nat) (p:script a)
  (prf:real{0.0R <=. prf /\ PRF.prf h 2 prf})
  (auth:real{0.0R <=. auth /\ I.int_ctxt alg (D.Return ()) budget auth})
  (priv:real{0.0R <=. priv /\ V.privacy alg (D.Return ()) budget priv}) :
  Lemma (let bank = F.traffic_replacement alg x h n budget prf auth priv in
    Game.gap_le (G.probability bank.actual.samples (bit bank.actual p steps budget false))
      (G.probability bank.target.samples (bit bank.target p steps budget true))
      (of_int (n+1) *. ((prf +. prf) +. 2.0R *. (of_int budget *. auth +. priv)))) =
  install_hybrid #a #n #(F.coins alg n) steps budget
    (of_int (n+1) *. ((prf +. prf) +. 2.0R *. (of_int budget *. auth +. priv)))
    (F.traffic_replacement alg x h n budget prf auth priv) p
