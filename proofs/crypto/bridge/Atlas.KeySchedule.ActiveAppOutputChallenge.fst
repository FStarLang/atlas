module Atlas.KeySchedule.ActiveAppOutputChallenge

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Cut = Atlas.KeySchedule.ActiveCut
module Pair = Atlas.KeySchedule.ActiveAppNominatedPair
module Nom = Atlas.KeySchedule.ActiveAppNomination
module Out = Atlas.KeySchedule.ActiveAppFreshPair
module Loss = Atlas.KeySchedule.ActiveInstallLoss
module D = SSProve.Distribution
module F = TLS.OutputFunctionality
module Filter = Atlas.KeySchedule.TerminalFilter
module Log = TLS.Log
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.Encoding
module Plan = Atlas.KeySchedule.Plan
module Sched = Atlas.KeySchedule.NoPSKExecution
module App = Atlas.KeySchedule.ActiveAppInstall
module Agr = Atlas.KeySchedule.ActiveAgreement
module Fin = TLS13.Wire.Generated.Finished

// Only the public shares and the transcript through server Finished enter
// these addresses. Neither the application outputs nor the DH secret do.
let transcript_addresses (client server:TLS13.Crypto.Spec.x25519_public) (through:TLS13.Bytes.bytes) : Out.client & Out.server =
  let nodes = Sched.make_nodes (DH.encode client) (DH.encode server) [] (X.from_bytes through) in
  Plan.address nodes.client_application,Plan.address nodes.server_application

let addresses (v:N.agreement) = transcript_addresses v.client_share v.server_share v.through_finished

let local_addresses (point:N.point) (l:Agr.local) (tag:Fin.finished) :
  Lemma (addresses (Agr.observation point l tag) == (App.address App.ClientWrite l tag,App.address App.ServerWrite l tag)) =
  let x = DH.encode l.messages.client_public in let y = DH.encode l.messages.server_public in
  let t = X.from_bytes (Agr.finished l.messages tag) in
  let left = Sched.make_nodes x y [] t in let right = Sched.make_nodes x y (X.from_bytes (Agr.hellos l.messages)) t in
  assert (left.early == right.early /\ left.early_salt == right.early_salt);
  assert (left.handshake == right.handshake /\ left.handshake_salt == right.handshake_salt /\ left.master == right.master)

let nominated (#s:Type0) (st:T.state s) (i:N.sid) =
  if st.world.bad then None else match Cut.first i st.past with
  | Some r -> (match r.observed with | Some v ->
    if Cut.fresh r && r.intended = Some v.leaf_point && Cut.produced v r.prior then Some v else None
    | None -> None)
  | None -> None

let eligible (#s:Type0) (st:T.state s) (i:N.sid) :
  Lemma ((match nominated st i with | None -> None | Some v -> Some v.app) ==
    (if st.world.bad then None else N.nominated_keys st.world i)) =
  Pair.lookup st i;
  if not st.world.bad then match Cut.first i st.past with | None -> () | Some r ->
    (match r.observed with | Some _ | None -> ())

type stores (s:Type0) = T.state s -> F.state

let fresh (v:N.agreement) (db:F.state) =
  let c,s = addresses v in None? (Log.query c (db TLS.Types.CAT).log) && None? (Log.query s (db TLS.Types.SAT).log)

let trial (#s:Type0) (a:N.adversary) (db:stores s) (st:T.state s) (i:N.sid) = match nominated st i with
  | None -> 0.0R
  | Some v -> let c,s = addresses v in let f = Out.observe a st.world.public_log i (N.revealed st.world i) in
    if fresh v (db st) then Loss.real_install c (Loss.real_install s (Out.observation c s f)) (db st) else 0.0R

let charge (#s:Type0) (db:stores s) (st:T.state s) (i:N.sid) = match nominated st i with
  | None -> 0.0R
  | Some v -> let c,s = addresses v in if fresh v (db st) then Loss.cost c (db st) +. Loss.cost s (db st) else 1.0R

private let leaf (#s:Type0) (a:N.adversary) (db:stores s) (st:T.state s{not st.world.bad}) (i:N.sid) :
  Lemma (let ideal = Filter.win (Nom.selected a true st.world i) in
      trial a db st i <=. ideal /\ ideal <=. trial a db st i +. charge db st i) =
  eligible st i;
  match nominated st i with | None -> () | Some v ->
    if fresh v (db st) then (
      let c,s = addresses v in Out.fresh c s (db st) (Out.observe a st.world.public_log i (N.revealed st.world i));
      Out.random_answer a st.world i)
    else D.probability_bounds (Nom.selected a true st.world i) Filter.accepts

private let average (#t:Type0) (d:D.dist t) (x y e:t -> Tot real) :
  Lemma (requires D.supported d (fun i -> x i <=. y i /\ y i <=. x i +. e i))
    (ensures D.expect d x <=. D.expect d y /\ D.expect d y <=. D.expect d x +. D.expect d e) =
  D.supported_mono d (fun i -> x i <=. y i /\ y i <=. x i +. e i) (fun i -> x i <=. y i);
  D.supported_mono d (fun i -> x i <=. y i /\ y i <=. x i +. e i) (fun i -> y i <=. x i +. e i);
  D.expect_mono d x y; D.expect_mono d y (fun i -> x i +. e i); D.expect_add d x e

let at (#s:Type0) (a:N.adversary) (f:T.state s -> N.sid -> Tot real) (st:T.state s) =
  if st.world.bad then 0.0R else D.expect (a.nominate st.world.public_log) (f st)

private let bind_win (#s:Type0) (d:D.dist s) (k:s -> D.dist bool) (score:s -> Tot real)
  (out:D.dist bool{out == D.bind d k}) :
  Lemma (requires forall x. score x == Filter.win (k x))
    (ensures Filter.win out == D.expect d score) =
  D.expect_bind d k (D.indicator Filter.accepts);
  D.expect_ext d (fun x -> D.expect (k x) (D.indicator Filter.accepts)) score

let terminal (#s:Type0) (a:N.adversary) (db:stores s) (st:T.state s) :
  Lemma (let random = Filter.win (Nom.terminal a true st.world) in
    at a (trial a db) st <=. random /\ random <=. at a (trial a db) st +. at a (charge db) st) =
  if not st.world.bad then (
    let d = a.nominate st.world.public_log in let test = Nom.selected a true st.world in
    let score i = Filter.win (test i) in
    FStar.Classical.forall_intro (leaf a db st);
    D.supported_all d (fun i -> trial a db st i <=. score i /\ score i <=. trial a db st i +. charge db st i);
    average d (trial a db st) score (charge db st);
    bind_win d test score (Nom.terminal a true st.world))

let random (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (db:stores s) :
  Lemma (let law = T.experiment b k a.act in let ideal = Filter.win (Nom.run b k a true) in
    let actual = D.expect law (at a (trial a db)) in
    actual <=. ideal /\ ideal <=. actual +. D.expect law (at a (charge db))) =
  let law = T.experiment b k a.act in let game (st:T.state s) = Nom.terminal a true st.world in
  let score (st:T.state s) = Filter.win (game st) in
  FStar.Classical.forall_intro (terminal a db);
  D.supported_all law (fun st -> at a (trial a db) st <=. score st /\ score st <=. at a (trial a db) st +. at a (charge db) st);
  average law (at a (trial a db)) score (at a (charge db));
  Pair.chronology b k a true;
  bind_win law game score (Nom.run b k a true)

let scores (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (db:stores s) =
  let law = T.experiment b k a.act in
  D.expect law (at a (trial a db)), D.expect law (at a (charge db))

let component (#s #t:Type0) (loss:bool) (b:N.limits) (k:N.kernel s) (f:t -> N.adversary) (db:stores s) (rho:t) =
  let v = scores b k (f rho) db in if loss then snd v else fst v

let provision (#s #t:Type0) (b:N.limits) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (db:N.setup s -> stores s) (z:N.setup s) =
  let (|pub,k|) = z in
  D.expect coins (component false b k (f pub) (db z)), D.expect coins (component true b k (f pub) (db z))

private let at_setup (#s #t:Type0) (b:N.limits) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (db:N.setup s -> stores s) (z:N.setup s) :
  Lemma (let row = provision b coins f db z in let p = Filter.win (Nom.at b coins f true z) in
    fst row <=. p /\ p <=. fst row +. snd row) =
  let (|pub,k|) = z in let zz:N.setup s = (|pub,k|) in
  let lo = component false b k (f pub) (db zz) in let err = component true b k (f pub) (db zz) in
  let game rho = Nom.run b k (f pub rho) true in let score rho = Filter.win (game rho) in
  assert (Nom.at b coins f true (|pub,k|) == D.bind coins (fun rho -> Nom.run b k (f pub rho) true)) by (FStar.Tactics.trefl ());
  assert (provision b coins f db (|pub,k|) ==
    (D.expect coins (component false b k (f pub) (db (|pub,k|))),
     D.expect coins (component true b k (f pub) (db (|pub,k|))))) by (FStar.Tactics.trefl ());
  let one rho : Lemma (lo rho <=. score rho /\ score rho <=. lo rho +. err rho) =
    random b k (f pub rho) (db zz) in
  FStar.Classical.forall_intro one;
  D.supported_all coins (fun rho -> lo rho <=. score rho /\ score rho <=. lo rho +. err rho);
  average coins lo score err;
  bind_win coins game score (Nom.at b coins f true z)

let budget (#s #t:Type0) (loss:bool) (b:N.limits) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (db:N.setup s -> stores s) (z:N.setup s) =
  let v = provision b coins f db z in if loss then snd v else fst v

let sampled (#s #t:Type0) (b:N.limits) (setup:N.law (N.setup s)) (coins:N.law t)
  (f:N.public_setup -> t -> N.adversary) (db:N.setup s -> stores s) :
  Lemma (let lo = D.expect setup (budget false b coins f db) in
    let err = D.expect setup (budget true b coins f db) in let p = Filter.win (Nom.experiment b setup coins f true) in
    lo <=. p /\ p <=. lo +. err) =
  let lo = budget false b coins f db in let err = budget true b coins f db in
  let game = Nom.at b coins f true in let score z = Filter.win (game z) in
  FStar.Classical.forall_intro (at_setup b coins f db);
  D.supported_all setup (fun z -> lo z <=. score z /\ score z <=. lo z +. err z);
  average setup lo score err;
  bind_win setup game score (Nom.experiment b setup coins f true)
