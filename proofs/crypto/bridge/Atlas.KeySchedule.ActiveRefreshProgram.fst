module Atlas.KeySchedule.ActiveRefreshProgram

open FStar.Real
module I = Atlas.KeySchedule.ActiveCredentialProgram
module P = Atlas.KeySchedule.ActiveCredentialProjection
module U = Atlas.KeySchedule.ActiveCredentialUnion
module A = Atlas.KeySchedule.ActivePrefix
module V = Atlas.KeySchedule.ClientSignature
module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveServerClock
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module D = SSProve.Distribution
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module Random = Atlas.KeySchedule.RandomTrace
module Entropy = Atlas.KeySchedule.Entropy
module RT = TLS13.Crypto.RandomTrace

let rec coins (#a:Type0) (#n:nat) (#c:pos) (d:D.dist a) (k:a -> I.program n c)
  : Tot (I.program n c) (decreases d) =
  match d with
  | D.Return x -> k x
  | D.Abort -> O.Fail
  | D.Choice l r -> O.Flip (coins l k) (coins r k)
  | D.Weighted w l r -> O.Choose w (coins l k) (coins r k)

let rec cost (#a:Type0) (#n:nat) (#c:pos) (d:D.dist a) (k:a -> I.program n c) (q:nat)
  : Lemma (requires forall x. Q.bounded (k x) q) (ensures Q.bounded (coins d k) q) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> cost l k q; cost r k q | _ -> ()

// An RNG failure is a return of None, not a subdistribution abort.
let rec score (#a:Type0) (#n:nat) (#c:pos) (setup:U.provisioning c) (input:A.cv_input n)
  (v:V.verifier) (st:U.state n c) (test:U.state n c -> Tot real) (d:D.dist a) (k:a -> I.program n c)
  : Lemma (requires P.abort_free d)
    (ensures D.expect (I.play setup input v (coins d k) st) test ==
      D.expect d (fun x -> D.expect (I.play setup input v (k x) st) test)) (decreases d) =
  match d with
  | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r ->
    score setup input v st test l k;
    score setup input v st test r k

// An arbitrary normalized strategy may have an Abort on a zero-weight edge.
// Unlike the distribution, Fail in the credential game retains the old state.
private let mix (w x y:real) = w *. x +. (1.0R -. w) *. y
private let corrected (v m t:real) = v +. (1.0R -. m) *. t
// Stepwise: Z3 can stall on this nonlinear identity as a single query.
private let distr (w a b:real) : Lemma (w *. (a +. b) == w *. a +. w *. b) = ()
private let assoc (w a b:real) : Lemma (w *. (a *. b) == (w *. a) *. b) = ()
private let rdistr (a b t:real) : Lemma ((a +. b) *. t == a *. t +. b *. t) = ()
private let ring (w u x y a b t:real) : Lemma
  (w *. (x +. a *. t) +. u *. (y +. b *. t) == (w *. x +. u *. y) +. (w *. a +. u *. b) *. t) =
  distr w x (a *. t); distr u y (b *. t); assoc w a t; assoc u b t; rdistr (w *. a) (u *. b) t
private let lin (w l r:real) : Lemma
  (w *. (1.0R -. l) +. (1.0R -. w) *. (1.0R -. r) == 1.0R -. (w *. l +. (1.0R -. w) *. r)) =
  distr w 1.0R (0.0R -. l); distr (1.0R -. w) 1.0R (0.0R -. r)
private let mix_correction (w x y l r t:real) : Lemma
  (mix w (corrected x l t) (corrected y r t) == corrected (mix w x y) (mix w l r) t) =
  ring w (1.0R -. w) x y (1.0R -. l) (1.0R -. r) t; lin w l r

let rec score_with_abort (#a:Type0) (#n:nat) (#c:pos) (setup:U.provisioning c) (input:A.cv_input n)
  (v:V.verifier) (st:U.state n c) (test:U.state n c -> Tot real) (d:D.dist a) (k:a -> I.program n c)
  : Lemma (D.expect (I.play setup input v (coins d k) st) test ==
      D.expect d (fun x -> D.expect (I.play setup input v (k x) st) test) +.
      (1.0R -. D.mass d) *. test st) (decreases d) =
  let value x = D.expect (I.play setup input v (k x) st) test in
  match d with
  | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r ->
    score_with_abort setup input v st test l k;
    score_with_abort setup input v st test r k;
    (match d with
     | D.Weighted w _ _ -> mix_correction (D.weight_value w) (D.expect l value) (D.expect r value)
         (D.mass l) (D.mass r) (test st)
     | D.Choice _ _ -> mix_correction 0.5R (D.expect l value) (D.expect r value) (D.mass l) (D.mass r) (test st)
     | _ -> false_elim ())

type result (available cap:nat) = option (K.cursor & N.quantum CS.connection_state N.Server available cap)
type draw = option (B.bytes_of_len 128)
type replay (available cap:nat) = draw -> Tot (result available cap)

let concrete (before:CS.connection_state) (fuel:pos) (available cap:nat)
  : GTot (r:replay available cap{forall d. r d == SH.refresh before d fuel available cap}) =
  let failed = SH.refresh before None fuel available cap in
  let table = F.tabulate 128 (fun x -> if FStar.List.Tot.length x = 128 then
    SH.refresh before (Some (E.to_bytes x)) fuel available cap else None) None in
  let r (d:draw) : result available cap =
    match d with | None -> failed | Some b -> table (E.from_bytes b) in
  let law (d:draw) : Lemma (r d == SH.refresh before d fuel available cap) =
    match d with | None -> () | Some b -> E.bytes_inverse b in
  FStar.Classical.forall_intro law;
  r

let instruction (#n:nat) (#c:pos) (#available #cap:nat) (policy:Random.failure_policy)
  (history:N.rng_history) (r:replay available cap) (next:result available cap -> I.program n c) =
  coins (Entropy.attempt 128 (policy history 128)) (fun x -> next (r x))

let compiled (#a:Type0) (#n:nat) (#c:pos) (setup:U.provisioning c) (input:A.cv_input n)
  (v:V.verifier) (st:U.state n c) (test:U.state n c -> Tot real)
  (d:D.dist a{P.abort_free d}) (k:a -> I.program n c) (q:nat{forall x. Q.bounded (k x) q}) :
  Lemma (let p = coins d k in Q.bounded (I.compile p) q /\
    D.expect (U.run (U.oracle setup) (U.key setup) input (U.public setup) v (I.compile p) st) test ==
    D.expect d (fun x -> D.expect (I.play setup input v (k x) st) test)) =
  cost d k q;
  I.budget (coins d k) q;
  I.exact setup input v (coins d k) st test;
  score setup input v st test d k

let online (#n:nat) (#c:pos) (#available #cap:nat) (setup:U.provisioning c) (input:A.cv_input n)
  (v:V.verifier) (st:U.state n c) (test:U.state n c -> Tot real)
  (rng:Random.source) (policy:Random.failure_policy{Random.per_call rng policy}) (history:RT.trace)
  (r:replay available cap) (next:result available cap -> I.program n c) (q:nat)
  : Lemma (requires forall x. Q.bounded (next x) q)
    (ensures (let p = instruction policy (RT.public_history history) r next in
      Q.bounded (I.compile p) q /\
      D.expect (U.run (U.oracle setup) (U.key setup) input (U.public setup) v (I.compile p) st) test ==
      D.expect (rng history 128) (fun x -> D.expect (I.play setup input v (next (r x)) st) test))) =
  let w = policy (RT.public_history history) 128 in
  let d = Entropy.attempt 128 w in
  P.attempt 128 w;
  compiled setup input v st test d (fun x -> next (r x)) q;
  eliminate forall (h:RT.trace) (width:nat).
    D.equivalent (rng h width) (Random.ideal_source policy h width) with history 128;
  eliminate forall f. D.expect (rng history 128) f == D.expect d f
    with (fun x -> D.expect (I.play setup input v (next (r x)) st) test)

type classical_result (available cap:nat) = K.cursor & N.quantum CS.connection_state N.Server available cap

let classical (before:CS.connection_state{
    ~(TLS13.Impl.ConnectionState.Repr.client_hello_offers_hybrid before.cs_model.model_handshake.hs_client_hello)})
  (fuel:pos) (available cap:nat) :
  GTot (r:(draw -> Tot (classical_result available cap)){forall d. SH.refresh before d fuel available cap == Some (r d)}) =
  let replay = concrete before fuel available cap in
  let r (d:draw) : classical_result available cap =
    SH.classical_total before d fuel available cap;
    Some?.v (replay d) in
  FStar.Classical.forall_intro (fun (d:draw) -> SH.classical_total before d fuel available cap;
    assert (SH.refresh before d fuel available cap == Some (r d)));
  r

let draw_law (#a:Type0) (r:draw -> Tot a)
  (rng:Random.source) (policy:Random.failure_policy{Random.per_call rng policy}) (history:RT.trace)
  : d:N.law a{d == D.map r (rng history 128)} =
  let ideal = Random.ideal_source policy history 128 in
  eliminate forall (h:RT.trace) (width:nat).
    D.equivalent (rng h width) (Random.ideal_source policy h width) with history 128;
  eliminate forall f. D.expect (rng history 128) f == D.expect ideal f with (fun _ -> 1.0R);
  Entropy.attempt_normalized 128 (policy (RT.public_history history) 128);
  D.expect_map_as (rng history 128) r (fun _ -> 1.0R) (fun _ -> 1.0R);
  D.map r (rng history 128)

let classical_law (#av #cap:nat) (r:draw -> Tot (classical_result av cap)) = draw_law r

let draw_online (#a:Type0) (#n:nat) (#c:pos) (setup:U.provisioning c) (input:A.cv_input n)
  (v:V.verifier) (st:U.state n c) (test:U.state n c -> Tot real)
  (rng:Random.source) (policy:Random.failure_policy{Random.per_call rng policy}) (history:RT.trace)
  (r:draw -> Tot a) (budget:nat)
  (next:a -> Tot (p:I.program n c{Q.bounded p budget}))
  : Lemma (let k d = next (r d) in let code = coins (Random.ideal_source policy history 128) k in
    Q.bounded (I.compile code) budget /\
    D.expect (U.run (U.oracle setup) (U.key setup) input (U.public setup) v (I.compile code) st) test ==
    D.expect (draw_law r rng policy history) (fun q -> D.expect (I.play setup input v (next q) st) test)) =
  let ideal = Random.ideal_source policy history 128 in let k d = next (r d) in
  let score q = D.expect (I.play setup input v (next q) st) test in
  P.attempt 128 (policy (RT.public_history history) 128);
  compiled setup input v st test ideal k budget;
  D.expect_ext ideal (fun d -> D.expect (I.play setup input v (k d) st) test) (fun d -> score (r d));
  eliminate forall (h:RT.trace) (width:nat).
    D.equivalent (rng h width) (Random.ideal_source policy h width) with history 128;
  eliminate forall f. D.expect (rng history 128) f == D.expect ideal f with (fun d -> score (r d));
  D.expect_map_as (rng history 128) r score (fun d -> score (r d))

let classical_online (#n:nat) (#c:pos) (#av #cap:nat) (setup:U.provisioning c) (input:A.cv_input n)
  (v:V.verifier) (st:U.state n c) (test:U.state n c -> Tot real)
  (rng:Random.source) (policy:Random.failure_policy{Random.per_call rng policy}) (history:RT.trace)
  (r:draw -> Tot (classical_result av cap)) = draw_online setup input v st test rng policy history r
