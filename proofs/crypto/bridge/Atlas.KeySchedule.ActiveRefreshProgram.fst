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

private let compiled (#a:Type0) (#n:nat) (#c:pos) (setup:U.provisioning c) (input:A.cv_input n)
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
