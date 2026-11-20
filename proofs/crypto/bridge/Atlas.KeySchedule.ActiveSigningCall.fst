module Atlas.KeySchedule.ActiveSigningCall

open FStar.Real
module A = Atlas.KeySchedule.ActivePrefix
module S = Atlas.KeySchedule.Signing
module G = Atlas.KeySchedule.ActiveDisclosure
module R = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module E = Atlas.KeySchedule.Entropy
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module V = Atlas.KeySchedule.ClientSignature
module O = SSProve.Oracle
module D = SSProve.Distribution
module QB = SSProve.QueryBound

type reply = bool & option B.bytes

// The first component is for the local RNG-history simulation only. A
// successful draw can still yield a failed ECDSA operation.
let observed (f:S.functions) (m:S.message) (v:option S.nonce) : reply =
  Some? v, S.evaluate f m 4096 v

let attempt (#n:nat) (t:A.transcript n) (w:D.weight) (k:reply -> G.strategy n)
  : G.strategy n =
  O.Choose w (O.Call (G.Sign t) (fun _ -> k (false,None)))
    (O.Call (G.Sign t) (fun sigopt -> k (true,sigopt)))

let budget (#n:nat) (t:A.transcript n) (w:D.weight) (k:reply -> G.strategy n) (q:nat)
  : Lemma (requires forall x. QB.bounded (k x) q) (ensures QB.bounded (attempt t w k) (q+1)) = ()

let branches (#n:nat) (input:A.cv_input n) (leaf:B.bytes) (v:V.verifier)
  (sign:G.signing) (sk:C.p256_private) (t:A.transcript n) (w:D.weight) (k:reply -> G.strategy n)
  (seen:A.calls n) (exposed bad:bool) : Lemma (
    let cont x = G.run input leaf v sign sk (k x) (t::seen) exposed bad in
    G.run input leaf v sign sk (attempt t w k) seen exposed bad ==
    D.Weighted w (D.bind (sign (input t)) (fun _ -> cont (false,None)))
      (D.bind (sign (input t)) (fun s -> cont (true,s)))) =
  assert_norm (G.run input leaf v sign sk (attempt t w k) seen exposed bad == D.Weighted w
    (D.bind (sign (input t)) (fun _ -> G.run input leaf v sign sk (k (false,None)) (t::seen) exposed bad))
    (D.bind (sign (input t)) (fun s -> G.run input leaf v sign sk (k (true,s)) (t::seen) exposed bad)))

// The oracle may use and discard an independent signature on RNG failure.
// Thus every native attempt is logged before the continuation, without
// granting the reduction access to a challenge signing key or its nonces.
let native_draw (rng:R.source) (policy:R.failure_policy) (history:RT.trace)
  : Lemma (requires R.per_call rng policy)
    (ensures (let w = policy (RT.public_history history) 32 in
      D.equivalent (rng history 32) (Atlas.KeySchedule.EntropyFactor.presampled 32 w))) =
  let w = policy (RT.public_history history) 32 in
  assert (D.equivalent (rng history 32) (E.attempt 32 w));
  Atlas.KeySchedule.EntropyFactor.attempt_equivalent 32 w

// Keep the sampler abstract here: the equality uses its unit mass, not
// the representation of the 256-bit uniform choice tree.
private let weighted (#a #b:Type0) (w:D.weight) (l r:D.dist a) (l' r':D.dist b)
  (f:a -> Tot real) (g:b -> Tot real)
  : Lemma (requires D.expect l f == D.expect l' g /\ D.expect r f == D.expect r' g)
    (ensures D.expect (D.Weighted w l r) f == D.expect (D.Weighted w l' r') g) = ()

private let bind_score (#a #b:Type0) (d:D.dist a) (cont:a -> D.dist b)
  (f:b -> Tot real) (score:a -> Tot real)
  : Lemma (requires forall x. D.expect (cont x) f == score x)
    (ensures D.expect (D.bind d cont) f == D.expect d score) =
  D.expect_bind d cont f;
  D.expect_ext d (fun x -> D.expect (cont x) f) score

private let simulate (#a:Type0) (seed:D.dist S.nonce) (f:S.functions) (m:S.message)
  (w:D.weight) (k:reply -> D.dist a) (test:a -> Tot real)
  : Lemma (requires D.mass seed == 1.0R)
    (ensures (
      let oracle = D.map (f.sign m) seed in
      let sample = D.Weighted w (D.Return None) (D.map (fun x -> Some x) seed) in
      D.expect (D.Weighted w (D.bind oracle (fun _ -> k (false,None)))
        (D.bind oracle (fun s -> k (true,s)))) test ==
      D.expect sample (fun v -> D.expect (k (observed f m v)) test))) =
  let oracle = D.map (f.sign m) seed in
  let g v = D.expect (k (observed f m v)) test in
  let failure = g None in
  let ok s = D.expect (k (true,s)) test in
  let sampled x = g (Some x) in
  D.expect_map_as seed (f.sign m) (fun _ -> 1.0R) (fun _ -> 1.0R);
  bind_score oracle (fun _ -> k (false,None)) test (fun _ -> failure);
  Atlas.KeySchedule.EntropyFactor.constant oracle failure;
  bind_score oracle (fun s -> k (true,s)) test ok;
  D.expect_map_as seed (f.sign m) ok sampled;
  D.expect_map_as seed (fun x -> Some x) g sampled;
  weighted w (D.bind oracle (fun _ -> k (false,None))) (D.bind oracle (fun s -> k (true,s)))
    (D.Return None) (D.map (fun x -> Some x) seed) test g;
  D.expect_ext (D.Weighted w (D.Return None) (D.map (fun x -> Some x) seed)) g
    (fun v -> D.expect (k (observed f m v)) test)

let native_call (#n:nat) (input:A.cv_input n) (leaf:B.bytes) (sk:C.p256_private)
  (v:V.verifier) (f:S.functions) (sign:G.signing)
  (seed:D.dist S.nonce) (w:D.weight) (draws:D.dist (option S.nonce))
  (t:A.transcript n) (k:reply -> G.strategy n) (seen:A.calls n) (exposed bad:bool)
  (test:bool -> Tot real)
  : Lemma (requires D.mass seed == 1.0R /\ sign (input t) == D.map (f.sign (input t)) seed /\
      D.equivalent draws (D.Weighted w (D.Return None) (D.map (fun x -> Some x) seed)))
    (ensures (
      let run p calls = G.run input leaf v sign sk p calls exposed bad in
      D.expect (run (attempt t w k) seen) test ==
        D.expect draws (fun draw ->
          D.expect (run (k (observed f (input t) draw)) (t::seen)) test))) =
  branches input leaf v sign sk t w k seen exposed bad;
  simulate seed f (input t) w (fun x -> G.run input leaf v sign sk (k x) (t::seen) exposed bad) test;
  eliminate forall score. D.expect draws score ==
    D.expect (D.Weighted w (D.Return None) (D.map (fun x -> Some x) seed)) score
    with (fun draw -> D.expect (G.run input leaf v sign sk
      (k (observed f (input t) draw)) (t::seen) exposed bad) test)
