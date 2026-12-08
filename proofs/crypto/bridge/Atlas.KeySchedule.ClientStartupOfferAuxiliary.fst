module Atlas.KeySchedule.ClientStartupOfferAuxiliary

(* The hybrid-offer counterpart of [ClientStartupAuxiliary]: given the two
   presampled secrets (X25519 exponent [s], hybrid initiator seed [hs]), the
   startup draws are a public sample (random, the two success bits and the
   P-256 draw) whose law does not depend on the secrets, observed through
   [observed s hs]. *)

open FStar.Real

module B = TLS13.Bytes
module KEX = TLS13.KEX
module RT = TLS13.Crypto.RandomTrace
module Random = Atlas.KeySchedule.RandomTrace
module Entropy = Atlas.KeySchedule.Entropy
module Public = Atlas.KeySchedule.EntropyPublic
module Factor = Atlas.KeySchedule.EntropyFactor
module Startup = Atlas.KeySchedule.ClientStartupSampling
module OF = Atlas.KeySchedule.ClientStartupOfferFactor
module D = SSProve.Distribution
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold type draw = option (B.bytes_of_len 32)

type sample = {
  random: draw;
  selected: bool;
  auxiliary: draw;
  hselected: bool
}

unfold let after = OF.after

let observed (s:B.bytes_of_len 32) (hs:B.bytes_of_len 96{KEX.client_offers_hybrid}) (v:sample)
  : Startup.outcome =
  Startup.observed (Startup.hybrid_samples v.random (Public.mask 32 v.selected s) v.auxiliary
    (Public.mask 96 v.hselected hs))

let p_hy (policy:Random.failure_policy) (h:RT.trace) (r:draw) (sel:bool) (a:draw) : D.dist sample =
  D.map #bool #sample (fun hsel -> {random=r; selected=sel; auxiliary=a; hselected=hsel})
    (Public.gate (OF.failure policy (after (after (after h r) (Public.mask 32 sel (B.zeros 32))) a) 96))

let p_aux (policy:Random.failure_policy) (h:RT.trace) (r:draw) (sel:bool) : D.dist sample =
  D.bind (Random.ideal_source policy (after (after h r) (Public.mask 32 sel (B.zeros 32))) 32)
    (fun a -> p_hy policy h r sel a)

let p_sel (policy:Random.failure_policy) (h:RT.trace) (r:draw) : D.dist sample =
  D.bind (Public.gate (OF.failure policy (after h r) 32)) (fun sel -> p_aux policy h r sel)

let run (policy:Random.failure_policy) (h:RT.trace) : D.dist sample =
  D.bind (Random.ideal_source policy h 32) (fun r -> p_sel policy h r)

private let history_public (h:RT.trace) (r:draw) (sel:bool) (s:B.bytes_of_len 32)
  : Lemma (RT.public_history (after (after h r) (Public.mask 32 sel s)) ==
      RT.public_history (after (after h r) (Public.mask 32 sel (B.zeros 32))))
  = Public.extension (after h r) (after h r) 32 sel s (B.zeros 32)

private let history_public3 (h:RT.trace) (r:draw) (sel:bool) (s:B.bytes_of_len 32) (a:draw)
  : Lemma (RT.public_history (after (after (after h r) (Public.mask 32 sel s)) a) ==
      RT.public_history (after (after (after h r) (Public.mask 32 sel (B.zeros 32))) a))
  = history_public h r sel s;
    Public.append (after (after h r) (Public.mask 32 sel s)) (after (after h r) (Public.mask 32 sel (B.zeros 32)))
      [{RT.width=32; RT.value=a}] [{RT.width=32; RT.value=a}]

private let a4 (policy:Random.failure_policy) (h:OF.history) (test:Startup.outcome -> Tot real)
  (r:draw) (sel:bool) (s:B.bytes_of_len 32) (a:draw) (hs:B.bytes_of_len 96)
  : Lemma (D.expect (OF.tail policy h r (Public.mask 32 sel s) a hs) test ==
      D.expect (p_hy policy h r sel a) (fun v -> test (observed s hs v)))
  =
  history_public3 h r sel s a;
  let w = OF.failure policy (after (after (after h r) (Public.mask 32 sel s)) a) 96 in
  assert (w == OF.failure policy (after (after (after h r) (Public.mask 32 sel (B.zeros 32))) a) 96);
  D.expect_map #(option (B.bytes_of_len 96)) #Startup.outcome (Factor.attempted 96 w hs)
    (fun hy -> Startup.observed (Startup.hybrid_samples r (Public.mask 32 sel s) a hy)) test;
  Public.attempted 96 w hs
    (fun hy -> test (Startup.observed (Startup.hybrid_samples r (Public.mask 32 sel s) a hy)));
  D.expect_map #bool #sample (Public.gate w)
    (fun hsel -> {random=r; selected=sel; auxiliary=a; hselected=hsel}) (fun v -> test (observed s hs v));
  D.expect_ext (Public.gate w)
    (fun ok -> test (Startup.observed (Startup.hybrid_samples r (Public.mask 32 sel s) a (Public.mask 96 ok hs))))
    (fun hsel -> test (observed s hs ({random=r; selected=sel; auxiliary=a; hselected=hsel})))

private let aux_bind (policy:Random.failure_policy) (h:OF.history) (test:Startup.outcome -> Tot real)
  (r o:draw) (hs:B.bytes_of_len 96)
  : Lemma (D.expect (OF.auxiliary policy h r o hs) test ==
      D.expect (Random.ideal_source policy (after (after h r) o) 32) (fun a -> D.expect (OF.tail policy h r o a hs) test))
  = D.expect_bind (Random.ideal_source policy (after (after h r) o) 32) (fun a -> OF.tail policy h r o a hs) test

private let a3 (policy:Random.failure_policy) (h:OF.history) (test:Startup.outcome -> Tot real)
  (r:draw) (sel:bool) (s:B.bytes_of_len 32) (hs:B.bytes_of_len 96)
  : Lemma (D.expect (OF.auxiliary policy h r (Public.mask 32 sel s) hs) test ==
      D.expect (p_aux policy h r sel) (fun v -> test (observed s hs v)))
  =
  history_public h r sel s;
  Public.source policy (after (after h r) (Public.mask 32 sel s))
    (after (after h r) (Public.mask 32 sel (B.zeros 32))) 32;
  aux_bind policy h test r (Public.mask 32 sel s) hs;
  D.expect_bind (Random.ideal_source policy (after (after h r) (Public.mask 32 sel (B.zeros 32))) 32)
    (fun a -> p_hy policy h r sel a) (fun v -> test (observed s hs v));
  FStar.Classical.forall_intro (fun a -> a4 policy h test r sel s a hs);
  D.expect_ext (Random.ideal_source policy (after (after h r) (Public.mask 32 sel (B.zeros 32))) 32)
    (fun a -> D.expect (OF.tail policy h r (Public.mask 32 sel s) a hs) test)
    (fun a -> D.expect (p_hy policy h r sel a) (fun v -> test (observed s hs v)))

private let a2 (policy:Random.failure_policy) (h:OF.history) (test:Startup.outcome -> Tot real)
  (r:draw) (s:B.bytes_of_len 32) (hs:B.bytes_of_len 96)
  : Lemma (D.expect (OF.selected policy h r s hs) test ==
      D.expect (p_sel policy h r) (fun v -> test (observed s hs v)))
  =
  let w = OF.failure policy (after h r) 32 in
  D.expect_bind (Factor.attempted 32 w s) (fun o -> OF.auxiliary policy h r o hs) test;
  Public.attempted 32 w s (fun o -> D.expect (OF.auxiliary policy h r o hs) test);
  D.expect_bind (Public.gate w) (fun sel -> p_aux policy h r sel) (fun v -> test (observed s hs v));
  FStar.Classical.forall_intro (fun sel -> a3 policy h test r sel s hs);
  D.expect_ext (Public.gate w)
    (fun ok -> D.expect (OF.auxiliary policy h r (Public.mask 32 ok s) hs) test)
    (fun sel -> D.expect (p_aux policy h r sel) (fun v -> test (observed s hs v)))

let expectation (policy:Random.failure_policy) (h:OF.history) (s:B.bytes_of_len 32) (hs:B.bytes_of_len 96)
  (test:Startup.outcome -> Tot real)
  : Lemma (D.expect (OF.with_seeds policy h s hs) test ==
      D.expect (run policy h) (fun v -> test (observed s hs v)))
  =
  D.expect_bind (Random.ideal_source policy h 32) (fun r -> OF.selected policy h r s hs) test;
  D.expect_bind (Random.ideal_source policy h 32) (fun r -> p_sel policy h r) (fun v -> test (observed s hs v));
  FStar.Classical.forall_intro (fun r -> a2 policy h test r s hs);
  D.expect_ext (Random.ideal_source policy h 32)
    (fun r -> D.expect (OF.selected policy h r s hs) test)
    (fun r -> D.expect (p_sel policy h r) (fun v -> test (observed s hs v)))

let equivalent (policy:Random.failure_policy) (h:OF.history) (s:B.bytes_of_len 32) (hs:B.bytes_of_len 96)
  : Lemma (D.equivalent (OF.with_seeds policy h s hs) (D.map (observed s hs) (run policy h)))
  =
  let law (test:Startup.outcome -> Tot real)
    : Lemma (D.expect (OF.with_seeds policy h s hs) test ==
        D.expect (D.map (observed s hs) (run policy h)) test) =
    expectation policy h s hs test;
    D.expect_map (run policy h) (observed s hs) test in
  FStar.Classical.forall_intro law

(* The public part of the draws does not depend on the secrets. *)
#push-options "--fuel 6"
let public_history (h:RT.trace) (s1 s2:B.bytes_of_len 32)
  (hs1 hs2:B.bytes_of_len 96{KEX.client_offers_hybrid}) (v:sample)
  : Lemma (RT.public_history (L.append h (observed s1 hs1 v).draws) ==
      RT.public_history (L.append h (observed s2 hs2 v).draws))
  =
  let d1 = Startup.hybrid_samples v.random (Public.mask 32 v.selected s1) v.auxiliary (Public.mask 96 v.hselected hs1) in
  let d2 = Startup.hybrid_samples v.random (Public.mask 32 v.selected s2) v.auxiliary (Public.mask 96 v.hselected hs2) in
  assert (RT.public_history d1 == RT.public_history d2);
  Public.append h h (observed s1 hs1 v).draws (observed s2 hs2 v).draws
#pop-options

private let hy_normalized (policy:Random.failure_policy) (h:RT.trace) (r:draw) (sel:bool) (a:draw)
  : Lemma (D.mass (p_hy policy h r sel a) == 1.0R)
  = D.expect_map #bool #sample
      (Public.gate (OF.failure policy (after (after (after h r) (Public.mask 32 sel (B.zeros 32))) a) 96))
      (fun hsel -> {random=r; selected=sel; auxiliary=a; hselected=hsel}) (fun _ -> 1.0R)

private let aux_normalized (policy:Random.failure_policy) (h:RT.trace) (r:draw) (sel:bool)
  : Lemma (D.mass (p_aux policy h r sel) == 1.0R)
  = let next = after (after h r) (Public.mask 32 sel (B.zeros 32)) in
    Entropy.attempt_normalized 32 (policy (RT.public_history next) 32);
    FStar.Classical.forall_intro (hy_normalized policy h r sel);
    D.expect_bind (Random.ideal_source policy next 32) (fun a -> p_hy policy h r sel a) (fun _ -> 1.0R);
    D.expect_ext (Random.ideal_source policy next 32)
      (fun a -> D.mass (p_hy policy h r sel a)) (fun _ -> 1.0R)

private let sel_normalized (policy:Random.failure_policy) (h:RT.trace) (r:draw)
  : Lemma (D.mass (p_sel policy h r) == 1.0R)
  = let w = OF.failure policy (after h r) 32 in
    FStar.Classical.forall_intro (aux_normalized policy h r);
    D.expect_bind (Public.gate w) (fun sel -> p_aux policy h r sel) (fun _ -> 1.0R);
    D.expect_ext (Public.gate w) (fun sel -> D.mass (p_aux policy h r sel)) (fun _ -> 1.0R)

let normalized (policy:Random.failure_policy) (h:RT.trace)
  : Lemma (D.mass (run policy h) == 1.0R)
  = Entropy.attempt_normalized 32 (policy (RT.public_history h) 32);
    FStar.Classical.forall_intro (sel_normalized policy h);
    D.expect_bind (Random.ideal_source policy h 32) (fun r -> p_sel policy h r) (fun _ -> 1.0R);
    D.expect_ext (Random.ideal_source policy h 32) (fun r -> D.mass (p_sel policy h r)) (fun _ -> 1.0R)
