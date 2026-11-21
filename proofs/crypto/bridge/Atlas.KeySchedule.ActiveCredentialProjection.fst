module Atlas.KeySchedule.ActiveCredentialProjection

open FStar.Real
module A = Atlas.KeySchedule.ActivePrefix
module N = Atlas.KeySchedule.ActiveHandshake
module G = Atlas.KeySchedule.ActiveDisclosure
module V = Atlas.KeySchedule.ClientSignature
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module O = SSProve.Oracle
module D = SSProve.Distribution
module Q = SSProve.QueryBound
module W = SSProve.Word
module S = Atlas.KeySchedule.Signing
module E = Atlas.KeySchedule.Entropy
module Enc = Atlas.KeySchedule.Encoding

// Indices denote distinct decoded signing points, not hostnames. Resolve
// aliases to an index before invoking this interface.
type req (n:nat) (count:pos) =
  | Sign : i:nat{i<count} -> A.transcript n -> req n count
  | Report : i:nat{i<count} -> A.candidate n -> req n count
  | Disclose : i:nat{i<count} -> req n count
unfold let answer (#n:nat) (#count:pos) (r:req n count) : Type0 =
  match r with | Sign _ _ -> option B.bytes | Report _ _ -> unit | Disclose _ -> C.p256_private
type program (n:nat) (count:pos) = O.code (req n count) (answer #n #count) unit
type index (count:pos) = i:nat{i<count}

private let rec sample (#a:Type0) (#n:nat) (d:D.dist a) (k:a -> G.strategy n)
  : Tot (G.strategy n) (decreases d) =
  match d with
  | D.Return x -> k x
  | D.Abort -> O.Fail
  | D.Choice l r -> O.Flip (sample l k) (sample r k)
  | D.Weighted w l r -> O.Choose w (sample l k) (sample r k)

// The simulator has only OTHER scalars and signers. The target's signing
// and disclosure responses have to come from the single-credential game.
private let target_sign (#n:nat) (t:A.transcript n) (k:option B.bytes -> G.strategy n)
  : G.strategy n = O.Call (G.Sign t) k

let rec project (#n:nat) (#count:pos) (target:index count)
  (sign:(i:index count{i<>target}) -> G.signing)
  (scalar:(i:index count{i<>target}) -> C.p256_private) (input:A.cv_input n) (p:program n count)
  : Tot (G.strategy n) (decreases p) =
  let go (sub:program n count{sub << p}) = project target sign scalar input sub in
  match p with
  | O.Ret _ -> O.Ret ()
  | O.Fail -> O.Fail
  | O.Flip l r -> O.Flip (go l) (go r)
  | O.Choose w l r -> O.Choose w (go l) (go r)
  | O.Call (Sign i t) k ->
    if i = target then target_sign t (fun s -> go (k s))
    else sample (sign i (input t)) (fun s -> go (k s))
  | O.Call (Disclose i) k ->
    if i = target then O.Call G.Disclose (fun sk -> go (k sk)) else go (k (scalar i))
  | O.Call (Report i c) k ->
    if i = target then O.Call (G.Report c) (fun u -> go (k u)) else go (k ())

// In the independently interpreted multi-key program, track the event for
// one point. All other signing/disclosure replies still affect control flow.
let rec run (#n:nat) (#count:pos) (target:index count)
  (sign:index count -> G.signing) (scalar:index count -> C.p256_private)
  (input:A.cv_input n) (leaf:B.bytes) (v:V.verifier)
  (p:program n count) (seen:A.calls n) (exposed bad:bool)
  : Tot (D.dist bool) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> D.Return bad
  | O.Flip l r -> D.Choice (run target sign scalar input leaf v l seen exposed bad)
      (run target sign scalar input leaf v r seen exposed bad)
  | O.Choose w l r -> D.Weighted w (run target sign scalar input leaf v l seen exposed bad)
      (run target sign scalar input leaf v r seen exposed bad)
  | O.Call (Sign i t) k -> D.bind (sign i (input t)) (fun s ->
      run target sign scalar input leaf v (k s) (if i = target then t::seen else seen) exposed bad)
  | O.Call (Disclose i) k ->
    run target sign scalar input leaf v (k (scalar i)) seen (exposed || i = target) bad
  | O.Call (Report i c) k -> run target sign scalar input leaf v (k ()) seen exposed
      (bad || (i = target && not exposed && A.unmatched input leaf v (Some c,seen)))

let rec abort_free (#a:Type0) (d:D.dist a) : prop =
  match d with
  | D.Return _ -> True
  | D.Abort -> False
  | D.Choice l r | D.Weighted _ l r -> abort_free l /\ abort_free r

// A failed signing operation is Return None, never Abort.
private let rec sampled (#a:Type0) (#n:nat) (input:A.cv_input n) (leaf:B.bytes)
  (v:V.verifier) (sign:G.signing) (sk:C.p256_private) (d:D.dist a) (k:a -> G.strategy n)
  (seen:A.calls n) (exposed bad:bool) (test:bool -> Tot real)
  : Lemma (requires abort_free d) (ensures (
    D.expect (G.run input leaf v sign sk (sample d k) seen exposed bad) test ==
    D.expect d (fun x -> D.expect (G.run input leaf v sign sk (k x) seen exposed bad) test)))
    (decreases d) =
  match d with
  | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r ->
    sampled input leaf v sign sk l k seen exposed bad test;
    sampled input leaf v sign sk r k seen exposed bad test

let rec exact (#n:nat) (#count:pos) (target:index count)
  (sign:index count -> G.signing) (scalar:index count -> C.p256_private)
  (input:A.cv_input n) (leaf:B.bytes) (v:V.verifier)
  (p:program n count) (seen:A.calls n) (exposed bad:bool) (test:bool -> Tot real)
  : Lemma (requires forall (i:index count) m. i <> target ==> abort_free (sign i m))
    (ensures (D.expect (G.run input leaf v (sign target) (scalar target)
      (project target sign scalar input p) seen exposed bad) test ==
    D.expect (run target sign scalar input leaf v p seen exposed bad) test)) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r ->
    exact target sign scalar input leaf v l seen exposed bad test;
    exact target sign scalar input leaf v r seen exposed bad test
  | O.Call (Report i c) k ->
    exact target sign scalar input leaf v (k ()) seen exposed
      (bad || (i = target && not exposed && A.unmatched input leaf v (Some c,seen))) test
  | O.Call (Disclose i) k ->
    exact target sign scalar input leaf v (k (scalar i)) seen (exposed || i = target) bad test
  | O.Call (Sign i t) k ->
    let d = sign i (input t) in
    let calls = if i = target then t::seen else seen in
    let context s = project target sign scalar input (k s) in
    let one s = G.run input leaf v (sign target) (scalar target) (context s) calls exposed bad in
    let many s = run target sign scalar input leaf v (k s) calls exposed bad in
    FStar.Classical.forall_intro (fun s ->
      exact target sign scalar input leaf v (k s) calls exposed bad test);
    D.expect_ext d (fun s -> D.expect (one s) test) (fun s -> D.expect (many s) test);
    D.expect_bind d many test;
    assert_norm (run target sign scalar input leaf v (O.Call (Sign i t) k) seen exposed bad ==
      D.bind (sign i (input t)) (fun s ->
        run target sign scalar input leaf v (k s) (if i = target then t::seen else seen) exposed bad));
    D.expect_bind (sign i (input t)) (fun s ->
      run target sign scalar input leaf v (k s) (if i = target then t::seen else seen) exposed bad) test;
    D.expect_ext d (fun s -> D.expect (run target sign scalar input leaf v (k s)
      (if i = target then t::seen else seen) exposed bad) test) (fun s -> D.expect (many s) test);
    if i = target then (
      let next s = project target sign scalar input (k s) in
      assert_norm (project target sign scalar input (O.Call (Sign i t) k) ==
        (if i = target then target_sign t (fun s -> project target sign scalar input (k s))
         else sample (sign i (input t)) (fun s -> project target sign scalar input (k s))));
      assert_norm (G.run input leaf v (sign target) (scalar target) (target_sign t next) seen exposed bad ==
        D.bind (sign target (input t)) (fun s ->
          G.run input leaf v (sign target) (scalar target) (next s) (t::seen) exposed bad));
      D.expect_bind (sign target (input t)) (fun s ->
        G.run input leaf v (sign target) (scalar target) (next s) (t::seen) exposed bad) test;
      D.expect_ext d (fun s -> D.expect (G.run input leaf v (sign target) (scalar target)
        (next s) (t::seen) exposed bad) test) (fun s -> D.expect (one s) test))
    else (
      assert_norm (project target sign scalar input (O.Call (Sign i t) k) ==
        (if i = target then target_sign t context else sample d context));
      sampled input leaf v (sign target) (scalar target) d context seen exposed bad test;
      D.expect_ext d (fun x -> D.expect (G.run input leaf v (sign target) (scalar target)
        (context x) seen exposed bad) test) (fun x -> D.expect (one x) test))

private let rec sample_budget (#a:Type0) (#n:nat) (d:D.dist a) (k:a -> G.strategy n) (q:nat)
  : Lemma (requires forall x. Q.bounded (k x) q)
    (ensures Q.bounded (sample d k) q) (decreases d) =
  match d with
  | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> sample_budget l k q; sample_budget r k q

let rec budget (#n:nat) (#count:pos) (target:index count)
  (sign:(i:index count{i<>target}) -> G.signing)
  (scalar:(i:index count{i<>target}) -> C.p256_private) (input:A.cv_input n) (p:program n count)
  (q:nat) : Lemma (requires Q.bounded p q)
    (ensures Q.bounded (project target sign scalar input p) q) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> budget target sign scalar input l q; budget target sign scalar input r q
  | O.Call (Sign i t) k ->
    FStar.Classical.forall_intro (fun s -> budget target sign scalar input (k s) (q-1));
    if i <> target then (
      assert_norm (project target sign scalar input (O.Call (Sign i t) k) ==
        (if i = target then target_sign t (fun s -> project target sign scalar input (k s))
         else sample (sign i (input t)) (fun s -> project target sign scalar input (k s))));
      sample_budget (sign i (input t)) (fun s -> project target sign scalar input (k s)) (q-1);
      Q.monotone (sample (sign i (input t)) (fun s -> project target sign scalar input (k s))) (q-1) q)
  | O.Call (Disclose i) k ->
    FStar.Classical.forall_intro (fun s -> budget target sign scalar input (k s) (q-1));
    if i <> target then Q.monotone (project target sign scalar input (k (scalar i))) (q-1) q
  | O.Call (Report i _) k ->
    budget target sign scalar input (k ()) (q-1);
    if i <> target then Q.monotone (project target sign scalar input (k ())) (q-1) q

private let rec mapped (#a #b:Type0) (d:D.dist a) (f:a -> b)
  : Lemma (requires abort_free d) (ensures abort_free (D.map f d)) (decreases d) =
  match d with
  | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> mapped l f; mapped r f

private let rec uniform (n:nat) : Lemma (abort_free (W.uniform n)) (decreases n) =
  if n > 0 then (
    uniform (n-1);
    mapped #(W.word (n-1)) #(W.word n) (W.uniform (n-1)) (fun xs -> false::xs);
    mapped #(W.word (n-1)) #(W.word n) (W.uniform (n-1)) (fun xs -> true::xs))

private let entropy (n:nat) : Lemma (abort_free (E.sample n)) =
  uniform (8*n);
  mapped #(W.word (8*n)) #(B.bytes_of_len n) (W.uniform (8*n)) (fun xs -> Enc.decode xs)

let attempt (n:nat) (w:D.weight) : Lemma (abort_free (E.attempt n w)) =
  entropy n;
  mapped #(B.bytes_of_len n) #(option (B.bytes_of_len n)) (E.sample n) (fun x -> Some x)

let signing (f:S.functions) (m:S.message) : Lemma (abort_free (G.p256_signer f m)) =
  entropy 32;
  let rec same (d:D.dist (B.bytes_of_len 32)) : Lemma (abort_free #(B.bytes_of_len 32) d ==> abort_free #S.nonce d) (decreases d) =
    match d with | D.Choice l r | D.Weighted _ l r -> same l; same r | _ -> () in
  same A.signing_nonces;
  mapped #S.nonce #(option B.bytes) A.signing_nonces (f.sign m)

let security (#n:nat) (#count:pos) (target:index count)
  (sign:index count -> G.signing) (scalar:index count -> C.p256_private) (leaf:B.bytes)
  (input:A.cv_input n{forall t. input t == A.input_spec t})
  (v:V.verifier{V.realizes (B.length leaf) 130 A.signature_limit v})
  (p:program n count) (q:nat) : Lemma (requires Q.bounded p q /\
      (forall (i:index count) m. i <> target ==> abort_free (sign i m)))
    (ensures (
      let ctx = project target sign scalar input p in
      let reduced = A.reduce input (G.cut input leaf v ctx []) [] in
      let d = O.run reduced (A.oracle (sign target)) [] in
      Q.bounded reduced q /\
      D.probability (run target sign scalar input leaf v p [] false false) (fun x -> x) <=.
      D.probability d (A.forgery input leaf v) +.
      D.probability d (fun x -> Some? (A.collision input (fst x))))) =
  let ctx = project target sign scalar input p in
  exact target sign scalar input leaf v p [] false false (D.indicator (fun x -> x));
  budget target sign scalar input p q;
  G.query_bound input leaf v ctx [] q;
  A.query_bound input (G.cut input leaf v ctx []) [] q;
  G.security input leaf v (sign target) (scalar target) ctx
