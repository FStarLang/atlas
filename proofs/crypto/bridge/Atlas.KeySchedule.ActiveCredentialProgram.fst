module Atlas.KeySchedule.ActiveCredentialProgram

open FStar.Real
module P = Atlas.KeySchedule.ActiveCredentialProjection
module U = Atlas.KeySchedule.ActiveCredentialUnion
module A = Atlas.KeySchedule.ActivePrefix
module S = Atlas.KeySchedule.Signing
module Call = Atlas.KeySchedule.ActiveSigningCall
module D = SSProve.Distribution
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module V = Atlas.KeySchedule.ClientSignature
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes

// The continuation sees the native RNG success flag and optional signature,
// never the signing nonce. Disclose is the only operation returning a scalar.
type request (n:nat) (count:pos) =
  | Attempt : P.index count -> A.transcript n -> D.weight -> request n count
  | Accept : P.index count -> A.candidate n -> request n count
  | Leak : P.index count -> request n count

unfold let answer (#n:nat) (#c:pos) (r:request n c) : Type0 =
  match r with | Attempt _ _ _ -> Call.reply | Accept _ _ -> unit | Leak _ -> C.p256_private
type program n c = O.code (request n c) (answer #n #c) unit

let rec compile (#n:nat) (#c:pos) (p:program n c) : Tot (P.program n c) (decreases p) =
  match p with
  | O.Ret _ -> O.Ret ()
  | O.Fail -> O.Fail
  | O.Flip l r -> O.Flip (compile l) (compile r)
  | O.Choose w l r -> O.Choose w (compile l) (compile r)
  | O.Call (Leak i) k -> O.Call (P.Disclose i) (fun sk -> compile (k sk))
  | O.Call (Accept i cert) k -> O.Call (P.Report i cert) (fun u -> compile (k u))
  | O.Call (Attempt i t w) k -> O.Choose w
      (O.Call (P.Sign i t) (fun _ -> compile (k (false,None))))
      (O.Call (P.Sign i t) (fun s -> compile (k (true,s))))

let rec budget (#n:nat) (#c:pos) (p:program n c) (q:nat{Q.bounded p q})
  : Lemma (Q.bounded (compile p) q) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> budget l q; budget r q
  | O.Call op k -> FStar.Classical.forall_intro (fun (x:answer op) -> budget (k x) (q-1));
    (match op with | Leak _ | Accept _ _ | Attempt _ _ _ -> ())

let signing_draw (seed:D.dist S.nonce) (w:D.weight) : D.dist (option S.nonce) =
  D.Weighted w (D.Return None) (D.map (fun x -> Some x) seed)

let rec play (#n:nat) (#c:pos) (setup:U.provisioning c) (input:A.cv_input n)
  (v:V.verifier) (p:program n c) (st:U.state n c)
  : Tot (D.dist (U.state n c)) (decreases p) =
  let go (p':program n c{p' << p}) = play setup input v p' in
  match p with
  | O.Ret _ | O.Fail -> D.Return st
  | O.Flip l r -> D.Choice (go l st) (go r st)
  | O.Choose w l r -> D.Weighted w (go l st) (go r st)
  | O.Call (Leak i) k -> go (k (U.key setup i)) (U.put st i {(st i) with exposed=true})
  | O.Call (Accept i cert) k -> go (k ()) (U.report_state input (U.public setup) v st i cert)
  | O.Call (Attempt i t w) k ->
    let next = U.put st i {(st i) with seen=t::(st i).seen} in
    D.bind (signing_draw A.signing_nonces w) (fun nonce -> go (k (Call.observed (setup.signer i) (input t) nonce)) next)

private let score (#a #b:Type0) (d e:D.dist a) (k j:a -> D.dist b) (test:b -> Tot real)
  : Lemma (requires D.equivalent d e /\ (forall x. D.expect (k x) test == D.expect (j x) test))
    (ensures D.expect (D.bind d k) test == D.expect (D.bind e j) test) =
  D.expect_bind d k test;
  D.expect_bind e j test;
  D.expect_ext d (fun x -> D.expect (k x) test) (fun x -> D.expect (j x) test);
  eliminate forall f. D.expect d f == D.expect e f with (fun x -> D.expect (j x) test)

private let draw_score (#a:Type0) (seed:D.dist S.nonce{D.mass seed == 1.0R})
  (f:S.functions) (m:S.message) (w:D.weight) (k:Call.reply -> D.dist a) (test:a -> Tot real)
  : Lemma (
    let sign = D.map (f.sign m) seed in
    let rng = signing_draw seed w in
    D.expect (D.Weighted w (D.bind sign (fun _ -> k (false,None))) (D.bind sign (fun x -> k (true,x)))) test ==
    D.expect (D.bind rng (fun nonce -> k (Call.observed f m nonce))) test) =
  Call.simulate seed f m w k test;
  D.expect_bind (signing_draw seed w)
    (fun nonce -> k (Call.observed f m nonce)) test

private let failed (#a:Type0) (k:Call.reply -> D.dist a) (_:option B.bytes) = k (false,None)
private let ok (#a:Type0) (k:Call.reply -> D.dist a) (x:option B.bytes) = k (true,x)
private let actual (#a:Type0) (f:S.functions) (m:S.message) (k:Call.reply -> D.dist a) (x:option S.nonce) =
  k (Call.observed f m x)

private let branch_score (#a:Type0) (f:S.functions) (m:S.message) (w:D.weight)
  (seed:D.dist S.nonce{D.mass seed == 1.0R}) (oracle:D.dist (option B.bytes)) (k j:Call.reply -> D.dist a) (test:a -> Tot real)
  : Lemma (requires D.equivalent oracle (A.with_nonces f m seed) /\
      (forall x. D.expect (k x) test == D.expect (j x) test))
    (ensures D.expect (D.Weighted w (D.bind oracle (failed k)) (D.bind oracle (ok k))) test ==
      D.expect (D.bind (signing_draw seed w) (actual f m j)) test) =
  let ideal = A.with_nonces f m seed in
  score oracle ideal (failed k) (failed j) test;
  score oracle ideal (ok k) (ok j) test;
  draw_score seed f m w j test;
  D.bind_ext ideal (failed j) (fun _ -> j (false,None));
  D.bind_ext ideal (ok j) (fun x -> j (true,x));
  D.bind_ext (signing_draw seed w) (actual f m j) (fun x -> j (Call.observed f m x))

private let compiled_next (#n:nat) (#c:pos) (s:U.provisioning c) (input:A.cv_input n) (v:V.verifier)
  (k:Call.reply -> program n c) (next:U.state n c) (x:Call.reply) =
  U.run (U.oracle s) (U.key s) input (U.public s) v (compile (k x)) next

private let native_next (#n:nat) (#c:pos) (s:U.provisioning c) (input:A.cv_input n) (v:V.verifier)
  (k:Call.reply -> program n c) (next:U.state n c) (x:Call.reply) = play s input v (k x) next

private let branches (#n:nat) (#c:pos) (s:U.provisioning c) (input:A.cv_input n) (v:V.verifier)
  (i:P.index c) (t:A.transcript n) (w:D.weight) (k:Call.reply -> program n c) (st:U.state n c)
  : Lemma (
    let run = U.run (U.oracle s) (U.key s) input (U.public s) v in
    let next = U.put st i {(st i) with seen=t::(st i).seen} in
    let sign = U.oracle s i (input t) in
    let sim = compiled_next s input v k next in
    let natv = native_next s input v k next in
    run (compile (O.Call (Attempt i t w) k)) st == D.Weighted w
      (D.bind sign (failed sim)) (D.bind sign (ok sim)) /\
    play s input v (O.Call (Attempt i t w) k) st ==
      D.bind (signing_draw A.signing_nonces w) (actual (s.signer i) (input t) natv)) =
  _ by (FStar.Tactics.norm [delta_only [`%compile; `%U.run; `%play; `%failed; `%ok; `%actual; `%compiled_next; `%native_next]; iota; zeta]; FStar.Tactics.smt ())

let rec exact (#n:nat) (#c:pos) (s:U.provisioning c) (input:A.cv_input n)
  (v:V.verifier) (p:program n c) (st:U.state n c) (test:U.state n c -> Tot real)
  : Lemma (D.expect (U.run (U.oracle s) (U.key s) input (U.public s) v (compile p) st) test ==
    D.expect (play s input v p st) test) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> exact s input v l st test; exact s input v r st test
  | O.Call (Leak i) k -> exact s input v (k (U.key s i)) (U.put st i {(st i) with exposed=true}) test
  | O.Call (Accept i cert) k -> exact s input v (k ()) (U.report_state input (U.public s) v st i cert) test
  | O.Call (Attempt i t w) k ->
    let next = U.put st i {(st i) with seen=t::(st i).seen} in
    FStar.Classical.forall_intro (fun x -> exact s input v (k x) next test);
    branches s input v i t w k st;
    A.signing_nonces_normalized ();
    let m = input t in
    eliminate forall msg. P.abort_free (s.signing i msg) /\ D.equivalent (s.signing i msg)
      (Atlas.KeySchedule.ActiveDisclosure.p256_signer (s.signer i) msg) with m;
    assert (D.equivalent (U.oracle s i m) (A.p256 (s.signer i) m));
    assert (p == O.Call (Attempt i t w) k);
    branch_score #(U.state n c) (s.signer i) m w A.signing_nonces (U.oracle s i m)
      (compiled_next s input v k next) (native_next s input v k next) test

let security (#n:nat) (#c:pos) (s:U.provisioning c) (input:A.cv_input n{forall t. input t == A.input_spec t})
  (v:V.verifier{forall (i:P.index c). V.realizes (B.length (U.public s i)) 130 A.signature_limit v})
  (p:program n c) (q:nat{Q.bounded p q}) : Lemma (
    D.probability (play s input v p U.initial) (U.any c) <=.
    U.sum (U.primitive_cost (U.oracle s) (U.key s) input (U.public s) v (compile p)) c) =
  budget p q;
  exact s input v p U.initial (D.indicator (U.any c));
  U.security (U.oracle s) (U.key s) input (U.public s) v (compile p) q

// In the sampled game the program is selected from public credentials only.
let sampled (#n:nat) (#c:pos) (q:nat)
  (setup:Atlas.KeySchedule.ActiveHandshake.law (U.provisioning c))
  (input:A.cv_input n{forall t. input t == A.input_spec t})
  (v:V.verifier{forall (s:U.provisioning c) (i:P.index c).
    V.realizes (B.length (U.public s i)) 130 A.signature_limit v})
  (context:(P.index c -> B.bytes) -> Tot (p:program n c{Q.bounded p q}))
  : Lemma (
    D.probability (D.bind setup (fun s -> play s input v (context (U.public s)) U.initial)) (U.any c) <=.
    D.expect setup (fun s -> U.sum (U.primitive_cost (U.oracle s) (U.key s) input (U.public s) v
      (compile (context (U.public s)))) c)) =
  let test = D.indicator (U.any #n #c c) in
  let native (s:U.provisioning c) = play s input v (context (U.public s)) U.initial in
  let cost (s:U.provisioning c) = U.sum (U.primitive_cost (U.oracle s) (U.key s) input (U.public s) v
    (compile (context (U.public s)))) c in
  let one (s:U.provisioning c) : Lemma (D.expect (native s) test <=. cost s) =
    security s input v (context (U.public s)) q in
  FStar.Classical.forall_intro one;
  D.supported_all setup (fun s -> D.expect (native s) test <=. cost s);
  D.expect_bind setup native test;
  D.expect_mono setup (fun s -> D.expect (native s) test) cost
