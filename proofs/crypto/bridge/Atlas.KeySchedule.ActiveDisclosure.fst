module Atlas.KeySchedule.ActiveDisclosure

open FStar.Real
module A = Atlas.KeySchedule.ActivePrefix
module N = Atlas.KeySchedule.ActiveHandshake
module S = Atlas.KeySchedule.Signing
module V = Atlas.KeySchedule.ClientSignature
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module D = SSProve.Distribution
module O = SSProve.Oracle
module QB = SSProve.QueryBound

// Project one signing point (including all its aliases). Other credentials
// can be simulated by the context. A report is an internal monitor action.
type request (n:nat) =
  | Sign : A.transcript n -> request n
  | Report : A.candidate n -> request n
  | Disclose : request n
unfold let answer (#n:nat) (q:request n) : Type0 =
  match q with | Sign _ -> option B.bytes | Report _ -> unit | Disclose -> C.p256_private
type strategy (n:nat) = O.code (request n) (answer #n) unit
type signing = S.message -> N.law (option B.bytes)

let rec run (#n:nat) (input:A.cv_input n) (leaf:B.bytes) (v:V.verifier)
  (sign:signing) (sk:C.p256_private) (p:strategy n) (seen:A.calls n) (exposed bad:bool)
  : Tot (D.dist bool) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> D.Return bad
  | O.Flip l r -> D.Choice (run input leaf v sign sk l seen exposed bad)
                            (run input leaf v sign sk r seen exposed bad)
  | O.Choose w l r -> D.Weighted w (run input leaf v sign sk l seen exposed bad)
                                    (run input leaf v sign sk r seen exposed bad)
  | O.Call (Sign t) k ->
    D.bind (sign (input t)) (fun s -> run input leaf v sign sk (k s) (t::seen) exposed bad)
  | O.Call Disclose k -> run input leaf v sign sk (k sk) seen true bad
  | O.Call (Report c) k -> run input leaf v sign sk (k ()) seen exposed
      (bad || (not exposed && A.unmatched input leaf v (Some c,seen)))

let rec cut (#n:nat) (input:A.cv_input n) (leaf:B.bytes) (v:V.verifier)
  (p:strategy n) (seen:A.calls n) : Tot (A.program n) (decreases p) =
  match p with
  | O.Ret _ | O.Fail | O.Call Disclose _ -> O.Ret None
  | O.Flip l r -> O.Flip (cut input leaf v l seen) (cut input leaf v r seen)
  | O.Choose w l r -> O.Choose w (cut input leaf v l seen) (cut input leaf v r seen)
  | O.Call (Sign t) k -> O.Call t (fun s -> cut input leaf v (k s) (t::seen))
  | O.Call (Report c) k -> if A.unmatched input leaf v (Some c,seen)
    then O.Ret (Some c) else cut input leaf v (k ()) seen

let rec query_bound (#n:nat) (input:A.cv_input n) (leaf:B.bytes) (v:V.verifier)
  (p:strategy n) (seen:A.calls n) (q:nat)
  : Lemma (requires QB.bounded p q) (ensures QB.bounded (cut input leaf v p seen) q)
    (decreases p) =
  match p with
  | O.Ret _ | O.Fail | O.Call Disclose _ -> ()
  | O.Flip l r | O.Choose _ l r ->
    query_bound input leaf v l seen q; query_bound input leaf v r seen q
  | O.Call (Sign t) k ->
    FStar.Classical.forall_intro (fun s -> query_bound input leaf v (k s) (t::seen) (q-1))
  | O.Call (Report c) k ->
    if not (A.unmatched input leaf v (Some c,seen)) then (
      query_bound input leaf v (k ()) seen (q-1);
      QB.monotone (cut input leaf v (k ()) seen) (q-1) q)

private let win (b:bool) = D.indicator (fun x -> x) b

// Once exposed, or once the bad prefix has occurred, no suffix can change
// the bit. Normalization of signing failures is essential for this equality.
private let rec frozen (#n:nat) (input:A.cv_input n) (leaf:B.bytes) (v:V.verifier)
  (sign:signing) (sk:C.p256_private) (p:strategy n) (seen:A.calls n) (exposed bad:bool)
  : Lemma (requires exposed || bad)
    (ensures D.expect (run input leaf v sign sk p seen exposed bad) win == win bad)
    (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r ->
    frozen input leaf v sign sk l seen exposed bad;
    frozen input leaf v sign sk r seen exposed bad
  | O.Call Disclose k -> frozen input leaf v sign sk (k sk) seen true bad
  | O.Call (Report _) k -> frozen input leaf v sign sk (k ()) seen exposed bad
  | O.Call (Sign t) k ->
    let d : N.law (option B.bytes) = sign (input t) in
    let next s = run input leaf v sign sk (k s) (t::seen) exposed bad in
    assert_norm (run input leaf v sign sk (O.Call (Sign t) k) seen exposed bad == D.bind d next);
    D.expect_bind d next win;
    FStar.Classical.forall_intro (fun s -> frozen input leaf v sign sk (k s) (t::seen) exposed bad);
    D.expect_ext d (fun s -> D.expect (next s) win) (fun _ -> win bad);
    if bad then (
      assert (D.mass d == 1.0R);
      D.expect_ext d (fun _ -> win bad) (fun _ -> 1.0R);
      assert (win bad == 1.0R))
    else (
      D.expect_scale d 0.0R (fun _ -> 1.0R);
      D.expect_ext d (fun _ -> win bad) (fun _ -> 0.0R *. 1.0R))

let rec stopping (#n:nat) (input:A.cv_input n) (leaf:B.bytes) (v:V.verifier)
  (sign:signing) (sk:C.p256_private) (p:strategy n) (seen:A.calls n)
  : Lemma (D.expect (run input leaf v sign sk p seen false false) win ==
    D.probability (A.play input (cut input leaf v p seen) sign seen) (A.unmatched input leaf v))
    (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r ->
    stopping input leaf v sign sk l seen; stopping input leaf v sign sk r seen
  | O.Call Disclose k -> frozen input leaf v sign sk (k sk) seen true false
  | O.Call (Report c) k ->
    if A.unmatched input leaf v (Some c,seen)
    then frozen input leaf v sign sk (k ()) seen false true
    else stopping input leaf v sign sk (k ()) seen
  | O.Call (Sign t) k ->
    let d = sign (input t) in
    let real s = run input leaf v sign sk (k s) (t::seen) false false in
    let reduced s = A.play input (cut input leaf v (k s) (t::seen)) sign (t::seen) in
    assert_norm (run input leaf v sign sk (O.Call (Sign t) k) seen false false == D.bind d real);
    assert_norm (A.play input (cut input leaf v (O.Call (Sign t) k) seen) sign seen == D.bind d reduced);
    let test = D.indicator (A.unmatched input leaf v) in
    D.expect_bind d real win;
    D.expect_bind d reduced test;
    FStar.Classical.forall_intro (fun s -> stopping input leaf v sign sk (k s) (t::seen));
    D.expect_ext d (fun s -> D.expect (real s) win) (fun s -> D.expect (reduced s) test)

let security (#n:nat) (input:A.cv_input n{forall t. input t == A.input_spec t})
  (leaf:B.bytes) (v:V.verifier{V.realizes (B.length leaf) 130 TLS13.Messages.signature_max_len v})
  (sign:signing) (sk:C.p256_private) (p:strategy n)
  : Lemma (
    let reduced = cut input leaf v p [] in
    let d = O.run (A.reduce input reduced []) (A.oracle sign) [] in
    D.probability (run input leaf v sign sk p [] false false) (fun x -> x) <=.
      D.probability d (A.forgery input leaf v) +.
      D.probability d (fun x -> Some? (A.collision input (fst x)))) =
  stopping input leaf v sign sk p [];
  D.expect_ext (run input leaf v sign sk p [] false false) win (D.indicator (fun x -> x));
  A.security input leaf v (cut input leaf v p []) sign

let p256_signer (f:S.functions) (m:S.message) : N.law (option B.bytes) =
  Atlas.KeySchedule.Entropy.normalized 32;
  D.expect_map (Atlas.KeySchedule.Entropy.sample 32) (f.sign m) (fun _ -> 1.0R);
  A.p256 f m

let credential_security (#n:nat) (input:A.cv_input n{forall t. input t == A.input_spec t})
  (cred:N.credential) (leaf:B.bytes{leaf == cred.identity})
  (f:S.functions{S.realizes leaf cred.scalar f})
  (v:V.verifier{V.realizes (B.length leaf) 130 TLS13.Messages.signature_max_len v})
  (p:strategy n) (budget:nat)
  : Lemma (requires QB.bounded p budget)
    (ensures (
      let a = cut input leaf v p [] in
      let reduced = A.reduce input a [] in
      let d = O.run reduced (A.oracle (p256_signer f)) [] in
      QB.bounded reduced budget /\
      D.probability (run input leaf v (p256_signer f) cred.scalar p [] false false) (fun x -> x) <=.
        D.probability d (A.forgery input leaf v) +.
        D.probability d (fun x -> Some? (A.collision input (fst x))))) =
  query_bound input leaf v p [] budget;
  A.query_bound input (cut input leaf v p []) [] budget;
  security input leaf v (p256_signer f) cred.scalar p
