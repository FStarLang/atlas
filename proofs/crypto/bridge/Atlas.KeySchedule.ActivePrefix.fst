module Atlas.KeySchedule.ActivePrefix

open FStar.Real
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module H = TLS13.Handshake.Spec
module S = Atlas.KeySchedule.Signing
module V = Atlas.KeySchedule.ClientSignature
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module D = SSProve.Distribution
module O = SSProve.Oracle
module L = FStar.List.Tot

// One protected credential, arbitrarily many signing sessions. The client
// candidate and the requests include the full transcript THROUGH Certificate.
type transcript (limit:nat) = b:B.bytes{B.length b <= limit}
type cv_input (limit:nat) = transcript limit -> S.message
// Reports concern received CertificateVerify bytes. The local signer's
// output-buffer capacity is not the bound of the peer's TLS vector.
let signature_limit : nat = 65535
type sig_bytes = b:B.bytes{B.length b <= signature_limit}
type candidate (limit:nat) = transcript limit & sig_bytes

let input_spec (t:B.bytes) : GTot S.message =
  let d = C.sha256 t in
  TLS13.Wire.Spec.Reveal.CertificateVerify.lemma_serialize_server_certificate_verify_input_bytes d;
  TLS13.Wire.Spec.lemma_serialize_server_certificate_verify_input_len32 d;
  H.certificate_verify_input d

let concrete_input (limit:nat)
  : GTot (f:cv_input limit{forall t. f t == input_spec t}) =
  let table = F.tabulate limit (fun xs -> input_spec (E.to_bytes xs)) (B.zeros 130) in
  let f (t:transcript limit) = table (E.from_bytes t) in
  let eq (t:transcript limit) : Lemma (f t == input_spec t) = E.bytes_inverse t in
  FStar.Classical.forall_intro eq;
  f

let digest_collision (x y:B.bytes)
  : Lemma (requires input_spec x == input_spec y /\ x <> y)
          (ensures C.sha256 x == C.sha256 y /\ x <> y) =
  let strip (p a b:B.bytes) : Lemma
    (requires B.append p a == B.append p b)
    (ensures a == b) =
    FStar.Seq.Properties.append_slices p a;
    FStar.Seq.Properties.append_slices p b in
  strip (B.append (FStar.Seq.create 64 0x20uy) H.certificate_verify_server_context)
    (B.append (B.singleton B.zero) (C.sha256 x))
    (B.append (B.singleton B.zero) (C.sha256 y));
  strip (B.singleton B.zero) (C.sha256 x) (C.sha256 y)

type calls (n:nat) = list (transcript n)
type report (n:nat) = option (candidate n) & calls n
type program (n:nat) = O.code (transcript n) (fun _ -> option B.bytes) (option (candidate n))
type signer = S.message -> D.dist (option B.bytes)
type primitive (a:Type0) = O.code S.message (fun _ -> option B.bytes) a

let signing_nonces : D.dist S.nonce = Atlas.KeySchedule.Entropy.sample 32

let signing_nonces_normalized () : Lemma (D.mass signing_nonces == 1.0R) =
  let rec same (seed:D.dist (B.bytes_of_len 32))
    : Lemma (D.mass #S.nonce seed == D.mass #(B.bytes_of_len 32) seed) (decreases seed) =
    match seed with
    | D.Return _ | D.Abort -> ()
    | D.Choice l r | D.Weighted _ l r -> same l; same r in
  Atlas.KeySchedule.Entropy.normalized 32;
  same signing_nonces

let with_nonces (key:S.functions) (m:S.message) (d:D.dist S.nonce) =
  D.map #S.nonce #(option B.bytes) (key.sign m) d

let p256 (key:S.functions) (m:S.message) = with_nonces key m signing_nonces

// Translate each simulated TLS signing attempt into one raw message query.
// The signing log is reduction-private, never passed to a continuation.
let rec reduce (#n:nat) (input:cv_input n) (p:program n) (seen:calls n)
  : Tot (primitive (report n)) (decreases p) =
  match p with
  | O.Ret x -> O.Ret (x,seen)
  | O.Fail -> O.Ret (None,seen)
  | O.Flip l r -> O.Flip (reduce input l seen) (reduce input r seen)
  | O.Choose w l r -> O.Choose w (reduce input l seen) (reduce input r seen)
  | O.Call t k -> O.Call (input t) (fun sigopt -> reduce input (k sigopt) (t::seen))

let rec query_bound (#n:nat) (input:cv_input n) (p:program n) (seen:calls n) (q:nat)
  : Lemma (requires SSProve.QueryBound.bounded p q)
    (ensures SSProve.QueryBound.bounded (reduce input p seen) q) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> query_bound input l seen q; query_bound input r seen q
  | O.Call t k -> FStar.Classical.forall_intro (fun s -> query_bound input (k s) (t::seen) (q-1))

let answered (msg:S.message) (queried:list S.message) (sigopt:option B.bytes) =
  sigopt,msg::queried

unfold let oracle (sign:signer) (msg:S.message) (queried:list S.message) =
  D.map (answered msg queried) (sign msg)

let aligned (#n:nat) (input:cv_input n) (x:report n & list S.message) =
  snd x == L.map input (snd (fst x))

let rec consistent (#n:nat) (input:cv_input n) (p:program n) (seen:calls n) (sign:signer)
  : Lemma (D.supported (O.run (reduce input p seen) (oracle sign) (L.map input seen))
             (aligned input))
    (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> consistent input l seen sign; consistent input r seen sign
  | O.Call t k ->
    let d = oracle sign (input t) (L.map input seen) in
    let post = aligned input in
    let next (ys:option B.bytes & list S.message) =
      O.run (reduce input (k (fst ys)) (t::seen)) (oracle sign) (snd ys) in
    let good ys = D.supported (next ys) post in
    let aux sigopt : Lemma (good (answered (input t) (L.map input seen) sigopt)) =
      consistent input (k sigopt) (t::seen) sign in
    FStar.Classical.forall_intro aux;
    D.supported_all (sign (input t)) (fun s -> good (answered (input t) (L.map input seen) s));
    D.supported_map (sign (input t)) (answered (input t) (L.map input seen)) good;
    assert (d == D.map (answered (input t) (L.map input seen)) (sign (input t)));
    assert (D.supported d good);
    D.supported_bind d next post;
    assert_norm (O.run (reduce input (O.Call t k) seen) (oracle sign) (L.map input seen) ==
      D.bind (oracle sign (input t) (L.map input seen))
        (fun ys -> O.run (reduce input (k (fst ys)) (t::seen)) (oracle sign) (snd ys)))

let rec lookup (#n:nat) (input:cv_input n) (msg:S.message) (seen:calls n)
  : Tot (r:option (transcript n){
      Some? r == L.mem msg (L.map input seen) /\
      (forall t. r == Some t ==> input t == msg /\ L.mem t seen)})
    (decreases seen) =
  match seen with
  | [] -> None
  | t::rest -> if input t = msg then Some t else lookup input msg rest

let valid (#n:nat) (input:cv_input n) (leaf:B.bytes) (verify:V.verifier) (c:candidate n) =
  verify (E.from_bytes leaf) (E.from_bytes (input (fst c))) (E.from_bytes (snd c))

let unmatched (#n:nat) (input:cv_input n) (leaf:B.bytes) (verify:V.verifier) (r:report n) =
  match fst r with
  | None -> false
  | Some c -> valid input leaf verify c && not (L.mem (fst c) (snd r))

let forgery (#n:nat) (input:cv_input n) (leaf:B.bytes) (verify:V.verifier)
  (x:report n & list S.message) =
  match fst (fst x) with
  | None -> false
  | Some c -> valid input leaf verify c && not (L.mem (input (fst c)) (snd x))

let collision (#n:nat) (input:cv_input n) (r:report n) : option (transcript n & transcript n) =
  match fst r with
  | None -> None
  | Some (t,_) ->
    match lookup input (input t) (snd r) with
    | Some u -> if u <> t then Some (u,t) else None
    | None -> None

let collision_sound (#n:nat) (input:cv_input n{forall t. input t == input_spec t})
  (r:report n) (u t:transcript n)
  : Lemma (requires collision input r == Some (u,t))
          (ensures u <> t /\ C.sha256 u == C.sha256 t) =
  digest_collision u t

// No hardness axiom: RHS games check an actual fresh signed message and
// an extractable collision, on the same adaptive execution (union bound).
let origin_bound (#n:nat) (input:cv_input n) (leaf:B.bytes) (verify:V.verifier)
  (p:program n) (sign:signer)
  : Lemma (
    let d = O.run (reduce input p []) (oracle sign) [] in
    D.probability d (fun x -> unmatched input leaf verify (fst x)) <=.
      D.probability d (forgery input leaf verify) +.
      D.probability d (fun x -> Some? (collision input (fst x)))) =
  let d = O.run (reduce input p []) (oracle sign) [] in
  let bad x = D.indicator (unmatched input leaf verify) (fst x) in
  let sigwin = D.indicator (forgery input leaf verify) in
  let hashwin (x:report n & list S.message) = D.indicator (fun r -> Some? (collision input r)) (fst x) in
  let ok = aligned input in
  let point (x:report n & list S.message) : Lemma
    (ok x ==> bad x <=. sigwin x +. hashwin x) =
    match fst (fst x) with
    | Some (t,_) -> let _ = lookup input (input t) (snd (fst x)) in ()
    | None -> () in
  consistent input p [] sign;
  FStar.Classical.forall_intro point;
  D.supported_mono d ok (fun x -> bad x <=. sigwin x +. hashwin x);
  D.expect_mono d bad (fun x -> sigwin x +. hashwin x);
  D.expect_add d sigwin hashwin

// Independent real prefix experiment: no primitive handler, second log or
// reduced adversary here. Failure is an ordinary no-candidate result.
let rec play (#n:nat) (input:cv_input n) (p:program n) (sign:signer) (seen:calls n)
  : Tot (D.dist (report n)) (decreases p) =
  match p with
  | O.Ret c -> D.Return (c,seen)
  | O.Fail -> D.Return (None,seen)
  | O.Flip l r -> D.Choice (play input l sign seen) (play input r sign seen)
  | O.Choose w l r -> D.Weighted w (play input l sign seen) (play input r sign seen)
  | O.Call t k -> D.bind (sign (input t)) (fun s -> play input (k s) sign (t::seen))

let rec simulation (#n:nat) (input:cv_input n) (p:program n) (sign:signer) (seen:calls n)
  (msgs:list S.message) (test:report n -> real)
  : Lemma (D.expect (play input p sign seen) test ==
    D.expect (O.run (reduce input p seen) (oracle sign) msgs) (fun x -> test (fst x)))
    (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r ->
    simulation input l sign seen msgs test;
    simulation input r sign seen msgs test
  | O.Call t k ->
    assert_norm (reduce input (O.Call t k) seen ==
      O.Call (input t) (fun s -> reduce input (k s) (t::seen)));
    assert_norm (play input (O.Call t k) sign seen ==
      D.bind (sign (input t)) (fun s -> play input (k s) sign (t::seen)));
    O.run_call (input t) (fun s -> reduce input (k s) (t::seen)) (oracle sign) msgs (fun x -> test (fst x));
    D.expect_map (sign (input t)) (answered (input t) msgs)
      (fun ys -> D.expect (O.run (reduce input (k (fst ys)) (t::seen)) (oracle sign) (snd ys))
        (fun x -> test (fst x)));
    D.expect_bind (sign (input t)) (fun s -> play input (k s) sign (t::seen)) test;
    let same s : Lemma (D.expect (play input (k s) sign (t::seen)) test ==
      D.expect (O.run (reduce input (k s) (t::seen)) (oracle sign) (input t::msgs)) (fun x -> test (fst x))) =
      simulation input (k s) sign (t::seen) (input t::msgs) test in
    FStar.Classical.forall_intro same;
    D.expect_ext (sign (input t)) (fun s -> D.expect (play input (k s) sign (t::seen)) test)
      (fun s -> D.expect (O.run (reduce input (k (fst (answered (input t) msgs s))) (t::seen))
        (oracle sign) (snd (answered (input t) msgs s))) (fun x -> test (fst x)))

let security (#n:nat) (input:cv_input n{forall t. input t == input_spec t}) (leaf:B.bytes)
  (verify:V.verifier{V.realizes (B.length leaf) 130 signature_limit verify})
  (p:program n) (sign:signer)
  : Lemma (
    let d = O.run (reduce input p []) (oracle sign) [] in
    D.probability (play input p sign []) (unmatched input leaf verify) <=.
      D.probability d (forgery input leaf verify) +.
      D.probability d (fun x -> Some? (collision input (fst x)))) =
  simulation input p sign [] [] (D.indicator (unmatched input leaf verify));
  origin_bound input leaf verify p sign
