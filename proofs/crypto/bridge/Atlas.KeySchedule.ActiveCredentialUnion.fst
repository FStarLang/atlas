module Atlas.KeySchedule.ActiveCredentialUnion

open FStar.Real
module P = Atlas.KeySchedule.ActiveCredentialProjection
module G = Atlas.KeySchedule.ActiveDisclosure
module A = Atlas.KeySchedule.ActivePrefix
module V = Atlas.KeySchedule.ClientSignature
module D = SSProve.Distribution
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

type point_state (n:nat) = { seen:A.calls n; exposed:bool; bad:bool }
type state (n:nat) (count:pos) = P.index count -> point_state n
let initial (#n:nat) (#count:pos) : state n count = fun _ -> {seen=[]; exposed=false; bad=false}

let put (#n:nat) (#count:pos) (st:state n count) (i:P.index count) (s:point_state n) : state n count =
  fun j -> if j = i then s else st j

let report_state (#n:nat) (#count:pos) (input:A.cv_input n) (leaf:P.index count -> B.bytes)
  (v:V.verifier) (st:state n count) (i:P.index count) (c:A.candidate n) : state n count =
  let s = st i in
  put st i {s with bad=s.bad || (not s.exposed && A.unmatched input (leaf i) v (Some c,s.seen))}

let rec run (#n:nat) (#count:pos) (sign:P.index count -> G.signing) (sk:P.index count -> C.p256_private)
  (input:A.cv_input n) (leaf:P.index count -> B.bytes) (v:V.verifier)
  (p:P.program n count) (st:state n count) : Tot (D.dist (state n count)) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> D.Return st
  | O.Flip l r -> D.Choice (run sign sk input leaf v l st) (run sign sk input leaf v r st)
  | O.Choose w l r -> D.Weighted w (run sign sk input leaf v l st) (run sign sk input leaf v r st)
  | O.Call (P.Disclose i) k -> run sign sk input leaf v (k (sk i)) (put st i {(st i) with exposed=true})
  | O.Call (P.Report i c) k -> run sign sk input leaf v (k ()) (report_state input leaf v st i c)
  | O.Call (P.Sign i t) k -> D.bind (sign i (input t)) (fun sigopt ->
    run sign sk input leaf v (k sigopt) (put st i {(st i) with seen=t::(st i).seen}))

let rec marginal (#n:nat) (#count:pos) (i:P.index count) (sign:P.index count -> G.signing)
  (sk:P.index count -> C.p256_private) (input:A.cv_input n) (leaf:P.index count -> B.bytes)
  (v:V.verifier) (p:P.program n count) (st:state n count)
  : Lemma (
    D.probability (run sign sk input leaf v p st) (fun u -> (u i).bad) ==
    D.probability (P.run i sign sk input (leaf i) v p (st i).seen (st i).exposed (st i).bad) (fun x -> x))
    (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> marginal i sign sk input leaf v l st; marginal i sign sk input leaf v r st
  | O.Call (P.Disclose j) k -> marginal i sign sk input leaf v (k (sk j)) (put st j {(st j) with exposed=true})
  | O.Call (P.Report j c) k ->
    let s = st j in marginal i sign sk input leaf v (k ()) (put st j {s with bad=s.bad ||
      (not s.exposed && A.unmatched input (leaf j) v (Some c,s.seen))})
  | O.Call (P.Sign j t) k ->
    let d = sign j (input t) in
    let next = put st j {(st j) with seen=t::(st j).seen} in
    let all s = run sign sk input leaf v (k s) next in
    let one s = P.run i sign sk input (leaf i) v (k s)
      (if j = i then t::(st i).seen else (st i).seen) (st i).exposed (st i).bad in
    let event = D.indicator (fun (u:state n count) -> (u i).bad) in
    let win = D.indicator (fun (x:bool) -> x) in
    assert_norm (run sign sk input leaf v (O.Call (P.Sign j t) k) st == D.bind (sign j (input t)) (fun s ->
      run sign sk input leaf v (k s) (put st j {(st j) with seen=t::(st j).seen})));
    assert_norm (P.run i sign sk input (leaf i) v (O.Call (P.Sign j t) k)
      (st i).seen (st i).exposed (st i).bad == D.bind (sign j (input t)) (fun s ->
      P.run i sign sk input (leaf i) v (k s) (if j = i then t::(st i).seen else (st i).seen)
        (st i).exposed (st i).bad));
    D.expect_bind (sign j (input t)) (fun s ->
      run sign sk input leaf v (k s) (put st j {(st j) with seen=t::(st j).seen})) event;
    D.expect_bind (sign j (input t)) (fun s ->
      P.run i sign sk input (leaf i) v (k s) (if j = i then t::(st i).seen else (st i).seen)
        (st i).exposed (st i).bad) win;
    D.expect_ext d (fun s -> D.expect (run sign sk input leaf v (k s)
      (put st j {(st j) with seen=t::(st j).seen})) event) (fun s -> D.expect (all s) event);
    D.expect_ext d (fun s -> D.expect (P.run i sign sk input (leaf i) v (k s)
      (if j = i then t::(st i).seen else (st i).seen) (st i).exposed (st i).bad) win)
      (fun s -> D.expect (one s) win);
    FStar.Classical.forall_intro (fun s -> marginal i sign sk input leaf v (k s) next);
    D.expect_ext d (fun s -> D.expect (all s) event) (fun s -> D.expect (one s) win)

let rec any (#n:nat) (#count:pos) (k:nat{k<=count}) (st:state n count) : Tot bool (decreases k) =
  k > 0 && ((st (k-1)).bad || any #n #count (k-1) st)

let rec sum (#count:pos) (f:P.index count -> real) (k:nat{k<=count}) : Tot real (decreases k) =
  if k = 0 then 0.0R else f (k-1) +. sum #count f (k-1)

let primitive_cost (#n:nat) (#count:pos) (sign:P.index count -> G.signing) (sk:P.index count -> C.p256_private)
  (input:A.cv_input n) (leaf:P.index count -> B.bytes) (v:V.verifier) (p:P.program n count) (i:P.index count) =
  let ctx = P.project i sign sk input p in
  let a = A.reduce input (G.cut input (leaf i) v ctx []) [] in
  let d = O.run a (A.oracle (sign i)) [] in
  D.probability d (A.forgery input (leaf i) v) +. D.probability d (fun x -> Some? (A.collision input (fst x)))

private let rec union (#n:nat) (#count:pos) (d:D.dist (state n count)) (cost:P.index count -> real)
  (k:nat{k<=count}) : Lemma (requires forall (i:P.index count). D.probability d (fun st -> (st i).bad) <=. cost i)
    (ensures D.probability d (any #n #count k) <=. sum #count cost k) (decreases k) =
  if k = 0 then (
    D.expect_scale d 0.0R (fun _ -> 1.0R);
    D.expect_ext d (D.indicator (any #n #count k)) (fun _ -> 0.0R *. 1.0R);
    assert (sum #count cost k == 0.0R))
  else (
    union #n #count d cost (k-1);
    let at (st:state n count) = (st (k-1)).bad in
    eliminate forall (i:P.index count). D.probability d (fun st -> (st i).bad) <=. cost i with (k-1);
    D.expect_ext d (D.indicator at) (D.indicator (fun (st:state n count) -> (st (k-1)).bad));
    assert (D.probability d at <=. cost (k-1));
    SSProve.Game.union_bound d at (any #n #count (k-1));
    D.expect_ext d (D.indicator (any #n #count k)) (D.indicator (fun st -> at st || any #n #count (k-1) st));
    assert (sum #count cost k == cost (k-1) +. sum #count cost (k-1)))

let security (#n:nat) (#count:pos) (sign:P.index count -> G.signing) (sk:P.index count -> C.p256_private)
  (input:A.cv_input n{forall t. input t == A.input_spec t}) (leaf:P.index count -> B.bytes)
  (v:V.verifier{forall (i:P.index count). V.realizes (B.length (leaf i)) 130 A.signature_limit v})
  (p:P.program n count) (q:nat) : Lemma (requires Q.bounded p q /\ (forall (i:P.index count) m. P.abort_free (sign i m)))
    (ensures D.probability (run sign sk input leaf v p initial) (any count) <=.
      sum (primitive_cost sign sk input leaf v p) count) =
  let cost = primitive_cost sign sk input leaf v p in
  let d = run sign sk input leaf v p initial in
  let one (i:P.index count) : Lemma (D.probability d (fun st -> (st i).bad) <=. cost i) =
    marginal i sign sk input leaf v p initial;
    P.security i sign sk (leaf i) input v p q in
  FStar.Classical.forall_intro one;
  union d cost count

module N = Atlas.KeySchedule.ActiveHandshake
module S = Atlas.KeySchedule.Signing

noeq type provision (count:pos) = {
  cred:P.index count -> N.credential;
  signer:(i:P.index count) -> f:S.functions{S.realizes (cred i).identity (cred i).scalar f};
  signing:(i:P.index count) -> g:G.signing{forall m.
    P.abort_free (g m) /\ D.equivalent (g m) (G.p256_signer (signer i) m)}
}
type provisioning (count:pos) = s:provision count{forall (i j:P.index count).
  (s.cred i).verification_point == (s.cred j).verification_point ==> i == j}

let public (#count:pos) (s:provisioning count) (i:P.index count) = (s.cred i).identity
let key (#count:pos) (s:provisioning count) (i:P.index count) = (s.cred i).scalar
let oracle (#count:pos) (s:provisioning count) (i:P.index count) = s.signing i

// Draw private setup once. The program receives only the public leaves.
// The RHS is an expectation of concrete reductions, not an assumption
// that a certificate can be issued for an arbitrary signature challenge.
let sampled (#n:nat) (#count:pos) (q:nat) (setup:N.law (provisioning count))
  (input:A.cv_input n{forall t. input t == A.input_spec t})
  (v:V.verifier{forall (s:provisioning count) (i:P.index count).
      V.realizes (B.length (public s i)) 130 A.signature_limit v})
  (context:(P.index count -> B.bytes) -> Tot (p:P.program n count{Q.bounded p q}))
  : Lemma (
    let play (s:provisioning count) =
      run (oracle s) (key s) input (public s) v (context (public s)) initial in
    D.probability (D.bind setup play) (any #n #count count) <=.
    D.expect setup (fun s ->
      sum (primitive_cost (oracle s) (key s) input (public s) v (context (public s))) count)) =
  let play (s:provisioning count) =
    run (oracle s) (key s) input (public s) v (context (public s)) initial in
  let lhs s = D.probability (play s) (any #n #count count) in
  let rhs s = sum (primitive_cost (oracle s) (key s) input (public s) v (context (public s))) count in
  let bound (s:provisioning count) : Lemma (lhs s <=. rhs s) =
    security (oracle s) (key s) input (public s) v (context (public s)) q in
  FStar.Classical.forall_intro bound;
  D.supported_all setup (fun s -> lhs s <=. rhs s);
  D.expect_mono setup lhs rhs;
  D.expect_bind setup play (D.indicator (any #n #count count))
