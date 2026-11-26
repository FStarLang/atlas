module Atlas.KeySchedule.ActiveFocusedStartup

open FStar.Real
module A = Atlas.KeySchedule.ActiveFocusedDH
module S = Atlas.KeySchedule.ClientStartupSampling
module U = Atlas.KeySchedule.Entropy
module R = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module X = Atlas.KeySchedule.X25519
module Ex = Atlas.KeySchedule.DHExecution
module DH = Atlas.KeySchedule.DH
module C = TLS.Core
module B = TLS.Components
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module L = FStar.List.Tot

type draw = option (TLS13.Bytes.bytes_of_len 32)
type hist = list (nat & bool)
type next (b:Type0) = draw -> option nat -> draw -> A.code b
let extend (h:hist) (ok:bool) = L.append h [(32,ok)]
let coins (policy:R.failure_policy) (h:hist) = U.attempt 32 (policy h 32)

let third (#b:Type0) (policy:R.failure_policy) (h:hist) (k:next b) (r:draw) (pk:option nat) : A.code b =
  O.bind (O.sample (coins policy (extend h (Some? pk)))) (k r pk)

let generated (#b:Type0) (policy:R.failure_policy) (h:hist) (k:next b) (r:draw) (pk:nat) =
  third policy h k r (Some pk)

let second (#b:Type0) (policy:R.failure_policy) (h0:hist) (k:next b) (r:draw) : A.code b =
  let h = extend h0 (Some? r) in
  O.Choose (policy h 32) (third policy h k r None)
    (O.Call (C.Generate DH.group_id) (generated policy h k r))

let startup (#b:Type0) (policy:R.failure_policy) (h:hist) (k:next b) : A.code b =
  O.bind (O.sample (coins policy h)) (second policy h k)

module Q = SSProve.QueryBound
let budget (#b:Type0) (policy:R.failure_policy) (h:hist) (k:next b) (n:nat) :
  Lemma (requires forall r pk aux. Q.bounded (k r pk aux) n)
    (ensures Q.bounded (startup policy h k) (n+1)) =
  let one (r:draw) : Lemma (Q.bounded (second policy h k r) (n+1)) =
    let hs = extend h (Some? r) in
    let each (pk:option nat) : Lemma (Q.bounded (third policy hs k r pk) n) =
      let d = coins policy (extend hs (Some? pk)) in
      Atlas.KeySchedule.ActiveTrafficFinished.no_calls #C.request #C.response d;
      Q.bind (O.sample d) (k r pk) 0 n in
    each None; Q.monotone (third policy hs k r None) n (n+1);
    FStar.Classical.forall_intro (fun v -> each (Some v));
    Q.call (C.Generate DH.group_id) (generated policy hs k r) n in
  FStar.Classical.forall_intro one;
  Atlas.KeySchedule.ActiveTrafficFinished.no_calls #C.request #C.response (coins policy h);
  Q.bind (O.sample (coins policy h)) (second policy h k) 0 (n+1)

let pk (f:X.functions) (x:draw) = match x with | None -> None | Some v -> Some (DH.encode (f.public v))
let state (f:X.functions) (s:B.state) (x:draw) = match x with | None -> s | Some v -> Ex.written f v s

private let attempt (w:D.weight) (test:draw -> Tot real) : Lemma (
  D.expect (U.attempt 32 w) test == D.weight_value w *. test None +.
    (1.0R -. D.weight_value w) *. D.expect (U.sample 32) (fun v -> test (Some v))) =
  D.expect_map_as (U.sample 32) (fun v -> Some v) test (fun v -> test (Some v));
  assert (U.attempt 32 w == D.Weighted w (D.Return None) (D.map (fun v -> Some v) (U.sample 32)))
    by (FStar.Tactics.trefl ())

private let public (h:RT.trace) (v:draw) : Lemma (RT.public_history (S.after_classical_draw h v) ==
  extend (RT.public_history h) (Some? v)) =
  FStar.List.Tot.Properties.map_append (fun (e:RT.event) -> e.width,Some? e.value) h [{RT.width=32;value=v}]

let exact (#b:Type0) (p:TLS.Crypto.primitives) (f:X.functions) (parse:TLS.Check.transcript) (s:B.state)
  (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (h:RT.trace) (k:next b)
  (test:E.result (b & B.state) -> Tot real) (native:S.outcome -> Tot real) :
  Lemma (requires not TLS13.KEX.client_offers_hybrid /\ (forall r x aux. not TLS13.KEX.client_offers_hybrid ==>
    native (S.observed (S.classical_samples r x aux)) ==
    D.expect (E.run (k r (pk f x) aux) (A.step p f parse) (state f s x)) test))
    (ensures D.expect (S.run rng h) native ==
      D.expect (E.run (startup policy (RT.public_history h) k) (A.step p f parse) s) test) =
  let step = A.step p f parse in let ideal = R.ideal_source policy in
  let seen = RT.public_history h in
  let rest (r x:draw) = D.expect (ideal (S.after_classical_draw (S.after_classical_draw h r) x) 32)
    (fun aux -> native (S.observed (S.classical_samples r x aux))) in
  let last (r x:draw) : Lemma (D.expect (E.run (third policy (extend seen (Some? r)) k r (pk f x)) step (state f s x)) test ==
    rest r x) =
    let st = state f s x in let y = pk f x in let hs = extend seen (Some? r) in
    public h r; public (S.after_classical_draw h r) x;
    (match x with | Some _ | None -> assert (Some? y == Some? x));
    let d = coins policy (extend hs (Some? y)) in
    E.run_sample_bind d (k r y) step st test;
    D.expect_ext d (fun aux -> D.expect (E.run (k r y aux) step st) test)
      (fun aux -> native (S.observed (S.classical_samples r x aux))) in
  let middle (r:draw) = D.expect (ideal (S.after_classical_draw h r) 32) (rest r) in
  let one (r:draw) : Lemma (D.expect (E.run (second policy seen k r) step s) test == middle r) =
    public h r;
    let hs = extend seen (Some? r) in let w = policy hs 32 in
    let cont = generated policy hs k r in
    last r None;
    A.generate p f parse s cont test;
    let each (v:TLS13.Bytes.bytes_of_len 32) : Lemma (D.expect
      (E.run (cont (DH.encode (f.public v))) (A.step p f parse) (Ex.written f v s)) test == rest r (Some v)) =
      last r (Some v) in
    FStar.Classical.forall_intro each;
    D.expect_ext (U.sample 32) (fun v -> D.expect (E.run (cont (DH.encode (f.public v))) (A.step p f parse) (Ex.written f v s)) test)
      (fun v -> rest r (Some v));
    attempt w (rest r);
    assert (ideal (S.after_classical_draw h r) 32 == U.attempt 32 w);
    assert (second policy seen k r == O.Choose w (third policy hs k r None) (O.Call (C.Generate DH.group_id) cont));
    assert (middle r == D.weight_value w *. rest r None +. (1.0R -. D.weight_value w) *.
      D.expect (U.sample 32) (fun v -> rest r (Some v))) in
  FStar.Classical.forall_intro one;
  E.run_sample_bind (coins policy seen) (second policy seen k) step s test;
  D.expect_ext (coins policy seen) (fun r -> D.expect (E.run (second policy seen k r) step s) test) middle;
  S.run_refines rng policy h;
  S.classical_expectation ideal h native;
  let per (r:draw) : Lemma (middle r == D.expect (ideal (S.after_classical_draw h r) 32) (fun x ->
    D.expect (ideal (S.after_classical_draw (S.after_classical_draw h r) x) 32)
      (fun aux -> native (S.observed (S.classical_samples r x aux))))) =
    D.expect_ext (ideal (S.after_classical_draw h r) 32) (rest r) (fun x ->
      D.expect (ideal (S.after_classical_draw (S.after_classical_draw h r) x) 32)
        (fun aux -> native (S.observed (S.classical_samples r x aux)))) in
  FStar.Classical.forall_intro per;
  D.expect_ext (ideal h 32) middle (fun r -> D.expect (ideal (S.after_classical_draw h r) 32) (fun x ->
    D.expect (ideal (S.after_classical_draw (S.after_classical_draw h r) x) 32)
      (fun aux -> native (S.observed (S.classical_samples r x aux)))))
