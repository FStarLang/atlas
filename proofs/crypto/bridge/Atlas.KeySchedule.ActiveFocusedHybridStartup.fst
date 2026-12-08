module Atlas.KeySchedule.ActiveFocusedHybridStartup

(* The client startup of the hybrid profile ([KEX.client_offers_hybrid]) as a
   Core program over the multi-group record [Start.record f pq]: the three
   classical draws of [ActiveFocusedStartup] (random, X25519 exponent through
   Core Generate(29), auxiliary), then the 96-byte hybrid draw through Core
   Generate(28).

   [exact] is the twin of [ActiveFocusedStartup.exact]: the driver's startup
   sampling ([ClientStartupSampling.run], four draws) scored by [native]
   equals the Core program's score, when [native] at the four draws is the
   continuation's score from the state holding both written exponents. *)

open FStar.Real
module A = Atlas.KeySchedule.ActiveFocusedHybridDH
module FS = Atlas.KeySchedule.ActiveFocusedStartup
module S = Atlas.KeySchedule.ClientStartupSampling
module U = Atlas.KeySchedule.Entropy
module R = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module Ex = Atlas.KeySchedule.DHExecution
module HDX = Atlas.KeySchedule.HybridDHExecution
module Start = Atlas.KeySchedule.HybridStartShare
module DH = Atlas.KeySchedule.DH
module P = TLS.Crypto
module C = TLS.Core
module B = TLS.Components
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module L = FStar.List.Tot
module M = TLS.MappingSimulation
module J = TLS.MappingCorrespondence
module Q = SSProve.QueryBound
module KEX = TLS13.KEX
module TB = TLS13.Bytes

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

type hdraw = option (TB.bytes_of_len 96)
type next (b:Type0) = FS.draw -> option nat -> FS.draw -> option nat -> A.code b

let after3 (h:FS.hist) (r:FS.draw) (pk:option nat) (aux:FS.draw) : FS.hist =
  FS.extend (FS.extend (FS.extend h (Some? r)) (Some? pk)) (Some? aux)

let generated (#b:Type0) (k:next b) (r:FS.draw) (pk:option nat) (aux:FS.draw) (c:nat) : A.code b =
  k r pk aux (Some c)

let last (#b:Type0) (policy:R.failure_policy) (h:FS.hist) (k:next b)
  (r:FS.draw) (pk:option nat) (aux:FS.draw) : A.code b =
  O.Choose (policy (after3 h r pk aux) 96) (k r pk aux None)
    (O.Call (C.Generate DH.hybrid_client_group) (generated k r pk aux))

let startup (#b:Type0) (policy:R.failure_policy) (h:FS.hist) (k:next b) : A.code b =
  FS.startup policy h (last policy h k)

let budget (#b:Type0) (policy:R.failure_policy) (h:FS.hist) (k:next b) (n:nat) :
  Lemma (requires forall r pk aux c. Q.bounded (k r pk aux c) n)
    (ensures Q.bounded (startup policy h k) (n+2)) =
  let each (r:FS.draw) (pk:option nat) (aux:FS.draw) : Lemma (Q.bounded (last policy h k r pk aux) (n+1)) =
    Q.monotone (k r pk aux None) n (n+1);
    Q.call (C.Generate DH.hybrid_client_group) (generated k r pk aux) n in
  FStar.Classical.forall_intro_3 each;
  FS.budget policy h (last policy h k) (n+1)

let hpk (f:X.functions) (c:hdraw) : option nat =
  match c with None -> None | Some v -> Some (HDX.client_pub f v)

let hstate (f:X.functions) (s:B.state) (c:hdraw) : B.state =
  match c with None -> s | Some v -> HDX.written_initiator f v s

(* Generate(29) through the multi-group checked handler. *)
let generate_classical (#b:Type0) (p:P.primitives) (f:X.functions) (pq:bool) (parse:TLS.Check.transcript)
  (s:B.state) (k:nat -> A.code b) (test:E.result (b & B.state) -> Tot real) :
  Lemma (D.expect (E.run (O.Call (C.Generate DH.group_id) k) (A.step p f pq parse) s) test ==
    D.expect (U.sample 32) (fun seed ->
      D.expect (E.run (k (DH.encode (f.X.public seed))) (A.step p f pq parse) (Ex.written f seed s)) test)) =
  let op = C.Generate DH.group_id in
  let dh = Start.record f pq in
  let obs = A.observe k p f pq parse test in
  A.call op k p f pq parse s test;
  E.run_invoke op (Atlas.KeySchedule.Plan.handler p dh) s;
  assert (A.step p f pq parse op s == E.run (C.generate dh DH.group_id) (B.step p C.real_policy) s);
  M.generate_expect p C.real_policy dh 0 DH.group_id s obs;
  assert (dh.C.sample_exponent DH.group_id == D.map DH.encode (U.sample 32));
  D.expect_bind (dh.C.sample_exponent DH.group_id) (fun seed -> M.generate_result dh DH.group_id seed s) obs;
  D.expect_map (U.sample 32) DH.encode (fun seed -> D.expect (M.generate_result dh DH.group_id seed s) obs);
  let one (seed:TB.bytes_of_len 32) : Lemma
    (D.expect (M.generate_result dh DH.group_id (DH.encode seed) s) obs ==
      D.expect (E.run (k (DH.encode (f.X.public seed))) (A.step p f pq parse) (Ex.written f seed s)) test) =
    DH.public_realizes f seed;
    assert (dh.C.public_share DH.group_id (DH.encode seed) == (DH.completion f).C.public_share DH.group_id (DH.encode seed));
    assert (dh.C.origin (DH.encode (f.X.public seed)) == (DH.completion f).C.origin (DH.encode (f.X.public seed)));
    assert (J.write_exponent s (DH.encode (f.X.public seed)) (DH.encode seed) == Ex.written f seed s)
      by (FStar.Tactics.trefl ()) in
  FStar.Classical.forall_intro one;
  D.expect_ext (U.sample 32) (fun seed -> D.expect (M.generate_result dh DH.group_id (DH.encode seed) s) obs)
    (fun seed -> D.expect (E.run (k (DH.encode (f.X.public seed))) (A.step p f pq parse) (Ex.written f seed s)) test)

#push-options "--initial_fuel 2 --max_fuel 8 --initial_ifuel 1 --max_ifuel 2 --z3rlimit 5"
private let attempt32 (w:D.weight) (test:option (TB.bytes_of_len 32) -> Tot real) : Lemma (
  D.expect (U.attempt 32 w) test == D.weight_value w *. test None +.
    (1.0R -. D.weight_value w) *. D.expect (U.sample 32) (fun v -> test (Some v))) =
  D.expect_map_as (U.sample 32) (fun v -> Some v) test (fun v -> test (Some v));
  assert (U.attempt 32 w == D.Weighted w (D.Return None) (D.map (fun v -> Some v) (U.sample 32)))
    by (FStar.Tactics.trefl ())

private let attempt96 (w:D.weight) (test:option (TB.bytes_of_len 96) -> Tot real) : Lemma (
  D.expect (U.attempt 96 w) test == D.weight_value w *. test None +.
    (1.0R -. D.weight_value w) *. D.expect (U.sample 96) (fun v -> test (Some v))) =
  D.expect_map_as (U.sample 96) (fun v -> Some v) test (fun v -> test (Some v));
  assert (U.attempt 96 w == D.Weighted w (D.Return None) (D.map (fun v -> Some v) (U.sample 96)))
    by (FStar.Tactics.trefl ())

private let public (h:RT.trace) (v:FS.draw) : Lemma (RT.public_history (S.after_classical_draw h v) ==
  FS.extend (RT.public_history h) (Some? v)) =
  FStar.List.Tot.Properties.map_append (fun (e:RT.event) -> e.RT.width,Some? e.RT.value) h [{RT.width=32;RT.value=v}]

(* Nested expectations of the three classical draws (named, so that statements and proofs share terms). *)
let leaf3 (#b:Type0) (p:P.primitives) (f:X.functions) (pq:bool) (parse:TLS.Check.transcript) (s:B.state)
  (k3:FS.next b) (test:E.result (b & B.state) -> Tot real) (r x aux:FS.draw) : real =
  D.expect (E.run (k3 r (FS.pk f x) aux) (A.step p f pq parse) (FS.state f s x)) test

let mid3 (#b:Type0) (p:P.primitives) (f:X.functions) (pq:bool) (parse:TLS.Check.transcript) (s:B.state)
  (policy:R.failure_policy) (h:RT.trace) (k3:FS.next b) (test:E.result (b & B.state) -> Tot real) (r x:FS.draw) : real =
  D.expect (R.ideal_source policy (S.after_classical_draw (S.after_classical_draw h r) x) 32) (leaf3 p f pq parse s k3 test r x)

let top3 (#b:Type0) (p:P.primitives) (f:X.functions) (pq:bool) (parse:TLS.Check.transcript) (s:B.state)
  (policy:R.failure_policy) (h:RT.trace) (k3:FS.next b) (test:E.result (b & B.state) -> Tot real) (r:FS.draw) : real =
  D.expect (R.ideal_source policy (S.after_classical_draw h r) 32) (mid3 p f pq parse s policy h k3 test r)

(* The three classical draws of [FS.startup] under the multi-group handler. *)
let three (#b:Type0) (p:P.primitives) (f:X.functions) (pq:bool) (parse:TLS.Check.transcript) (s:B.state)
  (policy:R.failure_policy) (h:RT.trace) (k3:FS.next b) (test:E.result (b & B.state) -> Tot real) :
  Lemma (D.expect (E.run (FS.startup policy (RT.public_history h) k3) (A.step p f pq parse) s) test ==
    D.expect (R.ideal_source policy h 32) (top3 p f pq parse s policy h k3 test)) =
  let step = A.step p f pq parse in let ideal = R.ideal_source policy in
  let seen = RT.public_history h in
  let inner = leaf3 p f pq parse s k3 test in
  let rest = mid3 p f pq parse s policy h k3 test in
  let last (r x:FS.draw) : Lemma (D.expect (E.run (FS.third policy (FS.extend seen (Some? r)) k3 r (FS.pk f x)) step
    (FS.state f s x)) test == rest r x) =
    let st = FS.state f s x in let y = FS.pk f x in let hs = FS.extend seen (Some? r) in
    public h r; public (S.after_classical_draw h r) x;
    (match x with | Some _ | None -> assert (Some? y == Some? x));
    let d = FS.coins policy (FS.extend hs (Some? y)) in
    assert (RT.public_history (S.after_classical_draw (S.after_classical_draw h r) x) == FS.extend hs (Some? y));
    assert (d == ideal (S.after_classical_draw (S.after_classical_draw h r) x) 32);
    E.run_sample_bind d (k3 r y) step st test;
    assert (FS.third policy hs k3 r y == O.bind (O.sample d) (k3 r y));
    D.expect_ext d (fun aux -> D.expect (E.run (k3 r y aux) step st) test) (inner r x) in
  let middle (r:FS.draw) = D.expect (ideal (S.after_classical_draw h r) 32) (rest r) in
  let one (r:FS.draw) : Lemma (D.expect (E.run (FS.second policy seen k3 r) step s) test == middle r) =
    public h r;
    let hs = FS.extend seen (Some? r) in let w = policy hs 32 in
    let cont = FS.generated policy hs k3 r in
    last r None;
    generate_classical p f pq parse s cont test;
    let g (v:TB.bytes_of_len 32) : real =
      D.expect (E.run (cont (DH.encode (f.X.public v))) (A.step p f pq parse) (Ex.written f v s)) test in
    assert (D.expect (E.run (O.Call (C.Generate DH.group_id) cont) step s) test == D.expect (U.sample 32) g);
    let each (v:TB.bytes_of_len 32) : Lemma (g v == rest r (Some v)) =
      last r (Some v) in
    FStar.Classical.forall_intro each;
    D.expect_ext (U.sample 32) g (fun v -> rest r (Some v));
    attempt32 w (rest r);
    assert (ideal (S.after_classical_draw h r) 32 == U.attempt 32 w);
    assert (FS.second policy seen k3 r == O.Choose w (FS.third policy hs k3 r None) (O.Call (C.Generate DH.group_id) cont));
    assert (E.run (FS.second policy seen k3 r) step s == D.Weighted w (E.run (FS.third policy hs k3 r None) step s)
      (E.run (O.Call (C.Generate DH.group_id) cont) step s));
    assert (D.expect (E.run (FS.third policy hs k3 r None) step s) test == rest r None);
    assert (D.expect (E.run (O.Call (C.Generate DH.group_id) cont) step s) test ==
      D.expect (U.sample 32) (fun v -> rest r (Some v)));
    assert (middle r == D.weight_value w *. rest r None +. (1.0R -. D.weight_value w) *.
      D.expect (U.sample 32) (fun v -> rest r (Some v))) in
  FStar.Classical.forall_intro one;
  E.run_sample_bind (FS.coins policy seen) (FS.second policy seen k3) step s test;
  assert (FS.startup policy seen k3 == O.bind (O.sample (FS.coins policy seen)) (FS.second policy seen k3));
  assert (FS.coins policy seen == ideal h 32);
  D.expect_ext (FS.coins policy seen) (fun r -> D.expect (E.run (FS.second policy seen k3 r) step s) test)
    (top3 p f pq parse s policy h k3 test)

(* The fourth (hybrid, 96-byte) draw: the client's ML-KEM||X25519 exponent, generated by Core group 28. *)
let leaf4 (#b:Type0) (p:P.primitives) (f:X.functions) (pq:bool) (parse:TLS.Check.transcript) (s:B.state)
  (k:next b) (test:E.result (b & B.state) -> Tot real) (r x aux:FS.draw) (c:hdraw) : real =
  D.expect (E.run (k r (FS.pk f x) aux (hpk f c)) (A.step p f pq parse) (hstate f (FS.state f s x) c)) test

let fourth (#b:Type0) (p:P.primitives) (f:X.functions{X.realizes f}) (pq:bool) (parse:TLS.Check.transcript) (s:B.state)
  (policy:R.failure_policy) (h:RT.trace) (k:next b) (test:E.result (b & B.state) -> Tot real) (r x aux:FS.draw) :
  Lemma (leaf3 p f pq parse s (last policy (RT.public_history h) k) test r x aux ==
    D.expect (R.ideal_source policy (S.after_classical_draw (S.after_classical_draw (S.after_classical_draw h r) x) aux) 96)
      (leaf4 p f pq parse s k test r x aux)) =
  let step = A.step p f pq parse in
  let seen = RT.public_history h in
  let y = FS.pk f x in let st = FS.state f s x in
  let h3 = S.after_classical_draw (S.after_classical_draw (S.after_classical_draw h r) x) aux in
  public h r; public (S.after_classical_draw h r) x; public (S.after_classical_draw (S.after_classical_draw h r) x) aux;
  (match x with | Some _ | None -> assert (Some? y == Some? x));
  assert (RT.public_history h3 == after3 seen r y aux);
  let w = policy (after3 seen r y aux) 96 in
  assert (R.ideal_source policy h3 96 == U.attempt 96 w);
  let cont = generated k r y aux in
  A.generate_initiator p f pq parse st cont test;
  let g (v:TB.bytes_of_len 96) : real =
    D.expect (E.run (cont (HDX.client_pub f v)) (A.step p f pq parse) (HDX.written_initiator f v st)) test in
  assert (D.expect (E.run (O.Call (C.Generate DH.hybrid_client_group) cont) step st) test == D.expect (U.sample 96) g);
  let each (v:TB.bytes_of_len 96) : Lemma (g v == leaf4 p f pq parse s k test r x aux (Some v)) = () in
  FStar.Classical.forall_intro each;
  D.expect_ext (U.sample 96) g (fun v -> leaf4 p f pq parse s k test r x aux (Some v));
  attempt96 w (leaf4 p f pq parse s k test r x aux);
  assert (last policy seen k r y aux == O.Choose w (k r y aux None) (O.Call (C.Generate DH.hybrid_client_group) cont));
  assert (E.run (last policy seen k r y aux) step st == D.Weighted w (E.run (k r y aux None) step st)
    (E.run (O.Call (C.Generate DH.hybrid_client_group) cont) step st));
  assert (D.expect (E.run (k r y aux None) step st) test == leaf4 p f pq parse s k test r x aux None)

(* The hybrid client startup refines the four sampled draws of the shipped client offer. *)
let exact (#b:Type0) (p:P.primitives) (f:X.functions{X.realizes f}) (pq:bool) (parse:TLS.Check.transcript) (s:B.state)
  (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (h:RT.trace) (k:next b)
  (test:E.result (b & B.state) -> Tot real) (native:S.outcome -> Tot real) :
  Lemma (requires KEX.client_offers_hybrid /\ (forall r x aux c.
      native (S.observed (S.hybrid_samples r x aux c)) == leaf4 p f pq parse s k test r x aux c))
    (ensures D.expect (S.run rng h) native ==
      D.expect (E.run (startup policy (RT.public_history h) k) (A.step p f pq parse) s) test) =
  let ideal = R.ideal_source policy in
  let seen = RT.public_history h in
  let k3 = last policy seen k in
  S.run_refines rng policy h;
  S.hybrid_expectation ideal h native;
  three p f pq parse s policy h k3 test;
  let level3 (r x:FS.draw) : Lemma (mid3 p f pq parse s policy h k3 test r x ==
      D.expect (ideal (S.after_classical_draw (S.after_classical_draw h r) x) 32) (fun auxiliary ->
        D.expect (ideal (S.after_classical_draw (S.after_classical_draw (S.after_classical_draw h r) x) auxiliary) 96)
          (fun hybrid -> native (S.observed (S.hybrid_samples r x auxiliary hybrid))))) =
    let one (aux:FS.draw) : Lemma (leaf3 p f pq parse s k3 test r x aux ==
        D.expect (ideal (S.after_classical_draw (S.after_classical_draw (S.after_classical_draw h r) x) aux) 96)
          (fun hybrid -> native (S.observed (S.hybrid_samples r x aux hybrid)))) =
      fourth p f pq parse s policy h k test r x aux;
      D.expect_ext (ideal (S.after_classical_draw (S.after_classical_draw (S.after_classical_draw h r) x) aux) 96)
        (leaf4 p f pq parse s k test r x aux) (fun hybrid -> native (S.observed (S.hybrid_samples r x aux hybrid))) in
    FStar.Classical.forall_intro one;
    D.expect_ext (ideal (S.after_classical_draw (S.after_classical_draw h r) x) 32)
      (leaf3 p f pq parse s k3 test r x) (fun auxiliary ->
        D.expect (ideal (S.after_classical_draw (S.after_classical_draw (S.after_classical_draw h r) x) auxiliary) 96)
          (fun hybrid -> native (S.observed (S.hybrid_samples r x auxiliary hybrid)))) in
  let level2 (r:FS.draw) : Lemma (top3 p f pq parse s policy h k3 test r ==
      D.expect (ideal (S.after_classical_draw h r) 32) (fun own ->
        D.expect (ideal (S.after_classical_draw (S.after_classical_draw h r) own) 32) (fun auxiliary ->
          D.expect (ideal (S.after_classical_draw (S.after_classical_draw (S.after_classical_draw h r) own) auxiliary) 96)
            (fun hybrid -> native (S.observed (S.hybrid_samples r own auxiliary hybrid)))))) =
    FStar.Classical.forall_intro (level3 r);
    D.expect_ext (ideal (S.after_classical_draw h r) 32) (mid3 p f pq parse s policy h k3 test r) (fun own ->
        D.expect (ideal (S.after_classical_draw (S.after_classical_draw h r) own) 32) (fun auxiliary ->
          D.expect (ideal (S.after_classical_draw (S.after_classical_draw (S.after_classical_draw h r) own) auxiliary) 96)
            (fun hybrid -> native (S.observed (S.hybrid_samples r own auxiliary hybrid))))) in
  FStar.Classical.forall_intro level2;
  D.expect_ext (ideal h 32) (top3 p f pq parse s policy h k3 test) (fun random ->
    D.expect (ideal (S.after_classical_draw h random) 32) (fun own ->
      D.expect (ideal (S.after_classical_draw (S.after_classical_draw h random) own) 32) (fun auxiliary ->
        D.expect (ideal (S.after_classical_draw (S.after_classical_draw (S.after_classical_draw h random) own) auxiliary) 96)
          (fun hybrid -> native (S.observed (S.hybrid_samples random own auxiliary hybrid))))))
#pop-options
