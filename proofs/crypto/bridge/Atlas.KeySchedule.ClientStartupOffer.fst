module Atlas.KeySchedule.ClientStartupOffer

(* The client startup draws for both builds: three 32-byte draws (random,
   X25519 exponent, P-256 exponent), followed by the 96-byte hybrid
   initiator seed iff [KEX.client_offers_hybrid].

   [samples r o a hy] is the generic draw list (the hybrid draw [hy] is
   ignored by the classical build), [finish] the optional fourth expectation,
   and [expectation] the four-level unfolding of [Startup.run] that holds in
   both builds. [tail]/[program] give the matching entropy programs. *)

open FStar.Real

module B = TLS13.Bytes
module KEX = TLS13.KEX
module RT = TLS13.Crypto.RandomTrace
module Random = Atlas.KeySchedule.RandomTrace
module Startup = Atlas.KeySchedule.ClientStartupSampling
module Program = Atlas.KeySchedule.EntropyProgram
module O = SSProve.Oracle
module D = SSProve.Distribution
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold type draw = option (B.bytes_of_len 32)
unfold type hdraw = option (B.bytes_of_len 96)
unfold let after = Startup.after_classical_draw

let samples (r o a:draw) (hy:hdraw) : Startup.samples Startup.widths =
  if KEX.client_offers_hybrid then Startup.hybrid_samples r o a hy
  else Startup.classical_samples r o a

let samples_classical (r o a:draw) (hy:hdraw)
  : Lemma (requires not KEX.client_offers_hybrid)
      (ensures samples r o a hy == Startup.classical_samples r o a)
  = ()

let samples_hybrid (r o a:draw) (hy:hdraw)
  : Lemma (requires KEX.client_offers_hybrid)
      (ensures samples r o a hy == Startup.hybrid_samples r o a hy)
  = ()

let samples_draws (r o a:draw) (hy:hdraw)
  : Lemma ((samples r o a hy) ==
      L.append [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=a}]
        (if KEX.client_offers_hybrid then [{RT.width=96; RT.value=hy}] else []))
  =
  assert_norm (L.append [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=a}]
    [{RT.width=96; RT.value=hy}] ==
    [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=a}; {RT.width=96; RT.value=hy}]);
  assert_norm (L.append [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=a}] [] ==
    [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=a}])

(* The fourth (hybrid) expectation, trivial in the classical build. *)
let finish (rng:Random.source) (h3:RT.trace) (k:hdraw -> Tot real) : real =
  if KEX.client_offers_hybrid then D.expect (rng h3 96) k else k None

let level3 (rng:Random.source) (history:RT.trace) (f:draw -> draw -> draw -> Tot real) : real =
  D.expect (rng history 32) (fun r ->
    D.expect (rng (after history r) 32) (fun o ->
      D.expect (rng (after (after history r) o) 32) (fun a -> f r o a)))

let level3_ext (rng:Random.source) (history:RT.trace) (f g:draw -> draw -> draw -> Tot real)
  : Lemma (requires forall r o a. f r o a == g r o a)
      (ensures level3 rng history f == level3 rng history g)
  =
  let two (r:draw) : Lemma (
      D.expect (rng (after history r) 32) (fun o ->
        D.expect (rng (after (after history r) o) 32) (fun a -> f r o a)) ==
      D.expect (rng (after history r) 32) (fun o ->
        D.expect (rng (after (after history r) o) 32) (fun a -> g r o a))) =
    let one (o:draw) : Lemma (
        D.expect (rng (after (after history r) o) 32) (fun a -> f r o a) ==
        D.expect (rng (after (after history r) o) 32) (fun a -> g r o a)) =
      D.expect_ext (rng (after (after history r) o) 32) (fun a -> f r o a) (fun a -> g r o a) in
    FStar.Classical.forall_intro one;
    D.expect_ext (rng (after history r) 32)
      (fun o -> D.expect (rng (after (after history r) o) 32) (fun a -> f r o a))
      (fun o -> D.expect (rng (after (after history r) o) 32) (fun a -> g r o a)) in
  FStar.Classical.forall_intro two;
  D.expect_ext (rng history 32)
    (fun r -> D.expect (rng (after history r) 32) (fun o ->
      D.expect (rng (after (after history r) o) 32) (fun a -> f r o a)))
    (fun r -> D.expect (rng (after history r) 32) (fun o ->
      D.expect (rng (after (after history r) o) 32) (fun a -> g r o a)))

let leaf (rng:Random.source) (history:RT.trace) (test:Startup.outcome -> Tot real) (r o a:draw) : real =
  finish rng (after (after (after history r) o) a) (fun hy -> test (Startup.observed (samples r o a hy)))

let expectation (rng:Random.source) (history:RT.trace) (test:Startup.outcome -> Tot real)
  : Lemma (D.expect (Startup.run rng history) test == level3 rng history (leaf rng history test))
  =
  if KEX.client_offers_hybrid then (
    Startup.hybrid_expectation rng history test;
    let same (r o a:draw) : Lemma (
        D.expect (rng (after (after (after history r) o) a) 96)
          (fun hybrid -> test (Startup.observed (Startup.hybrid_samples r o a hybrid))) ==
        leaf rng history test r o a) =
      D.expect_ext (rng (after (after (after history r) o) a) 96)
        (fun hybrid -> test (Startup.observed (Startup.hybrid_samples r o a hybrid)))
        (fun hy -> test (Startup.observed (samples r o a hy))) in
    FStar.Classical.forall_intro_3 same;
    level3_ext rng history (fun r o a ->
      D.expect (rng (after (after (after history r) o) a) 96)
        (fun hybrid -> test (Startup.observed (Startup.hybrid_samples r o a hybrid))))
      (leaf rng history test);
    assert (level3 rng history (fun r o a ->
      D.expect (rng (after (after (after history r) o) a) 96)
        (fun hybrid -> test (Startup.observed (Startup.hybrid_samples r o a hybrid)))) ==
      D.expect (rng history 32) (fun random ->
        D.expect (rng (after history random) 32) (fun own ->
          D.expect (rng (after (after history random) own) 32) (fun auxiliary ->
            D.expect (rng (after (after (after history random) own) auxiliary) 96)
              (fun hybrid -> test (Startup.observed (Startup.hybrid_samples random own auxiliary hybrid)))))))
      by (FStar.Tactics.norm [delta_only [`%level3]]; FStar.Tactics.trefl ())
  ) else (
    Startup.classical_expectation rng history test;
    FStar.Classical.forall_intro_3 (fun (r o a:draw) -> assert (
      test (Startup.observed (Startup.classical_samples r o a)) == leaf rng history test r o a));
    level3_ext rng history (fun r o a -> test (Startup.observed (Startup.classical_samples r o a)))
      (leaf rng history test);
    assert (level3 rng history (fun r o a -> test (Startup.observed (Startup.classical_samples r o a))) ==
      D.expect (rng history 32) (fun random ->
        D.expect (rng (after history random) 32) (fun own ->
          D.expect (rng (after (after history random) own) 32) (fun auxiliary ->
            test (Startup.observed (Startup.classical_samples random own auxiliary))))))
      by (FStar.Tactics.norm [delta_only [`%level3]]; FStar.Tactics.trefl ())
  )

(* Entropy programs drawing the startup samples, then continuing with [k]. *)

let hybrid_cont (#a:Type0) (k:Startup.outcome -> Tot (Program.code a)) (r o x:draw) (hy:hdraw)
  : Program.code a =
  k (Startup.observed (samples r o x hy))

let tail (#a:Type0) (k:Startup.outcome -> Tot (Program.code a)) (r o x:draw) : Program.code a =
  if KEX.client_offers_hybrid then O.Call 96 (hybrid_cont k r o x)
  else k (Startup.observed (samples r o x None))

let third (#a:Type0) (k:Startup.outcome -> Tot (Program.code a)) (r o:draw) : Program.code a =
  O.Call 32 (tail k r o)

let second (#a:Type0) (k:Startup.outcome -> Tot (Program.code a)) (r:draw) : Program.code a =
  O.Call 32 (third k r)

let program (#a:Type0) (k:Startup.outcome -> Tot (Program.code a)) : Program.code a =
  O.Call 32 (second k)

let program_sequential (#a:Type0) (k:Startup.outcome -> Tot (Program.code a))
  : Lemma (requires forall start. Program.sequential (k start))
      (ensures Program.sequential (program k))
  =
  let t (r o x:draw) : Lemma (Program.sequential (tail k r o x)) =
    if KEX.client_offers_hybrid then
      Program.call_sequential 96 (hybrid_cont k r o x)
    else () in
  FStar.Classical.forall_intro_3 t;
  let s (r:draw) : Lemma (Program.sequential (second k r)) =
    let u (o:draw) : Lemma (Program.sequential (third k r o)) =
      Program.call_sequential 32 (tail k r o) in
    FStar.Classical.forall_intro u;
    Program.call_sequential 32 (third k r) in
  FStar.Classical.forall_intro s;
  Program.call_sequential 32 (second k)

let program_trace (#a:Type0) (k:Startup.outcome -> Tot (Program.code a))
  (r o x:draw) (hy:hdraw) (suffix:RT.trace) (result:a)
  : Lemma (requires Program.executes (k (Startup.observed (samples r o x hy))) suffix result)
      (ensures Program.executes (program k) (L.append (samples r o x hy) suffix) result)
  =
  let rest : RT.trace = if KEX.client_offers_hybrid then {RT.width=96; RT.value=hy}::suffix else suffix in
  if KEX.client_offers_hybrid then
    Program.call_trace 96 (hybrid_cont k r o x) hy suffix result
  else ();
  assert (Program.executes (tail k r o x) rest result);
  Program.call_trace 32 (tail k r o) x rest result;
  Program.call_trace 32 (third k r) o ({RT.width=32; RT.value=x}::rest) result;
  Program.call_trace 32 (second k) r ({RT.width=32; RT.value=o}::{RT.width=32; RT.value=x}::rest) result;
  samples_draws r o x hy;
  let opt : RT.trace = if KEX.client_offers_hybrid then [{RT.width=96; RT.value=hy}] else [] in
  let three : RT.trace = [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=x}] in
  FStar.List.Tot.Properties.append_assoc three opt suffix;
  assert (L.append opt suffix == rest);
  assert_norm (L.append [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=x}] rest ==
    {RT.width=32; RT.value=r}::{RT.width=32; RT.value=o}::{RT.width=32; RT.value=x}::rest)

let continued (#a:Type0) (k:Startup.outcome -> Tot (Program.code a))
  (rng:Random.source) (history:RT.trace) (test:a -> Tot real) (start:Startup.outcome) : real =
  D.expect (Program.run (k start) rng (L.append history start.draws)) test

let tail_value (#a:Type0) (k:Startup.outcome -> Tot (Program.code a))
  (rng:Random.source) (history:RT.trace) (test:a -> Tot real) (r o x:draw) : real =
  D.expect (Program.run (tail k r o x) rng (after (after (after history r) o) x)) test

private let history_draws (history:RT.trace) (r o x:draw) (hy:hdraw)
  : Lemma (L.append history (samples r o x hy) ==
      L.append (after (after (after history r) o) x)
        (if KEX.client_offers_hybrid then [{RT.width=96; RT.value=hy}] else []))
  =
  samples_draws r o x hy;
  let e (v:draw) : RT.trace = [{RT.width=32; RT.value=v}] in
  let opt : RT.trace = if KEX.client_offers_hybrid then [{RT.width=96; RT.value=hy}] else [] in
  FStar.List.Tot.Properties.append_assoc history (e r) (e o);
  FStar.List.Tot.Properties.append_assoc history (L.append (e r) (e o)) (e x);
  FStar.List.Tot.Properties.append_assoc history
    (L.append (L.append (e r) (e o)) (e x)) opt;
  assert_norm (L.append (L.append [{RT.width=32; RT.value=r}] [{RT.width=32; RT.value=o}])
    [{RT.width=32; RT.value=x}] ==
    [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=x}])

private let tail_leaf (#a:Type0) (k:Startup.outcome -> Tot (Program.code a))
  (rng:Random.source) (history:RT.trace) (test:a -> Tot real) (r o x:draw)
  : Lemma (tail_value k rng history test r o x == leaf rng history (continued k rng history test) r o x)
  =
  let h3 = after (after (after history r) o) x in
  if KEX.client_offers_hybrid then (
    Program.call rng h3 96 (hybrid_cont k r o x) test;
    let one (hy:hdraw) : Lemma (
        D.expect (Program.run (hybrid_cont k r o x hy) rng (L.append h3 [{RT.width=96; RT.value=hy}])) test ==
        continued k rng history test (Startup.observed (samples r o x hy))) =
      history_draws history r o x hy in
    FStar.Classical.forall_intro one;
    D.expect_ext (rng h3 96)
      (fun value -> D.expect (Program.run (hybrid_cont k r o x value) rng
        (L.append h3 [{RT.width=96; RT.value=value}])) test)
      (fun hy -> continued k rng history test (Startup.observed (samples r o x hy)));
    assert (leaf rng history (continued k rng history test) r o x ==
      D.expect (rng h3 96) (fun hy -> continued k rng history test (Startup.observed (samples r o x hy))))
      by (FStar.Tactics.norm [delta_only [`%leaf; `%finish]]; FStar.Tactics.smt ())
  ) else (
    history_draws history r o x None;
    FStar.List.Tot.Properties.append_l_nil h3
  )

private let third_value (#a:Type0) (k:Startup.outcome -> Tot (Program.code a))
  (rng:Random.source) (history:RT.trace) (test:a -> Tot real) (r o:draw)
  : Lemma (D.expect (Program.run (third k r o) rng (after (after history r) o)) test ==
      D.expect (rng (after (after history r) o) 32) (fun x -> tail_value k rng history test r o x))
  =
  let h2 = after (after history r) o in
  Program.call rng h2 32 (tail k r o) test;
  D.expect_ext (rng h2 32)
    (fun value -> D.expect (Program.run (tail k r o value) rng (L.append h2 [{RT.width=32; RT.value=value}])) test)
    (fun x -> tail_value k rng history test r o x)

private let second_value (#a:Type0) (k:Startup.outcome -> Tot (Program.code a))
  (rng:Random.source) (history:RT.trace) (test:a -> Tot real) (r:draw)
  : Lemma (D.expect (Program.run (second k r) rng (after history r)) test ==
      D.expect (rng (after history r) 32) (fun o ->
        D.expect (rng (after (after history r) o) 32) (fun x -> tail_value k rng history test r o x)))
  =
  let h1 = after history r in
  Program.call rng h1 32 (third k r) test;
  FStar.Classical.forall_intro (third_value k rng history test r);
  D.expect_ext (rng h1 32)
    (fun value -> D.expect (Program.run (third k r value) rng (L.append h1 [{RT.width=32; RT.value=value}])) test)
    (fun o -> D.expect (rng (after (after history r) o) 32) (fun x -> tail_value k rng history test r o x))

let program_expectation (#a:Type0) (k:Startup.outcome -> Tot (Program.code a))
  (rng:Random.source) (history:RT.trace) (test:a -> Tot real)
  : Lemma (D.expect (Program.run (program k) rng history) test ==
      D.expect (Startup.run rng history) (continued k rng history test))
  =
  Program.call rng history 32 (second k) test;
  FStar.Classical.forall_intro (second_value k rng history test);
  D.expect_ext (rng history 32)
    (fun value -> D.expect (Program.run (second k value) rng (L.append history [{RT.width=32; RT.value=value}])) test)
    (fun r -> D.expect (rng (after history r) 32) (fun o ->
        D.expect (rng (after (after history r) o) 32) (fun x -> tail_value k rng history test r o x)));
  assert (level3 rng history (tail_value k rng history test) ==
    D.expect (rng history 32) (fun r -> D.expect (rng (after history r) 32) (fun o ->
        D.expect (rng (after (after history r) o) 32) (fun x -> tail_value k rng history test r o x))))
    by (FStar.Tactics.norm [delta_only [`%level3]]; FStar.Tactics.trefl ());
  FStar.Classical.forall_intro_3 (tail_leaf k rng history test);
  level3_ext rng history (tail_value k rng history test) (leaf rng history (continued k rng history test));
  expectation rng history (continued k rng history test)

(* Every startup draw list is [samples] of its values. *)

let widths_cases ()
  : Lemma (Startup.widths == (if KEX.client_offers_hybrid then [32;32;32;96] else [32;32;32]))
  =
  if KEX.client_offers_hybrid then
    assert (Startup.widths == [32;32;32;96])
      by (FStar.Tactics.norm [delta_only [`%Startup.widths; `%L.append]; iota; zeta]; FStar.Tactics.smt ())
  else
    assert (Startup.widths == [32;32;32])
      by (FStar.Tactics.norm [delta_only [`%Startup.widths; `%L.append]; iota; zeta]; FStar.Tactics.smt ())

#push-options "--fuel 5"
let decompose (d:Startup.samples Startup.widths)
  : r:(draw & draw & draw & hdraw){let (x1,x2,x3,x4) = r in d == samples x1 x2 x3 x4}
  =
  widths_cases ();
  match d with
  | e1::e2::e3::rest ->
    assert (e1.RT.width == 32 /\ e2.RT.width == 32 /\ e3.RT.width == 32);
    let v1 : draw = e1.RT.value in
    let v2 : draw = e2.RT.value in
    let v3 : draw = e3.RT.value in
    if KEX.client_offers_hybrid then (
      match rest with
      | [e4] ->
        assert (e4.RT.width == 96);
        let v4 : hdraw = e4.RT.value in
        samples_draws v1 v2 v3 v4;
        assert_norm (L.append [{RT.width=32; RT.value=v1}; {RT.width=32; RT.value=v2}; {RT.width=32; RT.value=v3}]
          [{RT.width=96; RT.value=v4}] ==
          [{RT.width=32; RT.value=v1}; {RT.width=32; RT.value=v2}; {RT.width=32; RT.value=v3}; {RT.width=96; RT.value=v4}]);
        (v1, v2, v3, v4)
    ) else (
      assert (rest == []);
      samples_draws v1 v2 v3 None;
      assert_norm (L.append [{RT.width=32; RT.value=v1}; {RT.width=32; RT.value=v2}; {RT.width=32; RT.value=v3}] [] ==
        [{RT.width=32; RT.value=v1}; {RT.width=32; RT.value=v2}; {RT.width=32; RT.value=v3}]);
      (v1, v2, v3, None)
    )
#pop-options
