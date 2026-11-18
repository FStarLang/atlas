module Atlas.KeySchedule.EntropyProgram

open FStar.Real

module B = TLS13.Bytes
module RT = TLS13.Crypto.RandomTrace
module Random = Atlas.KeySchedule.RandomTrace
module D = SSProve.Distribution
module O = SSProve.Oracle
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold let response (width:nat) : Type0 = option (B.bytes_of_len width)
type code (a:Type0) = O.code nat response a

private let returning (#a:Type0) (width:nat) (observe:response width -> Tot a)
  (value:response width) : code a = O.Ret (observe value)

let sample (#a:Type0) (width:nat) (observe:response width -> Tot a) : code a =
  O.Call width (returning width observe)

let handler (rng:Random.source) : O.handler nat response RT.trace =
  fun width history ->
    D.map #(response width) #(response width & RT.trace)
      (fun value -> value,L.append history [{RT.width=width; RT.value=value}]) (rng history width)

let run (#a:Type0) (p:code a) (rng:Random.source) (history:RT.trace) : D.dist a =
  D.map fst (O.run p (handler rng) history)

let rec sequential (#a:Type0) (p:code a) : Tot prop (decreases p) =
  match p with
  | O.Ret _ -> True
  | O.Call _ cont -> forall value. sequential (cont value)
  | _ -> False

let call_sequential (#a:Type0) (width:nat) (cont:response width -> code a)
  : Lemma
      (requires forall value. sequential (cont value))
      (ensures sequential (O.Call width cont))
  = ()

let rec executes (#a:Type0) (p:code a) (events:RT.trace) (result:a) : Tot prop (decreases p) =
  match p with
  | O.Ret value -> events == [] /\ result == value
  | O.Call width cont ->
    (match events with
     | event::rest -> if event.width = width then executes (cont event.value) rest result else False
     | [] -> False)
  | _ -> False

let call_trace (#a:Type0) (width:nat) (cont:response width -> code a)
  (value:response width) (events:RT.trace) (result:a)
  : Lemma
      (requires executes (cont value) events result)
      (ensures executes (O.Call width cont) ({RT.width=width; RT.value=value}::events) result)
  = ()

let sound (#a #b:Type0) (actual:code a) (specification:code b) (observe:a -> Tot b) : prop =
  forall events result. executes actual events result ==> executes specification events (observe result)

private let step (rng:Random.source) (history:RT.trace) (width:nat)
  (test:response width & RT.trace -> Tot real)
  : Lemma (
      D.expect (handler rng width history) test ==
      D.expect (rng history width)
        (fun value -> test (value,L.append history [{RT.width=width; RT.value=value}])))
  =
  assert (handler rng width history ==
    D.map #(response width) #(response width & RT.trace)
      (fun value -> value,L.append history [{RT.width=width; RT.value=value}]) (rng history width))
    by (FStar.Tactics.trefl ());
  D.expect_map_as #(response width) #(response width & RT.trace) (rng history width)
    (fun value -> value,L.append history [{RT.width=width; RT.value=value}]) test
    (fun value -> test (value,L.append history [{RT.width=width; RT.value=value}]))

let call (#a:Type0) (rng:Random.source) (history:RT.trace) (width:nat)
  (cont:response width -> code a) (test:a -> Tot real)
  : Lemma (
      D.expect (run (O.Call width cont) rng history) test ==
      D.expect (rng history width) (fun value ->
        D.expect (run (cont value) rng (L.append history [{RT.width=width; RT.value=value}])) test))
  =
  let project (result:a & RT.trace) : real = test (fst result) in
  assert (run (O.Call width cont) rng history == D.map fst (O.run (O.Call width cont) (handler rng) history))
    by (FStar.Tactics.trefl ());
  assert (handler rng width history ==
    D.map #(response width) #(response width & RT.trace)
      (fun value -> value,L.append history [{RT.width=width; RT.value=value}]) (rng history width))
    by (FStar.Tactics.trefl ());
  D.expect_map_as #(a & RT.trace) #a (O.run (O.Call width cont) (handler rng) history) fst test project;
  assert (D.expect (run (O.Call width cont) rng history) test ==
    D.expect (O.run (O.Call width cont) (handler rng) history) project);
  O.run_call width cont (handler rng) history project;
  assert (D.expect (run (O.Call width cont) rng history) test ==
    D.expect (handler rng width history)
      (fun ys -> D.expect (O.run (cont (fst ys)) (handler rng) (snd ys)) project));
  step rng history width
    (fun ys -> D.expect (O.run (cont (fst ys)) (handler rng) (snd ys)) project);
  D.expect_ext (rng history width)
    (fun value -> (fun ys -> D.expect (O.run (cont (fst ys)) (handler rng) (snd ys)) project)
      (value,L.append history [{RT.width=width; RT.value=value}]))
    (fun value -> D.expect (O.run (cont value) (handler rng)
      (L.append history [{RT.width=width; RT.value=value}])) project);
  assert (D.expect (run (O.Call width cont) rng history) test ==
    D.expect (rng history width) (fun value -> D.expect (O.run (cont value) (handler rng)
      (L.append history [{RT.width=width; RT.value=value}])) project));
  let one (value:response width)
    : Lemma (
        D.expect (run (cont value) rng (L.append history [{RT.width=width; RT.value=value}])) test ==
        D.expect (O.run (cont value) (handler rng) (L.append history [{RT.width=width; RT.value=value}]))
          project) =
    D.expect_map_as #(a & RT.trace) #a (O.run (cont value) (handler rng)
      (L.append history [{RT.width=width; RT.value=value}])) fst test project in
  FStar.Classical.forall_intro one;
  D.expect_ext (rng history width)
    (fun value -> D.expect (O.run (cont value) (handler rng)
      (L.append history [{RT.width=width; RT.value=value}])) project)
    (fun value -> D.expect (run (cont value) rng (L.append history [{RT.width=width; RT.value=value}])) test)

let sample_expectation (#a:Type0) (rng:Random.source) (history:RT.trace) (width:nat)
  (observe:response width -> Tot a) (test:a -> Tot real)
  : Lemma (
      D.expect (run (sample width observe) rng history) test ==
      D.expect (rng history width) (fun value -> test (observe value)))
  =
  assert (sample width observe == O.Call #nat #response #a width (returning width observe))
    by (FStar.Tactics.trefl ());
  call rng history width (returning width observe) test;
  D.expect_ext (rng history width)
    (fun value -> D.expect (run (returning width observe value) rng
      (L.append history [{RT.width=width; RT.value=value}])) test)
    (fun value -> test (observe value))

private let rec witness (#a:Type0) (p:code a)
  : Ghost (RT.trace & a)
      (requires sequential p)
      (ensures (fun (events,result) -> executes p events result))
      (decreases p)
  =
  match p with
  | O.Ret value -> [],value
  | O.Call width cont ->
    let events,result = witness (cont None) in
    {RT.width=width; RT.value=None}::events,result
  | _ -> false_elim ()

let corresponds (#a #b #v:Type0) (actual:code a) (specification:code b)
  (left:a -> Tot v) (right:b -> Tot v) : prop =
  forall events result. executes actual events result ==>
    exists expected. executes specification events expected /\ left result == right expected

let rec transfer_observations (#a #b #v:Type0) (actual:code a) (specification:code b)
  (left:a -> Tot v) (right:b -> Tot v) (rng:Random.source) (history:RT.trace) (test:v -> Tot real)
  : Lemma
      (requires sequential actual /\ sequential specification /\ corresponds actual specification left right)
      (ensures D.expect (run actual rng history) (fun value -> test (left value)) ==
        D.expect (run specification rng history) (fun value -> test (right value)))
      (decreases actual)
  =
  match actual, specification with
  | O.Ret value, O.Ret expected ->
    assert (executes actual [] value);
    assert (left value == right expected)
  | O.Ret value, O.Call _ _ ->
    assert (executes actual [] value);
    let expected = FStar.IndefiniteDescription.indefinite_description_ghost b
      (fun expected -> executes specification [] expected /\ left value == right expected) in
    false_elim ()
  | O.Call width cont, O.Ret _ ->
    let events,result = witness actual in
    assert (Cons? events);
    let expected = FStar.IndefiniteDescription.indefinite_description_ghost b
      (fun expected -> executes specification events expected /\ left result == right expected) in
    false_elim ()
  | O.Call width cont, O.Call expected next ->
    let events,result = witness actual in
    assert (Cons? events);
    let expected_result = FStar.IndefiniteDescription.indefinite_description_ghost b
      (fun expected -> executes specification events expected /\ left result == right expected) in
    assert (width == expected);
    let one (value:response width)
      : Lemma (
          D.expect (run (cont value) rng (L.append history [{RT.width=width; RT.value=value}]))
            (fun result -> test (left result)) ==
          D.expect (run (next value) rng (L.append history [{RT.width=width; RT.value=value}]))
            (fun result -> test (right result))) =
      let trace_law (tail:RT.trace) (result:a)
        : Lemma (executes (cont value) tail result ==>
            exists expected. executes (next value) tail expected /\ left result == right expected) =
        FStar.Classical.impl_intro (fun _ ->
          assert (executes actual ({RT.width=width; RT.value=value}::tail) result);
          let expected = FStar.IndefiniteDescription.indefinite_description_ghost b
            (fun expected -> executes specification ({RT.width=width; RT.value=value}::tail) expected /\
              left result == right expected) in
          FStar.Classical.exists_intro
            (fun expected -> executes (next value) tail expected /\ left result == right expected)
            expected) in
      FStar.Classical.forall_intro (fun tail -> FStar.Classical.forall_intro (trace_law tail));
      transfer_observations (cont value) (next value) left right rng
        (L.append history [{RT.width=width; RT.value=value}]) test in
    FStar.Classical.forall_intro one;
    call rng history width cont (fun value -> test (left value));
    call rng history width next (fun value -> test (right value));
    D.expect_ext (rng history width)
      (fun value -> D.expect (run (cont value) rng (L.append history [{RT.width=width; RT.value=value}]))
        (fun result -> test (left result)))
      (fun value -> D.expect (run (next value) rng (L.append history [{RT.width=width; RT.value=value}]))
        (fun result -> test (right result)))
  | _, _ -> false_elim ()

let transfer (#a #b:Type0) (actual:code a) (specification:code b)
  (observe:a -> Tot b) (rng:Random.source) (history:RT.trace) (test:b -> Tot real)
  : Lemma
      (requires sequential actual /\ sequential specification /\ sound actual specification observe)
      (ensures D.expect (run actual rng history) (fun value -> test (observe value)) ==
        D.expect (run specification rng history) test)
  =
  let identity (value:b) = value in
  let one (events:RT.trace) (result:a)
    : Lemma (executes actual events result ==>
        exists expected. executes specification events expected /\ observe result == identity expected) =
    FStar.Classical.impl_intro (fun _ ->
      FStar.Classical.exists_intro
        (fun expected -> executes specification events expected /\ observe result == identity expected)
        (observe result)) in
  FStar.Classical.forall_intro (fun events -> FStar.Classical.forall_intro (one events));
  transfer_observations actual specification observe identity rng history test;
  D.expect_ext (run specification rng history) (fun result -> test (identity result)) test
