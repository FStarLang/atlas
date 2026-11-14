module Atlas.KeySchedule.RandomTrace

open FStar.Real

module B = TLS13.Bytes
module L = FStar.List.Tot
module D = SSProve.Distribution
module R = Atlas.KeySchedule.Entropy
module T = TLS13.Crypto.RandomTrace

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let step_normalized policy history width =
  assert (D.expect (step policy history width) (fun _ -> 1.0R) ==
    D.expect
      (D.map #(option (B.bytes_of_len width)) #trace
        (fun value -> L.append history [{T.width=width;T.value=value}])
        (R.attempt width (policy (T.public_history history) width)))
      (fun _ -> 1.0R))
    by (FStar.Tactics.trefl ());
  R.attempt_normalized width (policy (T.public_history history) width);
  D.expect_map #(option (B.bytes_of_len width)) #trace
    (R.attempt width (policy (T.public_history history) width))
    (fun value -> L.append history [{T.width=width;T.value=value}]) (fun _ -> 1.0R)

private let source_step_expect (rng:source) (history:trace) (width:nat)
  (test:trace -> Tot real)
  : Lemma (D.expect (source_step rng history width) test ==
    D.expect (rng history width)
      (fun value -> test (L.append history [{T.width=width;T.value=value}]))) =
  assert (D.expect (source_step rng history width) test ==
    D.expect (D.map #(option (B.bytes_of_len width)) #trace
      (fun value -> L.append history [{T.width=width;T.value=value}])
      (rng history width)) test) by (FStar.Tactics.trefl ());
  D.expect_map #(option (B.bytes_of_len width)) #trace (rng history width)
    (fun value -> L.append history [{T.width=width;T.value=value}]) test

let step_refines rng policy history width =
  assert (D.equivalent (rng history width) (ideal_source policy history width));
  FStar.Classical.forall_intro
    (fun (test:trace -> Tot real) ->
      source_step_expect rng history width test;
      source_step_expect (ideal_source policy) history width test;
      assert (D.expect (source_step rng history width) test ==
        D.expect (step policy history width) test))

private let run_unfold (fuel:nat) (rng:source) (next:control) (history:trace)
  (test:trace -> Tot real)
  : Lemma (D.expect (run fuel rng next history) test ==
    D.expect (if fuel = 0 then D.Return history
     else match next history with
       | None -> D.Return history
       | Some width ->
         D.bind (source_step rng history width) (run (fuel-1) rng next)) test) =
  assert (D.expect (run fuel rng next history) test ==
    D.expect (if fuel = 0 then D.Return history
     else match next history with
       | None -> D.Return history
       | Some width ->
         D.bind (source_step rng history width) (run (fuel-1) rng next)) test)
    by (FStar.Tactics.trefl ())

let rec run_refines fuel rng policy next history =
  if fuel = 0 then ()
  else match next history with
    | None -> ()
    | Some width ->
      step_refines rng policy history width;
      FStar.Classical.forall_intro
        (fun (after:trace) -> run_refines (fuel-1) rng policy next after);
      FStar.Classical.forall_intro
        (fun (test:trace -> Tot real) ->
          run_unfold fuel rng next history test;
          run_unfold fuel (ideal_source policy) next history test;
          D.bind_congr (source_step rng history width) (step policy history width)
            (run (fuel-1) rng next) (run (fuel-1) (ideal_source policy) next) test;
          assert (D.expect (run fuel rng next history) test ==
            D.expect (run fuel (ideal_source policy) next history) test))

let rec ideal_normalized (fuel:nat) (policy:failure_policy)
  (next:control) (history:trace)
  : Lemma (D.mass (run fuel (ideal_source policy) next history) == 1.0R)
    (decreases fuel) =
  run_unfold fuel (ideal_source policy) next history (fun _ -> 1.0R);
  if fuel = 0 then ()
  else match next history with
    | None -> ()
    | Some width ->
      FStar.Classical.forall_intro
        (fun (after:trace) -> ideal_normalized (fuel-1) policy next after);
      D.expect_bind (step policy history width)
        (run (fuel-1) (ideal_source policy) next) (fun _ -> 1.0R);
      D.expect_ext (step policy history width)
        (fun after -> D.mass (run (fuel-1) (ideal_source policy) next after))
        (fun _ -> 1.0R);
      step_normalized policy history width

let run_normalized fuel rng policy next history =
  run_refines fuel rng policy next history;
  ideal_normalized fuel policy next history
