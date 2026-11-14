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
