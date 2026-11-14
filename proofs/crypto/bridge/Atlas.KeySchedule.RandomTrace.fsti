module Atlas.KeySchedule.RandomTrace

open FStar.Real

module B = TLS13.Bytes
module L = FStar.List.Tot
module D = SSProve.Distribution
module R = Atlas.KeySchedule.Entropy
module T = TLS13.Crypto.RandomTrace

type trace = T.trace

type failure_policy = list (nat & bool) -> nat -> D.weight

let step (policy:failure_policy) (history:trace) (width:nat) : D.dist trace =
  D.map (fun value -> L.append history [{T.width=width;T.value=value}])
    (R.attempt width (policy (T.public_history history) width))

val step_normalized (policy:failure_policy) (history:trace) (width:nat)
  : Lemma (D.mass (step policy history width) == 1.0R)
