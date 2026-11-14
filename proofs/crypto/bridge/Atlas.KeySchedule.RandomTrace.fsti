module Atlas.KeySchedule.RandomTrace

open FStar.Real

module B = TLS13.Bytes
module L = FStar.List.Tot
module D = SSProve.Distribution
module R = Atlas.KeySchedule.Entropy
module T = TLS13.Crypto.RandomTrace

type trace = T.trace

type failure_policy = list (nat & bool) -> nat -> D.weight

type source = trace -> width:nat -> D.dist (option (B.bytes_of_len width))

let ideal_source (policy:failure_policy) : source =
  fun history width -> R.attempt width (policy (T.public_history history) width)

// An external conditional sampling law, not a consequence of the buffer contract.
let per_call (rng:source) (policy:failure_policy) : prop =
  forall (history:trace) (width:nat).
    D.equivalent (rng history width) (ideal_source policy history width)

let source_step (rng:source) (history:trace) (width:nat) : D.dist trace =
  D.map (fun value -> L.append history [{T.width=width;T.value=value}])
    (rng history width)

let step (policy:failure_policy) (history:trace) (width:nat) : D.dist trace =
  source_step (ideal_source policy) history width

val step_normalized (policy:failure_policy) (history:trace) (width:nat)
  : Lemma (D.mass (step policy history width) == 1.0R)

val step_refines (rng:source) (policy:failure_policy) (history:trace) (width:nat)
  : Lemma
      (requires per_call rng policy)
      (ensures D.equivalent (source_step rng history width) (step policy history width))

type control = trace -> option nat

let rec run (fuel:nat) (rng:source) (next:control) (history:trace)
  : Tot (D.dist trace) (decreases fuel) =
  if fuel = 0 then D.Return history
  else match next history with
    | None -> D.Return history
    | Some width ->
      D.bind (source_step rng history width) (run (fuel-1) rng next)

val run_refines (fuel:nat) (rng:source) (policy:failure_policy)
  (next:control) (history:trace)
  : Lemma
      (requires per_call rng policy)
      (ensures D.equivalent
        (run fuel rng next history)
        (run fuel (ideal_source policy) next history))

val run_normalized (fuel:nat) (rng:source) (policy:failure_policy)
  (next:control) (history:trace)
  : Lemma
      (requires per_call rng policy)
      (ensures D.mass (run fuel rng next history) == 1.0R)
