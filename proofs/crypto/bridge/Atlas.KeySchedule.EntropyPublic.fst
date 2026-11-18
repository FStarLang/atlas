module Atlas.KeySchedule.EntropyPublic

open FStar.Real

module B = TLS13.Bytes
module RT = TLS13.Crypto.RandomTrace
module Random = Atlas.KeySchedule.RandomTrace
module Factor = Atlas.KeySchedule.EntropyFactor
module D = SSProve.Distribution
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let mask (n:nat) (ok:bool) (seed:B.bytes_of_len n) : option (B.bytes_of_len n) =
  if ok then Some seed else None

let gate (failure:D.weight) : D.dist bool =
  D.Weighted failure (D.Return false) (D.Return true)

let attempted (n:nat) (failure:D.weight) (seed:B.bytes_of_len n)
  (test:option (B.bytes_of_len n) -> Tot real)
  : Lemma (
      D.expect (Factor.attempted n failure seed) test ==
      D.expect (gate failure) (fun ok -> test (mask n ok seed)))
  = ()

let extension (left right:RT.trace) (n:nat) (ok:bool) (one two:B.bytes_of_len n)
  : Lemma
      (requires RT.public_history left == RT.public_history right)
      (ensures
        RT.public_history (L.append left [{RT.width=n; RT.value=mask n ok one}]) ==
        RT.public_history (L.append right [{RT.width=n; RT.value=mask n ok two}]))
  =
  FStar.List.Tot.Properties.map_append (fun event -> event.RT.width,Some? event.RT.value)
    left [{RT.width=n; RT.value=mask n ok one}];
  FStar.List.Tot.Properties.map_append (fun event -> event.RT.width,Some? event.RT.value)
    right [{RT.width=n; RT.value=mask n ok two}];
  if ok then () else ()

let source (policy:Random.failure_policy) (left right:RT.trace) (width:nat)
  : Lemma
      (requires RT.public_history left == RT.public_history right)
      (ensures Random.ideal_source policy left width == Random.ideal_source policy right width)
  = ()

let append (left right first second:RT.trace)
  : Lemma
      (requires RT.public_history left == RT.public_history right /\
        RT.public_history first == RT.public_history second)
      (ensures RT.public_history (L.append left first) == RT.public_history (L.append right second))
  =
  FStar.List.Tot.Properties.map_append (fun event -> event.RT.width,Some? event.RT.value) left first;
  FStar.List.Tot.Properties.map_append (fun event -> event.RT.width,Some? event.RT.value) right second
