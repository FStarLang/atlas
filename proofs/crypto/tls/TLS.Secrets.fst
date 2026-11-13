module TLS.Secrets

open FStar.Real
open TLS.Types
module D = SSProve.Distribution
module W = SSProve.Word
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type secret = list bool

let width (a:hash_algorithm) : pos =
  match a with | SHA256 -> 256 | SHA384 -> 384 | SHA512 -> 512

let width_injective (a b:hash_algorithm)
  : Lemma (width a == width b ==> a == b)
  = ()

let uniform (n:nat) : D.dist secret =
  D.map #(W.word n) #secret (fun x -> x) (W.uniform n)

let uniform_length (n:nat)
  : Lemma (D.supported (uniform n) (fun x -> L.length x == n))
  = D.supported_all (W.uniform n)
      (fun x -> D.supported (D.Return #secret x) (fun y -> L.length y == n));
    D.supported_bind (W.uniform n) (fun x -> D.Return #secret x)
      (fun x -> L.length x == n)

let uniform_mass (n:nat) : Lemma (D.mass (uniform n) == 1.0R) =
  W.uniform_mass n;
  D.expect_map (W.uniform n) (fun x -> x <: secret) (fun _ -> 1.0R)

let rec zeros (n:nat) : Tot (W.word n) (decreases n) =
  if n = 0 then [] else false::zeros (n-1)
