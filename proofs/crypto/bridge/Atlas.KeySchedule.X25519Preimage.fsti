module Atlas.KeySchedule.X25519Preimage

open FStar.Real
module D = SSProve.Distribution
module X = Atlas.KeySchedule.X25519
module Prior = Atlas.KeySchedule.ActiveSharedPreplay
module E = Atlas.KeySchedule.Entropy
module C = TLS13.Crypto.Spec

// A fixed X25519 public key has at most 64 preimages among 32-byte seeds:
// two clamped scalars (+-k mod q) and 32 seeds per clamped scalar.
val point (f:X.functions{X.realizes f}) (x:nat) : Lemma
  (D.probability #C.x25519_private (E.sample 32) (Prior.point (Prior.public f) x)
    <=. 64.0R *. SSProve.Word.point_mass 256)

val charge (f:X.functions{X.realizes f}) (xs:list nat) : Lemma
  (Prior.charge #C.x25519_private (E.sample 32) (Prior.public f) xs
    <=. of_int (FStar.List.Tot.length xs) *. (64.0R *. SSProve.Word.point_mass 256))

// The startup share-collision charge (BDEFKK `UNQdh`) is explicit: at most
// 64 * 2^-256 per prior DH share in the Core log.
val startup_risk (f:X.functions{X.realizes f}) (s:TLS.Components.state) : Lemma
  (Atlas.KeySchedule.ActiveSharedRefresh.risk f s <=.
    of_int (FStar.List.Tot.length (Prior.prior s)) *. (64.0R *. SSProve.Word.point_mass 256))
