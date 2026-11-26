module Atlas.KeySchedule.ActiveRecordOpener

friend TLS13.Crypto.Spec
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module F = Atlas.KeySchedule.Finite
module E = Atlas.KeySchedule.Encoding
module P = Atlas.KeySchedule.ActiveRecordOpening
module I = Atlas.KeySchedule.ActiveRecordIntegrityGame

let concrete (a:C.aead_alg) (key:C.aead_key a) : GTot (opener a key) =
  let table = F.tabulate3 12 C.aead_max_len (C.aead_max_len + 16)
    (fun n ad ct -> match C.aead_open a key (E.to_bytes n) (E.to_bytes ad) (E.to_bytes ct) with
      | None -> None | Some m -> Some (m <: B.bytes)) None in
  fun p -> if C.aead_open_in_range p.aad p.ciphertext then (
    E.bytes_inverse p.nonce; E.bytes_inverse p.aad; E.bytes_inverse p.ciphertext;
    table (E.from_bytes p.nonce) (E.from_bytes p.aad) (E.from_bytes p.ciphertext))
    else (C.aead_open_eq a key p.nonce p.aad p.ciphertext; None)
