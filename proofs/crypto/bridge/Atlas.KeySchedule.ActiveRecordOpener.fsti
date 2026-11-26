module Atlas.KeySchedule.ActiveRecordOpener

module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module P = Atlas.KeySchedule.ActiveRecordOpening
module I = Atlas.KeySchedule.ActiveRecordIntegrityGame

type opener (a:C.aead_alg) (key:C.aead_key a) =
  p:P.packet -> Tot (r:option B.bytes{r == I.decrypt a key p})

val concrete (a:C.aead_alg) (key:C.aead_key a) : GTot (opener a key)
