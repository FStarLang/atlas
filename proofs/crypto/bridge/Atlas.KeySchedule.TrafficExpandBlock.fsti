module Atlas.KeySchedule.TrafficExpandBlock

module T = Atlas.KeySchedule.ActiveTrafficFinished
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes

val message (a:C.aead_alg) (l:T.label) : GTot B.bytes
val separated (a:C.aead_alg) : Lemma (B.length (message a T.RecordKey) == 14 /\
  B.length (message a T.RecordIV) == 13 /\ B.length (message a T.Finished) == 19)
val block (a:C.aead_alg) (l:T.label) (s:C.secret) : Lemma
  (T.native a s l == FStar.Seq.slice (C.hmac_sha256 s (message a l)) 0 (T.width a l))
