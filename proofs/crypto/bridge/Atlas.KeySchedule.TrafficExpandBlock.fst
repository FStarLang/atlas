module Atlas.KeySchedule.TrafficExpandBlock

friend TLS13.Crypto.Spec
module C = TLS13.Crypto.Spec
module K = TLS13.Keys
module B = TLS13.Bytes
module T = Atlas.KeySchedule.ActiveTrafficFinished
module HK = Spec.HKDF
module H = Spec.HMAC
module SC = Spec.SHA2.Constants
module Sec = TLS13.Crypto.Secret
module Seq = FStar.Seq
open Hacl.Secret.Word.Instances

let name (l:T.label) = match l with | T.RecordKey -> K.label_key | T.RecordIV -> K.label_iv | T.Finished -> K.label_finished

let info (a:C.aead_alg) (l:T.label) : GTot (b:B.bytes{B.length b == 10 + B.length (name l)}) =
  (match l with | T.RecordKey | T.RecordIV | T.Finished -> ());
  C.hkdf_info (name l) B.empty (T.width a l)

let message (a:C.aead_alg) (l:T.label) = B.append (info a l) (Seq.create 1 1uy)

let separated (a:C.aead_alg) : Lemma (B.length (message a T.RecordKey) == 14 /\
    B.length (message a T.RecordIV) == 13 /\ B.length (message a T.Finished) == 19) = ()

private let rounds (n:nat{(n == 12 \/ n == 16 \/ n == 32) /\ n <= 255 * Spec.SHA2.hash_bytes SC.sha2_256})
  : Lemma (HK.nrounds SC.sha2_256 n == 1) =
  C.sha2_facts ();
  if n = 12 then assert_norm (HK.nrounds SC.sha2_256 12 == 1)
  else if n = 16 then assert_norm (HK.nrounds SC.sha2_256 16 == 1)
  else assert_norm (HK.nrounds SC.sha2_256 32 == 1)

private let input (b:B.bytes) : Lemma
  (C.c (B.append b (Seq.create 1 1uy)) == Seq.append (C.c b) (HK.counter 1)) =
  let ctr = HK.counter 1 in let one = Seq.create 1 1uy in
  Sec.declassify_index ctr 0;
  assert (Seq.index (Sec.declassify_seq ctr) 0 == 1uy);
  Seq.lemma_eq_intro (Sec.declassify_seq ctr) one;
  Sec.declassify_classify b;
  Sec.declassify_append (C.c b) ctr;
  Sec.classify_declassify (Seq.append (C.c b) ctr)

let block (a:C.aead_alg) (l:T.label) (s:C.secret) : Lemma
  (T.native a s l == Seq.slice (C.hmac_sha256 s (message a l)) 0 (T.width a l)) =
  C.sha2_facts ();
  let n = T.width a l in let b = info a l in let m = message a l in let k = C.c s in
  let sb = C.c b in let counter = HK.counter 1 in
  (match l with | T.RecordKey | T.RecordIV | T.Finished -> ());
  rounds n;
  input b;
  let digest = H.hmac SC.sha2_256 k (C.c m) in
  Seq.append_empty_l sb;
  assert (HK.expand_t SC.sha2_256 k sb 1 == digest);
  Seq.append_empty_l digest;
  assert (HK.expand_all SC.sha2_256 k sb 1 == digest);
  Sec.declassify_slice digest 0 n;
  C.hkdf_expand_label_eq s (name l) B.empty n;
  C.hmac_sha256_eq s m;
  match l with | T.RecordKey | T.RecordIV | T.Finished -> ()
