module Atlas.KeySchedule.ActiveRecordNonce

module C = TLS13.Crypto.Spec
module R = TLS13.Record.Spec
module U = FStar.UInt
module U8 = FStar.UInt8
module B = TLS13.Bytes
module M = FStar.Math.Lemmas

type sequence = n:nat{n < 18446744073709551616}
type offset = i:nat{4 <= i /\ i < 12}
private let divisor (i:offset) : pos =
  match i with | 4 -> 72057594037927936 | 5 -> 281474976710656 | 6 -> 1099511627776
    | 7 -> 4294967296 | 8 -> 16777216 | 9 -> 65536 | 10 -> 256 | _ -> 1

private let byte_xor (b:C.aead_nonce) (j:offset) (v:U8.t) : GTot C.aead_nonce =
  C.update_byte b j (U8.logxor (C.byte_at b j) v)

private let digit_at (n:sequence) (i:offset) = C.nonce_byte n (divisor i)
private let rec mix (iv:C.aead_nonce) (n:sequence) (k:nat{k <= 8}) : GTot C.aead_nonce (decreases k) =
  if k = 0 then iv else byte_xor (mix iv n (k-1)) (k+3) (digit_at n (k+3))

private let rec lookup (iv:C.aead_nonce) (n:sequence) (k:nat{k <= 8}) (i:offset) :
  Lemma (C.byte_at (mix iv n k) i == (if i < k+4 then U8.logxor (C.byte_at iv i) (digit_at n i)
    else C.byte_at iv i)) (decreases k) =
  if k > 0 then (
    lookup iv n (k-1) i;
    let b = mix iv n (k-1) in
    assert (mix iv n k == byte_xor b (k+3) (digit_at n (k+3)));
    assert (C.byte_at (byte_xor b (k+3) (digit_at n (k+3))) i ==
      (if i = k+3 then U8.logxor (C.byte_at b i) (digit_at n i) else C.byte_at b i));
    if i = k+3 then assert (C.byte_at b i == C.byte_at iv i)
    else if i < k+3 then (
      assert (i < (k-1)+4);
      assert (C.byte_at b i == U8.logxor (C.byte_at iv i) (digit_at n i));
      assert (C.byte_at (mix iv n k) i == C.byte_at b i))
    else (
      assert (i >= k+4);
      assert (C.byte_at b i == C.byte_at iv i);
      assert (C.byte_at (mix iv n k) i == C.byte_at b i)))

private let octet (iv:C.aead_nonce) (n:sequence) (i:offset) :
  Lemma (C.byte_at (C.tls13_record_nonce iv n) i ==
    U8.logxor (C.byte_at iv i) (C.nonce_byte n (divisor i))) =
  reveal_opaque (`%C.tls13_record_nonce) C.tls13_record_nonce;
  reveal_opaque (`%C.record_nonce_from_bytes) C.record_nonce_from_bytes;
  assert (C.tls13_record_nonce iv n == mix iv n 8) by (
    FStar.Tactics.norm [delta_only [`%mix; `%byte_xor; `%digit_at; `%divisor; `%C.tls13_record_nonce;
      `%C.record_nonce_from_bytes]; iota; zeta; primops]; FStar.Tactics.smt ());
  lookup iv n 8 i

private let cancel (k a b:U8.t{U8.logxor k a == U8.logxor k b}) : Lemma (a == b) =
  U.logxor_associative #8 (U8.v k) (U8.v k) (U8.v a);
  U.logxor_associative #8 (U8.v k) (U8.v k) (U8.v b);
  U.logxor_self #8 (U8.v k);
  U.logxor_commutative #8 0 (U8.v a); U.logxor_lemma_1 #8 (U8.v a);
  U.logxor_commutative #8 0 (U8.v b); U.logxor_lemma_1 #8 (U8.v b);
  U8.v_inj a b

private let digit (iv:C.aead_nonce) (a b:sequence{C.tls13_record_nonce iv a == C.tls13_record_nonce iv b}) (i:offset) :
  Lemma ((a / divisor i) % 256 == (b / divisor i) % 256) =
  octet iv a i; octet iv b i;
  cancel (C.byte_at iv i) (C.nonce_byte a (divisor i)) (C.nonce_byte b (divisor i))

private let recover (a b:nat) (d:pos) :
  Lemma (requires a / (256*d) == b / (256*d) /\ (a/d)%256 == (b/d)%256)
    (ensures a/d == b/d) =
  M.division_multiplication_lemma a d 256; M.division_multiplication_lemma b d 256;
  M.lemma_div_mod (a/d) 256; M.lemma_div_mod (b/d) 256

let injective (iv:C.aead_nonce) (a b:sequence) :
  Lemma (requires C.tls13_record_nonce iv a == C.tls13_record_nonce iv b) (ensures a == b) =
  let one (i:offset) : Lemma (requires a / (256 * divisor i) == b / (256 * divisor i))
    (ensures a / divisor i == b / divisor i) = digit iv a b i; recover a b (divisor i) in
  one 4; one 5; one 6; one 7; one 8; one 9; one 10; one 11

let seal_step (st:R.direction_state{st.epoch == R.Application /\ Some? st.key /\ Some? st.static_iv /\
    B.length (Some?.v st.static_iv) == 12 /\ st.seq < 18446744073709551615})
  (aad:B.bytes) (pt:TLS13.Messages.plaintext) (earlier:sequence{earlier < st.seq}) :
  Lemma (let iv = Some?.v st.static_iv in match R.seal st aad pt with
    | Some (_,next) -> next.seq == st.seq + 1 /\ next.static_iv == st.static_iv /\ next.key == st.key /\
      C.tls13_record_nonce iv earlier <> C.tls13_record_nonce iv st.seq
    | None -> False) =
  let iv = Some?.v st.static_iv in
  if C.tls13_record_nonce iv earlier = C.tls13_record_nonce iv st.seq then injective iv earlier st.seq
