module Atlas.KeySchedule.ActiveProtectedOpening

module Rd = Atlas.KeySchedule.ActiveClientRecord
module Fin = Atlas.KeySchedule.Finite
module X = Atlas.KeySchedule.Encoding
module In = Atlas.KeySchedule.ActiveClientIngress
module R = TLS13.Record.Spec
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module L = FStar.List.Tot
module Seq = FStar.Seq

let direction (alg:C.aead_alg) (seq:nat) (key iv:B.bytes) : R.direction_state =
  {R.epoch=R.Handshake;alg;key=Some key;static_iv=Some iv;seq}

let bounded (r:R.direction_state) =
  r.epoch = R.Handshake &&
  (match r.key,r.static_iv with | Some k,Some iv -> B.length k <= 32 && B.length iv <= 12 | _ -> false)

type family = r:R.direction_state{bounded r} -> Tot (f:Rd.opener{Rd.opens In.capacity r f})
type row = TLS.Types.bytes -> TLS.Types.bytes -> Rd.opener

private let modulus = 18446744073709551616

private let octet (n:nat) (d m:pos{d * (256*m) == modulus}) :
  Lemma (C.nonce_byte (n % modulus) d == C.nonce_byte n d) =
  FStar.Math.Lemmas.modulo_division_lemma n d (256*m);
  FStar.Math.Lemmas.modulo_modulo_lemma (n/d) 256 m

private let nonce (iv:B.bytes) (n:nat) :
  Lemma (C.tls13_record_nonce iv (n % modulus) == C.tls13_record_nonce iv n) =
  octet n 72057594037927936 1; octet n 281474976710656 256;
  octet n 1099511627776 65536; octet n 4294967296 16777216;
  octet n 16777216 4294967296; octet n 65536 1099511627776;
  octet n 256 281474976710656; octet n 1 72057594037927936;
  reveal_opaque (`%C.tls13_record_nonce) C.tls13_record_nonce

module DW = TLS13.Impl.Parser.DecoderWF
module Wire = TLS13.Wire.Spec

// Only the decoded plaintext is tabulated. The caller keeps its full sequence
// counter for state transitions and the native overflow/refusal checks.
private let decode_index (r:R.direction_state{bounded r}) (input:B.bytes) :
  Lemma (Rd.opening {r with R.seq=r.seq % modulus} input == Rd.opening r input) =
  let v = {r with R.seq=r.seq % modulus} in let Some iv = r.static_iv in nonce iv r.seq;
  let opened (aad ct:B.bytes) : Lemma (DW.opened_plaintext v aad ct == DW.opened_plaintext r aad ct) =
    let Some key = r.key in if B.length ct >= 16 then
      match C.aead_open r.alg key (C.tls13_record_nonce iv r.seq) aad ct with | Some _ | None -> () in
  let protected (wire:B.bytes) : Lemma (DW.protected_plaintext v wire == DW.protected_plaintext r wire) =
    match Wire.parse_record wire with | Some (_,ct,_) -> opened (TLS13.Impl.Client.Types.record_header_aad wire) ct | None -> () in
  (match Wire.parse_record_wire input with | Some (_,_,n) -> if n <= B.length input then protected (Seq.slice input 0 n) | None -> ());
  assert (DW.buffered_plaintext v input == DW.buffered_plaintext r input)

private let entries (alg:C.aead_alg) (seq:nat) : GTot (t:row{
  forall k iv x. L.length k <= 32 /\ L.length iv <= 12 /\ L.length x <= In.capacity ==>
    t k iv x == Rd.opening (direction alg seq (X.to_bytes k) (X.to_bytes iv)) (X.to_bytes x)}) =
  Fin.tabulate3 32 12 In.capacity (fun k iv x ->
    Rd.opening (direction alg seq (X.to_bytes k) (X.to_bytes iv)) (X.to_bytes x)) None

private let algorithm (alg:C.aead_alg) :
  GTot (f:(r:R.direction_state{bounded r /\ r.alg == alg} -> Tot (op:Rd.opener{Rd.opens In.capacity r op}))) =
  let count = modulus in
  let build (i:nat{i < count}) : GTot row = entries alg i in
  let table = Seq.init_ghost count build in
  fun r ->
    let Some k = r.key in let Some iv = r.static_iv in
    X.bytes_inverse k; X.bytes_inverse iv;
    let idx = r.seq % count in Seq.init_ghost_index_ count build idx;
    let t:row = Seq.index table idx in
    let op = t (X.from_bytes k) (X.from_bytes iv) in
    let exact (x:TLS.Types.bytes) : Lemma (L.length x <= In.capacity ==> op x == Rd.opening r (X.to_bytes x)) =
      assert ({r with R.seq=idx} == direction alg idx k iv);
      decode_index r (X.to_bytes x) in
    FStar.Classical.forall_intro exact; op

let concrete () : GTot family =
  let aes = algorithm C.AEAD_AES128_GCM in let cha = algorithm C.AEAD_CHACHA20_POLY1305 in
  fun r -> match r.alg with | C.AEAD_AES128_GCM -> aes r | C.AEAD_CHACHA20_POLY1305 -> cha r
