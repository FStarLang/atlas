module Atlas.KeySchedule.HybridCodec

(* The byte-level codec of X25519MLKEM768 shares and exponents, as an
   instance of the generic [TLS.HybridSODHRecord.codec].

   Shares and exponents are [DH.encode_bytes] encodings, read exactly as
   [DH.record] reads them:
   - an initiator is a 1216-byte share passing [DH.initiator_ok]
     (ek 1184 || normalised X25519 public 32);
   - a responder is a 2336-byte share passing [DH.responder_ok]
     (initiator 1216 || ct 1088 || normalised X25519 public 32);
   - an initiator exponent is 96 bytes (d||z 64 || X25519 scalar 32), a
     responder exponent 64 bytes (m 32 || X25519 scalar 32).
   The generic codec is total on nat, so out-of-range arguments are encoded
   by the injective [JunkCodec.junk], whose values are at least 3000 bytes
   wide and therefore never shares or exponents of [DH.record]; Core games
   on [DH.record] never see them ([TLS.HybridTransfer.filter]). *)

module B = TLS13.Bytes
module L = FStar.List.Tot
module F = Atlas.KeySchedule.Finite
module E = Atlas.KeySchedule.Encoding
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module MDH = Atlas.KeySchedule.MultiDH
module J = Atlas.KeySchedule.JunkCodec
module R = TLS.HybridSODHRecord

#set-options "--fuel 0 --ifuel 1 --z3rlimit 10"

let enc (b:B.bytes) : nat = DH.encode_bytes b
let dec (n:nat) (x:nat) : B.bytes_of_len n = DH.decode_n n x
let width (x:nat) : nat = DH.width x

(* ---------------------------------------------------------------------- *)
(* Byte facts.                                                              *)

let enc_dec (n:nat) (x:nat)
  : Lemma (requires width x == n) (ensures enc (dec n x) == x)
  = E.bytes_roundtrip (F.decode x); J.encode_decode x

let roundtrip (b:B.bytes)
  : Lemma (width (enc b) == B.length b /\ dec (B.length b) (enc b) == b)
  = MDH.encode_roundtrip b

let junk_wide (t:TLS.Types.byte) (a b:nat)
  : Lemma (width (J.junk t a b) >= 3000)
  = J.junk_width t a b

let unjunk_wide (x:nat)
  : Lemma (requires Some? (J.unjunk x)) (ensures width x >= 3000)
  = J.junk_unjunk x;
    let Some (t, a, b) = J.unjunk x in junk_wide t a b

#push-options "--fuel 2"
let rec split_append (#a:Type) (n:nat) (l:list a)
  : Lemma (requires n <= L.length l)
      (ensures L.length (fst (L.splitAt n l)) == n /\
        L.length (snd (L.splitAt n l)) == L.length l - n /\
        L.append (fst (L.splitAt n l)) (snd (L.splitAt n l)) == l)
      (decreases n)
  = if n = 0 then () else match l with _::r -> split_append (n-1) r
#pop-options

#push-options "--fuel 1"
let reassemble (y:nat)
  : Lemma (requires width y == 2336)
      (ensures DH.response_encode (dec 1216 (DH.initiator_of y)) (DH.responder_part y) == y)
  = let l = F.decode y in
    split_append 1216 l;
    let l1 = fst (L.splitAt 1216 l) in
    let l2 = snd (L.splitAt 1216 l) in
    F.roundtrip l1;
    E.bytes_roundtrip l1; E.bytes_roundtrip l2;
    J.encode_decode y
#pop-options

(* ---------------------------------------------------------------------- *)
(* The codec.                                                               *)

let ok_cpub (f:X.functions) (p:nat) : bool = width p = 32 && DH.normalized f (dec 32 p)
let valid_init (f:X.functions) (ek cpub:nat) : bool = width ek = 1184 && ok_cpub f cpub
let valid_resp (f:X.functions) (x ct cpub:nat) : bool =
  DH.initiator_ok f x && width ct = 1088 && ok_cpub f cpub

let tag_init : TLS.Types.byte = 1
let tag_resp : TLS.Types.byte = 2
let tag_iseed : TLS.Types.byte = 3
let tag_rseed : TLS.Types.byte = 4
let tag_pair : TLS.Types.byte = 5

let pair (a b:nat) : nat = J.junk tag_pair a b

let init_share (f:X.functions) (ek cpub:nat) : nat =
  if valid_init f ek cpub then enc (Seq.append (dec 1184 ek) (dec 32 cpub))
  else J.junk tag_init ek cpub

let resp_bytes (ct cpub:nat) : B.bytes_of_len 1120 = Seq.append (dec 1088 ct) (dec 32 cpub)

let resp_share (f:X.functions) (x ct cpub:nat) : nat =
  if valid_resp f x ct cpub then DH.response_encode (dec 1216 x) (resp_bytes ct cpub)
  else J.junk tag_resp x (pair ct cpub)

let junk_role (f:X.functions) (x:nat) : R.role =
  match J.unjunk x with
  | Some (t, a, b) ->
    if t = tag_init then (if valid_init f a b then R.Other else R.Init)
    else if t = tag_resp then
      (match J.unjunk b with
       | Some (t', ct, cpub) ->
         if t' = tag_pair && not (valid_resp f a ct cpub) then R.Resp else R.Other
       | None -> R.Other)
    else R.Other
  | None -> R.Other

let role (f:X.functions) (x:nat) : R.role =
  if DH.initiator_ok f x then R.Init
  else if DH.responder_ok f x then R.Resp
  else junk_role f x

let fst3 (x:nat) : nat = match J.unjunk x with Some (_, a, _) -> a | None -> 0
let thd3 (x:nat) : nat = match J.unjunk x with Some (_, _, b) -> b | None -> 0

let init_ek (f:X.functions) (x:nat) : nat =
  if DH.initiator_ok f x then enc (Seq.slice (dec 1216 x) 0 1184) else fst3 x
let init_cpub (f:X.functions) (x:nat) : nat =
  if DH.initiator_ok f x then enc (DH.client_x_part (dec 1216 x)) else thd3 x
let resp_init (f:X.functions) (y:nat) : nat =
  if DH.responder_ok f y then DH.initiator_of y else fst3 y
let resp_ct (f:X.functions) (y:nat) : nat =
  if DH.responder_ok f y then enc (Seq.slice (DH.responder_part y) 0 1088) else fst3 (thd3 y)
let resp_cpub (f:X.functions) (y:nat) : nat =
  if DH.responder_ok f y then enc (DH.server_x_part (DH.responder_part y)) else thd3 (thd3 y)

let init_seed (k s:nat) : nat =
  if width k = 64 && width s = 32 then enc (Seq.append (dec 64 k) (dec 32 s))
  else J.junk tag_iseed k s
let resp_seed (c s:nat) : nat =
  if width c = 32 && width s = 32 then enc (Seq.append (dec 32 c) (dec 32 s))
  else J.junk tag_rseed c s

let kind (e:nat) : R.seed_kind =
  if width e = 96 then R.InitSeed
  else if width e = 64 then R.RespSeed
  else match J.unjunk e with
    | Some (t, _, _) -> if t = tag_iseed then R.InitSeed else if t = tag_rseed then R.RespSeed else R.OtherSeed
    | None -> R.OtherSeed

let init_kseed (e:nat) : nat = if width e = 96 then enc (Seq.slice (dec 96 e) 0 64) else fst3 e
let init_cseed (e:nat) : nat = if width e = 96 then enc (Seq.slice (dec 96 e) 64 96) else thd3 e
let resp_coins (e:nat) : nat = if width e = 64 then enc (Seq.slice (dec 64 e) 0 32) else fst3 e
let resp_cseed (e:nat) : nat = if width e = 64 then enc (Seq.slice (dec 64 e) 32 64) else thd3 e

let codec (f:X.functions) : R.codec = {
  R.init_group = DH.hybrid_client_group;
  R.base = DH.hybrid_base;
  R.role = role f;
  R.init_share = init_share f;
  R.init_ek = init_ek f;
  R.init_cpub = init_cpub f;
  R.resp_share = resp_share f;
  R.resp_init = resp_init f;
  R.resp_ct = resp_ct f;
  R.resp_cpub = resp_cpub f;
  R.kind = kind;
  R.init_seed = init_seed;
  R.init_kseed = init_kseed;
  R.init_cseed = init_cseed;
  R.resp_seed = resp_seed;
  R.resp_coins = resp_coins;
  R.resp_cseed = resp_cseed
}

(* ---------------------------------------------------------------------- *)
(* The laws.                                                                *)

let slice_append (#n #m:nat) (a:B.bytes_of_len n) (b:B.bytes_of_len m)
  : Lemma (Seq.slice (Seq.append a b) 0 n == a /\ Seq.slice (Seq.append a b) n (n+m) == b)
  = assert (Seq.equal (Seq.slice (Seq.append a b) 0 n) a);
    assert (Seq.equal (Seq.slice (Seq.append a b) n (n+m)) b)

let append_slices (#n:nat) (s:B.bytes_of_len n) (i:nat{i <= n})
  : Lemma (Seq.append (Seq.slice s 0 i) (Seq.slice s i n) == s)
  = assert (Seq.equal (Seq.append (Seq.slice s 0 i) (Seq.slice s i n)) s)

let not_ok_wide (f:X.functions) (x:nat)
  : Lemma (requires width x >= 3000)
      (ensures not (DH.initiator_ok f x) /\ not (DH.responder_ok f x) /\ width x <> 32 /\
        width x <> 96 /\ width x <> 64)
  = ()

#push-options "--z3rlimit 20"
let init_law (f:X.functions) (ek cpub:nat)
  : Lemma (role f (init_share f ek cpub) == R.Init /\
      init_ek f (init_share f ek cpub) == ek /\ init_cpub f (init_share f ek cpub) == cpub)
  = if valid_init f ek cpub then begin
      let b : B.bytes_of_len 1216 = Seq.append (dec 1184 ek) (dec 32 cpub) in
      roundtrip b;
      slice_append (dec 1184 ek) (dec 32 cpub);
      enc_dec 1184 ek; enc_dec 32 cpub
    end else begin
      junk_wide tag_init ek cpub;
      not_ok_wide f (J.junk tag_init ek cpub);
      J.unjunk_junk tag_init ek cpub
    end
#pop-options

let init_inverse (f:X.functions) (x:nat)
  : Lemma (requires role f x == R.Init) (ensures x == init_share f (init_ek f x) (init_cpub f x))
  = if DH.initiator_ok f x then begin
      let b = dec 1216 x in
      roundtrip (Seq.slice b 0 1184);
      roundtrip (DH.client_x_part b);
      append_slices b 1184;
      enc_dec 1216 x
    end else begin
      assert (not (DH.responder_ok f x));
      J.junk_unjunk x;
      unjunk_wide x
    end

let resp_valid (f:X.functions) (x ct cpub:nat)
  : Lemma (requires valid_resp f x ct cpub)
      (ensures (let y = resp_share f x ct cpub in
        DH.responder_ok f y /\ not (DH.initiator_ok f y) /\
        DH.initiator_of y == x /\ DH.responder_part y == resp_bytes ct cpub))
  = MDH.response_roundtrip (dec 1216 x) (resp_bytes ct cpub);
    enc_dec 1216 x;
    slice_append (dec 1088 ct) (dec 32 cpub)

#push-options "--z3rlimit 20"
let resp_law (f:X.functions) (x ct cpub:nat)
  : Lemma (role f (resp_share f x ct cpub) == R.Resp /\ resp_init f (resp_share f x ct cpub) == x /\
      resp_ct f (resp_share f x ct cpub) == ct /\ resp_cpub f (resp_share f x ct cpub) == cpub)
  = if valid_resp f x ct cpub then begin
      resp_valid f x ct cpub;
      slice_append (dec 1088 ct) (dec 32 cpub);
      enc_dec 1088 ct; enc_dec 32 cpub
    end else begin
      junk_wide tag_resp x (pair ct cpub);
      not_ok_wide f (J.junk tag_resp x (pair ct cpub));
      J.unjunk_junk tag_resp x (pair ct cpub);
      J.unjunk_junk tag_pair ct cpub
    end
#pop-options

#push-options "--z3rlimit 20"
let resp_inverse (f:X.functions) (y:nat)
  : Lemma (requires role f y == R.Resp)
      (ensures y == resp_share f (resp_init f y) (resp_ct f y) (resp_cpub f y))
  = if DH.responder_ok f y then begin
      let rp = DH.responder_part y in
      roundtrip (Seq.slice rp 0 1088);
      roundtrip (DH.server_x_part rp);
      append_slices rp 1088;
      assert (resp_bytes (resp_ct f y) (resp_cpub f y) == rp);
      reassemble y
    end else begin
      J.junk_unjunk y;
      unjunk_wide y;
      let Some (_, _, b) = J.unjunk y in
      J.junk_unjunk b
    end
#pop-options

let seed_law (k s:nat)
  : Lemma (kind (init_seed k s) == R.InitSeed /\ init_kseed (init_seed k s) == k /\
      init_cseed (init_seed k s) == s /\
      kind (resp_seed k s) == R.RespSeed /\ resp_coins (resp_seed k s) == k /\
      resp_cseed (resp_seed k s) == s)
  = (if width k = 64 && width s = 32 then begin
      roundtrip (Seq.append (dec 64 k) (dec 32 s));
      slice_append (dec 64 k) (dec 32 s);
      enc_dec 64 k; enc_dec 32 s
    end else begin
      junk_wide tag_iseed k s; J.unjunk_junk tag_iseed k s
    end);
    (if width k = 32 && width s = 32 then begin
      roundtrip (Seq.append (dec 32 k) (dec 32 s));
      slice_append (dec 32 k) (dec 32 s);
      enc_dec 32 k; enc_dec 32 s
    end else begin
      junk_wide tag_rseed k s; J.unjunk_junk tag_rseed k s
    end)

let role_zero (f:X.functions) : Lemma (role f 0 == R.Other) =
  assert_norm (F.decode 0 == []);
  assert_norm (J.unjunk 0 == None);
  assert_norm (width 0 == 0)

let laws (f:X.functions) : Lemma (R.codec_laws (codec f)) =
  role_zero f;
  FStar.Classical.forall_intro_2 (init_law f);
  FStar.Classical.forall_intro_3 (resp_law f);
  FStar.Classical.forall_intro (FStar.Classical.move_requires (init_inverse f));
  FStar.Classical.forall_intro (FStar.Classical.move_requires (resp_inverse f));
  FStar.Classical.forall_intro_2 seed_law
