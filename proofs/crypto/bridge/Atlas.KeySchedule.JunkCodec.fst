module Atlas.KeySchedule.JunkCodec

(* An injective, invertible encoding of (tag, a, b) triples into naturals
   whose byte decodings are at least [pad_len] long, hence disjoint from
   every share or exponent width used by the deployment (at most 2336
   bytes).  Used only to make the generic hybrid codec total on values that
   no honest party produces. *)

module L = FStar.List.Tot
module F = Atlas.KeySchedule.Finite
open TLS.Types

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let rec encode_decode (x:nat) : Lemma (ensures F.encode (F.decode x) == x) (decreases x) =
  if x = 0 then () else encode_decode ((x-1)/256)

let pad_len : nat = 3000

let rec pad (n:nat) : Tot bytes (decreases n) = if n = 0 then [] else 0 :: pad (n-1)

let rec strip (n:nat) (l:bytes) : Tot (option bytes) (decreases n) =
  if n = 0 then Some l else match l with 0::r -> strip (n-1) r | _ -> None

let rec esc (a:bytes) : Tot bytes (decreases a) =
  match a with [] -> [0] | x::r -> 1::x::esc r

let rec unesc (l:bytes) : Tot (option (bytes & bytes)) (decreases l) =
  match l with
  | 0::rest -> Some ([], rest)
  | 1::x::rest -> (match unesc rest with Some (a, b) -> Some (x::a, b) | None -> None)
  | _ -> None

let rec strip_pad (n:nat) (l:bytes)
  : Lemma (ensures strip n (L.append (pad n) l) == Some l) (decreases n) =
  if n = 0 then () else strip_pad (n-1) l

let rec strip_inv (n:nat) (l r:bytes)
  : Lemma (requires strip n l == Some r) (ensures l == L.append (pad n) r) (decreases n) =
  if n = 0 then () else match l with 0::t -> strip_inv (n-1) t r

let rec pad_length (n:nat) : Lemma (ensures L.length (pad n) == n) (decreases n) =
  if n = 0 then () else pad_length (n-1)

let rec unesc_esc (a b:bytes)
  : Lemma (ensures unesc (L.append (esc a) b) == Some (a, b)) (decreases a) =
  match a with [] -> () | _::r -> unesc_esc r b

let rec unesc_inv (l a b:bytes)
  : Lemma (requires unesc l == Some (a, b)) (ensures l == L.append (esc a) b) (decreases l) =
  match l with
  | 0::rest -> ()
  | 1::x::rest -> (match unesc rest with Some (a', b') -> unesc_inv rest a' b')

let body (t:byte) (a b:nat) : bytes = t :: L.append (esc (F.decode a)) (F.decode b)

let junk (t:byte) (a b:nat) : nat = F.encode (L.append (pad pad_len) (body t a b))

let unjunk (x:nat) : option (byte & nat & nat) =
  match strip pad_len (F.decode x) with
  | Some (t::rest) ->
    (match unesc rest with Some (la, lb) -> Some (t, F.encode la, F.encode lb) | None -> None)
  | _ -> None

let unjunk_junk (t:byte) (a b:nat)
  : Lemma (unjunk (junk t a b) == Some (t, a, b)) =
  F.roundtrip (L.append (pad pad_len) (body t a b));
  strip_pad pad_len (body t a b);
  unesc_esc (F.decode a) (F.decode b);
  encode_decode a; encode_decode b

let junk_unjunk (x:nat)
  : Lemma (match unjunk x with Some (t, a, b) -> x == junk t a b | None -> True) =
  match strip pad_len (F.decode x) with
  | Some (t::rest) ->
    (match unesc rest with
     | Some (la, lb) ->
       strip_inv pad_len (F.decode x) (t::rest);
       unesc_inv rest la lb;
       F.roundtrip la; F.roundtrip lb;
       encode_decode x
     | None -> ())
  | _ -> ()

let junk_width (t:byte) (a b:nat)
  : Lemma (L.length (F.decode (junk t a b)) >= pad_len) =
  F.roundtrip (L.append (pad pad_len) (body t a b));
  pad_length pad_len;
  L.append_length (pad pad_len) (body t a b)
