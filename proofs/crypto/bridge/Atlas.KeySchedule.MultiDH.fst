module Atlas.KeySchedule.MultiDH

module B = TLS13.Bytes
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module DH = Atlas.KeySchedule.DH
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let rec split_append (#a:Type) (xs ys:list a)
  : Lemma (L.splitAt (L.length xs) (L.append xs ys) == (xs, ys)) =
  match xs with
  | [] -> ()
  | _::rest -> split_append rest ys

let encode_roundtrip bytes =
  F.roundtrip (E.from_bytes bytes);
  E.bytes_inverse bytes

let response_roundtrip client server =
  let a = E.from_bytes client in
  let b = E.from_bytes server in
  F.roundtrip (L.append a b);
  L.append_length a b;
  split_append a b;
  E.bytes_inverse server

let x25519_unchanged f k pq public seed peer = ()

let client_generate f k pq sk =
  encode_roundtrip sk;
  encode_roundtrip (k.client_public sk)

let server_generate f k pq sk client =
  encode_roundtrip sk;
  encode_roundtrip client;
  match k.respond sk client with
  | Some server -> response_roundtrip client server
  | None -> ()

let client_combine f k pq sk client server =
  encode_roundtrip sk;
  response_roundtrip client server

let server_combine f k pq sk client =
  encode_roundtrip sk;
  encode_roundtrip client

let honest_agreement f k pq client server =
  K.agrees k client server;
  let share = k.client_public client in
  server_combine f k pq server share;
  match k.respond server share with
  | Some response -> client_combine f k pq client share response
  | None -> ()

let pair_trusted f k pq sk client server =
  encode_roundtrip client;
  response_roundtrip client server

let same_role_untrusted pq x y = ()

let mismatched_constant f k pq seed peer = ()
