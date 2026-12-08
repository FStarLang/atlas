module Atlas.KeySchedule.MultiDH

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module DH = Atlas.KeySchedule.DH
module Cof = Atlas.KeySchedule.X25519Cofactor
module HS = TLS13.Crypto.Hybrid.Spec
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

let honest_normalized f sk = Cof.generated f sk

(* The X25519 halves of honest shares are the honest publics. *)
let client_public_x (f:X.functions) (k:K.functions) (sk:K.client_private)
  : Lemma (requires realized f k)
      (ensures DH.client_x_part (k.client_public sk) == f.public (HS.client_x sk) /\
        normalized f (DH.client_x_part (k.client_public sk))) =
  assert (Seq.equal (DH.client_x_part (k.client_public sk)) (f.public (HS.client_x sk)));
  Cof.generated f (HS.client_x sk)

let server_public_x (f:X.functions) (k:K.functions) (sk:K.server_private) (client:K.client_share)
  : Lemma (requires realized f k)
      (ensures (match k.respond sk client with
        | None -> True
        | Some server -> DH.server_x_part server == f.public (HS.server_x sk) /\
          normalized f (DH.server_x_part server))) =
  match k.respond sk client with
  | None -> ()
  | Some server ->
    assert (Seq.equal (DH.server_x_part server) (f.public (HS.server_x sk)));
    Cof.generated f (HS.server_x sk)

let client_generate f k pq sk =
  encode_roundtrip sk;
  encode_roundtrip (k.client_public sk);
  client_public_x f k sk

let server_generate f k pq sk client =
  encode_roundtrip sk;
  encode_roundtrip client;
  server_public_x f k sk client;
  match k.respond sk client with
  | Some server -> response_roundtrip client server
  | None -> ()

let unnormalized_rejected f k pq public = ()

let client_combine f k pq sk client server =
  encode_roundtrip sk;
  response_roundtrip client server

let server_combine f k pq sk client =
  encode_roundtrip sk;
  encode_roundtrip client

let slice_append_left (a:B.bytes) (b:B.bytes)
  : Lemma (Seq.slice (Seq.append a b) 0 (B.length a) == a)
  = assert (Seq.equal (Seq.slice (Seq.append a b) 0 (B.length a)) a)

let slice_append_right (a:B.bytes) (b:B.bytes)
  : Lemma (Seq.slice (Seq.append a b) (B.length a) (B.length a + B.length b) == b)
  = assert (Seq.equal (Seq.slice (Seq.append a b) (B.length a) (B.length a + B.length b)) b)

let client_halves f k sk server =
  let ct = Seq.slice server 0 1088 in
  let peer : K.server_share = Seq.append ct (DH.dummy f) in
  slice_append_left ct (DH.dummy f);
  slice_append_right ct (DH.dummy f);
  X.accepts f (HS.client_x sk) Cof.seed;
  assert (HS.client_x sk == DH.client_private_x sk);
  let dk = HS.mlkem768_keygen_dk (HS.client_d sk) (HS.client_z sk) in
  let key = HS.mlkem768_decaps dk ct in
  (match f.shared (HS.client_x sk) (DH.dummy f) with
   | Some x -> slice_append_left key x
   | None -> ());
  match k.client_shared sk server with
  | None -> ()
  | Some ss ->
    assert (DH.server_x_part server == HS.share_x25519 server 1088);
    (match f.shared (HS.client_x sk) (DH.server_x_part server) with
     | Some x -> slice_append_left key x; slice_append_right key x
     | None -> ())

let server_halves f k sk client =
  match k.server_shared sk client with
  | None -> ()
  | Some ss ->
    let ek = Seq.slice client 0 1184 in
    let peer : K.client_share = Seq.append ek (DH.dummy f) in
    slice_append_left ek (DH.dummy f);
    slice_append_right ek (DH.dummy f);
    X.accepts f (HS.server_x sk) Cof.seed;
    assert (HS.server_x sk == DH.server_private_x sk);
    assert (DH.client_x_part client == HS.share_x25519 client 1184);
    let key = HS.mlkem768_encaps_ss ek (HS.server_m sk) in
    (match f.shared (HS.server_x sk) (DH.dummy f) with
     | Some x -> slice_append_left key x
     | None -> ());
    (match f.shared (HS.server_x sk) (DH.client_x_part client) with
     | Some x -> slice_append_left key x; slice_append_right key x
     | None -> ())

let honest_agreement f k pq client server =
  K.agrees k client server;
  let share = k.client_public client in
  client_public_x f k client;
  X.accepts f (HS.server_x server) (HS.client_x client);
  assert (DH.client_x_part share == HS.share_x25519 share 1184);
  HS.lemma_x25519mlkem768_agreement client server;
  server_combine f k pq server share;
  server_halves f k server share;
  match k.respond server share with
  | Some response ->
    client_combine f k pq client share response;
    client_halves f k client response
  | None -> ()

let pair_trusted f k pq sk client server =
  encode_roundtrip client;
  response_roundtrip client server

let same_role_untrusted f pq x y = ()

let mismatched_constant f k pq seed peer = ()
