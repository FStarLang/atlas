module Atlas.KeySchedule.Derivations

open TLS.Types
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module K = TLS13.Keys
module P = TLS.Crypto
module S = TLS.Secrets
module W = SSProve.Word
module V = TLS.Provenance
module E = Atlas.KeySchedule.Encoding
module R = Atlas.KeySchedule.Primitives
module N = Atlas.KeySchedule.Constants

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let extract (p:P.primitives) (salt ikm:S.secret) : W.word 256 =
  P.evaluate p (P.ExtractInput SHA256 salt ikm)

let derive (p:P.primitives) (n:N.derived_name) (key:S.secret) (args:bytes) : W.word 256 =
  P.evaluate p (P.ExpandInput SHA256 key (E.from_bytes (N.label n)) (V.context p n SHA256 args))

type material = {
  early:W.word 256;
  early_salt:W.word 256;
  handshake:W.word 256;
  handshake_salt:W.word 256;
  master:W.word 256;
  client_handshake:W.word 256;
  server_handshake:W.word 256;
  client_application:W.word 256;
  server_application:W.word 256
}

let no_psk (p:P.primitives) (shared:W.word 256) (hello finished:bytes) : material =
  let early = extract p [false] (S.zeros 256) in
  let early_salt = derive p ESALT early [] in
  let handshake = extract p early_salt shared in
  let handshake_salt = derive p HSALT handshake [] in
  let master = extract p handshake_salt (S.zeros 256) in
  {
    early; early_salt; handshake; handshake_salt; master;
    client_handshake=derive p CHT handshake hello;
    server_handshake=derive p SHT handshake hello;
    client_application=derive p CAT master finished;
    server_application=derive p SAT master finished
  }

let atlas (shared:C.secret) (hello finished:B.bytes) : GTot material =
  let early = K.early_secret B.empty in
  let handshake = K.handshake_secret early shared in
  let master = K.master_secret handshake in
  {
    early=E.encode early;
    early_salt=E.encode (K.derived_secret early);
    handshake=E.encode handshake;
    handshake_salt=E.encode (K.derived_secret handshake);
    master=E.encode master;
    client_handshake=E.encode (K.client_handshake_traffic_secret handshake (C.sha256 hello));
    server_handshake=E.encode (K.server_handshake_traffic_secret handshake (C.sha256 hello));
    client_application=E.encode (K.client_application_traffic_secret master (C.sha256 finished));
    server_application=E.encode (K.server_application_traffic_secret master (C.sha256 finished))
  }

let early_matches (limit:nat) (p:P.primitives{R.agrees limit p})
  : Lemma (extract p [false] (S.zeros 256) == E.encode (K.early_secret B.empty)) =
  N.zero_encoding 32;
  E.decode_encode K.zero_secret;
  FStar.Seq.lemma_eq_intro (E.to_bytes []) B.empty

let derive_matches (limit:nat) (p:P.primitives{R.agrees limit p}) (n:N.derived_name)
  (key:C.secret) (args:B.bytes{B.length args <= limit})
  : Lemma
      (derive p n (E.encode key) (E.from_bytes args) ==
        E.encode (K.derive_secret key (N.label n) (C.sha256 args))) =
  R.hash_matches limit p args;
  R.expand_matches limit p key (N.label n) (C.sha256 args)

let correspondence (limit:nat) (p:P.primitives{R.agrees limit p})
  (shared:C.secret) (hello:B.bytes{B.length hello <= limit}) (finished:B.bytes{B.length finished <= limit})
  : Lemma
      (no_psk p (E.encode shared) (E.from_bytes hello) (E.from_bytes finished) ==
        atlas shared hello finished) =
  let early = K.early_secret B.empty in
  let handshake = K.handshake_secret early shared in
  let master = K.master_secret handshake in
  early_matches limit p;
  assert (E.from_bytes B.empty == []);
  derive_matches limit p ESALT early B.empty;
  assert (derive p ESALT (E.encode early) [] == E.encode (K.derived_secret early));
  R.extract_matches limit p (K.derived_secret early) shared;
  assert (extract p (E.encode (K.derived_secret early)) (E.encode shared) == E.encode handshake);
  derive_matches limit p HSALT handshake B.empty;
  assert (derive p HSALT (E.encode handshake) [] == E.encode (K.derived_secret handshake));
  N.zero_encoding 32;
  R.extract_matches limit p (K.derived_secret handshake) K.zero_secret;
  assert (extract p (E.encode (K.derived_secret handshake)) (S.zeros 256) == E.encode master);
  derive_matches limit p CHT handshake hello;
  derive_matches limit p SHT handshake hello;
  derive_matches limit p CAT master finished;
  derive_matches limit p SAT master finished;
  assert (no_psk p (E.encode shared) (E.from_bytes hello) (E.from_bytes finished) ==
    atlas shared hello finished) by
    (FStar.Tactics.norm [delta_only [`%no_psk; `%atlas]; iota; zeta];
     FStar.Tactics.smt ())

let decoded_correspondence (limit:nat) (p:P.primitives{R.agrees limit p})
  (shared:C.secret) (hello:B.bytes{B.length hello <= limit}) (finished:B.bytes{B.length finished <= limit})
  (m:material{m == no_psk p (E.encode shared) (E.from_bytes hello) (E.from_bytes finished)})
  : Lemma
      (let early = K.early_secret B.empty in
       let handshake = K.handshake_secret early shared in
       let master = K.master_secret handshake in
       E.decode m.early == early /\
       E.decode m.handshake == handshake /\
       E.decode m.master == master /\
       E.decode m.client_handshake == K.client_handshake_traffic_secret handshake (C.sha256 hello) /\
       E.decode m.server_handshake == K.server_handshake_traffic_secret handshake (C.sha256 hello) /\
       E.decode m.client_application == K.client_application_traffic_secret master (C.sha256 finished) /\
       E.decode m.server_application == K.server_application_traffic_secret master (C.sha256 finished)) =
  correspondence limit p shared hello finished;
  let early = K.early_secret B.empty in
  let handshake = K.handshake_secret early shared in
  let master = K.master_secret handshake in
  E.decode_encode early;
  E.decode_encode handshake;
  E.decode_encode master;
  E.decode_encode (K.client_handshake_traffic_secret handshake (C.sha256 hello));
  E.decode_encode (K.server_handshake_traffic_secret handshake (C.sha256 hello));
  E.decode_encode (K.client_application_traffic_secret master (C.sha256 finished));
  E.decode_encode (K.server_application_traffic_secret master (C.sha256 finished))

let x25519 (p:P.primitives) (sk:C.x25519_private) (peer:C.x25519_public)
  (hello finished:B.bytes) : GTot (option material) =
  match C.x25519_shared sk peer with
  | None -> None
  | Some shared -> Some (no_psk p (E.encode shared) (E.from_bytes hello) (E.from_bytes finished))

let x25519_correspondence (limit:nat) (p:P.primitives{R.agrees limit p})
  (sk:C.x25519_private) (peer:C.x25519_public)
  (hello:B.bytes{B.length hello <= limit}) (finished:B.bytes{B.length finished <= limit})
  : Lemma
      (x25519 p sk peer hello finished ==
        (match C.x25519_shared sk peer with
         | None -> None
         | Some shared -> Some (atlas shared hello finished))) =
  match C.x25519_shared sk peer with
  | None -> ()
  | Some shared -> correspondence limit p shared hello finished
