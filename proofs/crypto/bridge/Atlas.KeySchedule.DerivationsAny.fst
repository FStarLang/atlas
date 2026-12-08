module Atlas.KeySchedule.DerivationsAny

(* [Derivations.correspondence] for a shared secret of any width up to 64
   bytes (the hybrid X25519MLKEM768 secret K || X), under
   [Primitives.agrees] (whose extract clause covers 512-bit IKM). *)

open TLS.Types
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module K = TLS13.Keys
module P = TLS.Crypto
module S = TLS.Secrets
module E = Atlas.KeySchedule.Encoding
module R = Atlas.KeySchedule.Primitives
module N = Atlas.KeySchedule.Constants
module M = Atlas.KeySchedule.Derivations

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let atlas_any (shared:B.bytes) (hello finished:B.bytes) : GTot M.material =
  let early = K.early_secret B.empty in
  let handshake = K.handshake_secret early shared in
  let master = K.master_secret handshake in
  {
    M.early=E.encode early;
    M.early_salt=E.encode (K.derived_secret early);
    M.handshake=E.encode handshake;
    M.handshake_salt=E.encode (K.derived_secret handshake);
    M.master=E.encode master;
    M.client_handshake=E.encode (K.client_handshake_traffic_secret handshake (C.sha256 hello));
    M.server_handshake=E.encode (K.server_handshake_traffic_secret handshake (C.sha256 hello));
    M.client_application=E.encode (K.client_application_traffic_secret master (C.sha256 finished));
    M.server_application=E.encode (K.server_application_traffic_secret master (C.sha256 finished))
  }

let atlas_classical (shared:C.secret) (hello finished:B.bytes)
  : Lemma (atlas_any shared hello finished == M.atlas shared hello finished) = ()

let correspondence_any (limit:nat) (p:P.primitives{R.agrees limit p})
  (shared:B.bytes{B.length shared <= 64})
  (hello:B.bytes{B.length hello <= limit}) (finished:B.bytes{B.length finished <= limit})
  : Lemma
      (M.no_psk p (E.encode shared) (E.from_bytes hello) (E.from_bytes finished) ==
        atlas_any shared hello finished) =
  let early = K.early_secret B.empty in
  let handshake = K.handshake_secret early shared in
  let master = K.master_secret handshake in
  M.early_matches limit p;
  assert (E.from_bytes B.empty == []);
  M.derive_matches limit p ESALT early B.empty;
  assert (M.derive p ESALT (E.encode early) [] == E.encode (K.derived_secret early));
  R.extract_matches limit p (K.derived_secret early) shared;
  assert (M.extract p (E.encode (K.derived_secret early)) (E.encode shared) == E.encode handshake);
  M.derive_matches limit p HSALT handshake B.empty;
  assert (M.derive p HSALT (E.encode handshake) [] == E.encode (K.derived_secret handshake));
  N.zero_encoding 32;
  R.extract_matches limit p (K.derived_secret handshake) K.zero_secret;
  assert (M.extract p (E.encode (K.derived_secret handshake)) (S.zeros 256) == E.encode master);
  M.derive_matches limit p CHT handshake hello;
  M.derive_matches limit p SHT handshake hello;
  M.derive_matches limit p CAT master finished;
  M.derive_matches limit p SAT master finished;
  assert (M.no_psk p (E.encode shared) (E.from_bytes hello) (E.from_bytes finished) ==
    atlas_any shared hello finished) by
    (FStar.Tactics.norm [delta_only [`%M.no_psk; `%atlas_any]; iota; zeta];
     FStar.Tactics.smt ())
