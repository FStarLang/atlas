module TLS.NoPSK.Tests

open TLS.Types
module H = TLS.Handles
module C = TLS.Check
module O = SSProve.Oracle
module K = TLS.KeySchedule
module B = TLS.Components

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let root : H.handle = C.no_psk_root SHA256
let shares : H.handle = H.dh_handle 7 11
let salt : H.handle = H.Expand ESALT (K.label_bytes K.Derived) root []
let handshake : H.handle = H.Extract HS salt shares
let master_salt : H.handle = H.Expand HSALT (K.label_bytes K.Derived) handshake []
let master : H.handle = H.Extract AS master_salt (H.ZeroIKM SHA256)

let parse : C.transcript = {
  C.mode=(fun _ -> Some (C.WithoutPSK SHA256));
  C.binder=(fun _ -> None);
  C.shares=(fun _ -> Some shares)
}

let traffic_without_binder () : Lemma
  (C.check parse CHT handshake false [1] == O.Ret () /\
   C.check parse SHT handshake false [1] == O.Ret () /\
   C.check parse CAT master false [1;2] == O.Ret () /\
   C.check parse SAT master false [1;2] == O.Ret ())
  = assert_norm (C.early_secret master == Some root /\ C.dh_handle master == Some shares)

let absent_mode_is_not_no_psk () : Lemma
  (C.check {parse with mode=(fun _ -> None)} CHT handshake false [1] == O.Fail)
  = ()

let wrong_algorithm_is_rejected () : Lemma
  (C.check {parse with mode=(fun _ -> Some (C.WithoutPSK SHA384))}
    CHT handshake false [1] == O.Fail)
  = assert_norm (C.early_secret handshake == Some root /\ C.no_psk_root SHA384 <> root)

let wrong_shares_are_rejected () : Lemma
  (C.check {parse with shares=(fun _ -> Some (H.dh_handle 7 12))}
    CHT handshake false [1] == O.Fail)
  = assert_norm (C.dh_handle handshake == Some shares /\ H.dh_handle 7 12 <> shares)

let psk_root : H.handle = H.Extract ES H.ZeroSalt (H.ApplicationPSK 0 SHA256)
let psk_salt : H.handle = H.Expand ESALT (K.label_bytes K.Derived) psk_root []
let psk_handshake : H.handle = H.Extract HS psk_salt shares

let no_psk_mode_rejects_application_psk () : Lemma
  (C.check parse CHT psk_handshake false [1] == O.Fail)
  = assert_norm (C.early_secret psk_handshake == Some psk_root /\ root <> psk_root)

let psk_mode_rejects_zero_root () : Lemma
  (C.check {parse with mode=(fun _ -> Some C.WithPSK)}
    CHT handshake false [1] == O.Fail)
  = assert_norm (not (C.uses_psk handshake))

let psk_mode_still_requires_binder () : Lemma
  (C.check {parse with mode=(fun _ -> Some C.WithPSK)}
    CHT psk_handshake false [1] == O.Fail)
  = assert_norm (C.uses_psk psk_handshake /\ C.early_secret psk_handshake == Some psk_root)

let dummy_psk_is_not_secret () : Lemma
  (match (B.initial.stores PSK).keys (H.NoPSK SHA256) with
   | Some key -> key.value == TLS.Secrets.zeros 256 /\ not key.honest
   | None -> False)
  = ()
