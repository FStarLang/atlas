module TLS.Types

module L = FStar.List.Tot

type name =
  | BOT | ES | EEM | CET | BIND | BINDER | HS | SHT | CHT | HSALT
  | AS | RM | CAT | SAT | EAM | PSK | ZERO_SALT | ESALT | DH | ZERO_IKM

type hash_algorithm = | SHA256 | SHA384 | SHA512
type byte = x:nat{x < 256}
type bytes = list byte
type name_index = x:nat{x < 20}

let all_names : list name =
  [ES; EEM; CET; BIND; BINDER; HS; SHT; CHT; HSALT; AS; RM; CAT; SAT; EAM;
   PSK; ZERO_SALT; ESALT; DH; ZERO_IKM]

let encode (n:name) : name_index =
  match n with
  | BOT -> 0 | ES -> 1 | EEM -> 2 | CET -> 3 | BIND -> 4 | BINDER -> 5
  | HS -> 6 | SHT -> 7 | CHT -> 8 | HSALT -> 9 | AS -> 10 | RM -> 11
  | CAT -> 12 | SAT -> 13 | EAM -> 14 | PSK -> 15 | ZERO_SALT -> 16
  | ESALT -> 17 | DH -> 18 | ZERO_IKM -> 19

let decode (i:name_index) : name =
  match i with
  | 0 -> BOT | 1 -> ES | 2 -> EEM | 3 -> CET | 4 -> BIND | 5 -> BINDER
  | 6 -> HS | 7 -> SHT | 8 -> CHT | 9 -> HSALT | 10 -> AS | 11 -> RM
  | 12 -> CAT | 13 -> SAT | 14 -> EAM | 15 -> PSK | 16 -> ZERO_SALT
  | 17 -> ESALT | 18 -> DH | _ -> ZERO_IKM

let decode_encode (n:name) : Lemma (decode (encode n) == n) =
  match n with
  | BOT | ES | EEM | CET | BIND | BINDER | HS | SHT | CHT | HSALT
  | AS | RM | CAT | SAT | EAM | PSK | ZERO_SALT | ESALT | DH | ZERO_IKM -> ()

let encode_decode (i:name_index) : Lemma (encode (decode i) == i) = ()

let encode_injective (x y:name) : Lemma (encode x == encode y ==> x == y) =
  decode_encode x; decode_encode y

#push-options "--fuel 24"
let all_names_complete (n:name) : Lemma (L.mem n all_names <==> n <> BOT) =
  assert_norm (L.mem n all_names <==> n <> BOT)
#pop-options

// These are the source's 60-element symbolic spaces, not byte-valued TLS secrets.
type key = { key_algorithm:hash_algorithm; key_name:name }
type handle = { handle_name:name; handle_algorithm:hash_algorithm }

let tag (algorithm:hash_algorithm) (n:name) : key =
  {key_algorithm=algorithm; key_name=n}

let untag (k:key) : key = k

type tls_name =
  | T_ES | T_EEM | T_CET | T_BIND | T_BINDER | T_HS | T_SHT | T_CHT | T_HSALT
  | T_AS | T_RM | T_CAT | T_SAT | T_EAM | T_PSK | T_ZERO_SALT | T_ESALT
  | T_KEM | T_ZERO_IKM

let from_tls (n:tls_name) : r:name{r <> BOT} =
  match n with
  | T_ES -> ES | T_EEM -> EEM | T_CET -> CET | T_BIND -> BIND
  | T_BINDER -> BINDER | T_HS -> HS | T_SHT -> SHT | T_CHT -> CHT
  | T_HSALT -> HSALT | T_AS -> AS | T_RM -> RM | T_CAT -> CAT | T_SAT -> SAT
  | T_EAM -> EAM | T_PSK -> PSK | T_ZERO_SALT -> ZERO_SALT | T_ESALT -> ESALT
  | T_KEM -> DH | T_ZERO_IKM -> ZERO_IKM

let to_tls (n:name{n <> BOT}) : tls_name =
  match n with
  | ES -> T_ES | EEM -> T_EEM | CET -> T_CET | BIND -> T_BIND
  | BINDER -> T_BINDER | HS -> T_HS | SHT -> T_SHT | CHT -> T_CHT
  | HSALT -> T_HSALT | AS -> T_AS | RM -> T_RM | CAT -> T_CAT | SAT -> T_SAT
  | EAM -> T_EAM | PSK -> T_PSK | ZERO_SALT -> T_ZERO_SALT | ESALT -> T_ESALT
  | DH -> T_KEM | ZERO_IKM -> T_ZERO_IKM

let name_roundtrip (n:name{n <> BOT}) : Lemma (from_tls (to_tls n) == n) = ()
let tls_roundtrip (n:tls_name) : Lemma (to_tls (from_tls n) == n) = ()

type tagged_key = {
  algorithm:hash_algorithm;
  key_tag:tls_name;
  value:bytes
}

type tls_handle = {
  tls_handle_name:tls_name;
  tls_algorithm:hash_algorithm;
  level:byte
}

let abstract_handle (h:tls_handle) : handle =
  {handle_name=from_tls h.tls_handle_name; handle_algorithm=h.tls_algorithm}

let concrete_handle (h:handle{h.handle_name <> BOT}) : tls_handle =
  {tls_handle_name=to_tls h.handle_name; tls_algorithm=h.handle_algorithm; level=0}

let abstract_handle_roundtrip (h:handle{h.handle_name <> BOT})
  : Lemma (abstract_handle (concrete_handle h) == h)
  = name_roundtrip h.handle_name

// The reverse direction deliberately retains the source's loss of the level.
let concrete_handle_roundtrip (h:tls_handle)
  : Lemma (concrete_handle (abstract_handle h) == {h with level=0})
  = tls_roundtrip h.tls_handle_name
