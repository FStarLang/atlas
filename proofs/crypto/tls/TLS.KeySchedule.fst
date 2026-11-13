module TLS.KeySchedule

open TLS.Types

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type error = | IncorrectState | PrimitiveError : byte -> error
type result (a:Type0) = | Success : a -> result a | Failure : error -> result a

type label =
  | Empty | ExternalBinder | ResumptionBinder | EarlyTraffic | EarlyExporter
  | ClientApplication | ServerApplication | Exporter | ResumptionMaster
  | Derived | ClientHandshake | ServerHandshake | Resumption

let label_bytes (l:label) : bytes =
  match l with
  | Empty -> []
  | ExternalBinder -> [101;120;116;32;98;105;110;100;101;114]
  | ResumptionBinder -> [114;101;115;32;98;105;110;100;101;114]
  | EarlyTraffic -> [99;32;101;32;116;114;97;102;102;105;99]
  | EarlyExporter -> [101;32;101;120;112;32;109;97;115;116;101;114]
  | ClientApplication -> [99;32;97;112;32;116;114;97;102;102;105;99]
  | ServerApplication -> [115;32;97;112;32;116;114;97;102;102;105;99]
  | Exporter -> [101;120;112;32;109;97;115;116;101;114]
  | ResumptionMaster -> [114;101;115;32;109;97;115;116;101;114]
  | Derived -> [100;101;114;105;118;101;100]
  | ClientHandshake -> [99;32;104;115;32;116;114;97;102;102;105;99]
  | ServerHandshake -> [115;32;104;115;32;116;114;97;102;102;105;99]
  | Resumption -> [82;69;83;85;77;80;84;73;79;78]

let labels (n:tls_name) (resuming:bool) : result bytes =
  match n with
  | T_BIND -> Success (label_bytes (if resuming then ResumptionBinder else ExternalBinder))
  | T_RM -> Success (label_bytes ResumptionMaster)
  | T_ESALT | T_HSALT -> Success (label_bytes Derived)
  // Both cases use EarlyExporter in the extracted source.
  | T_EEM | T_EAM -> Success (label_bytes EarlyExporter)
  | T_CET -> Success (label_bytes EarlyTraffic)
  | T_BINDER -> Success (label_bytes Empty)
  | T_SHT -> Success (label_bytes ServerHandshake)
  | T_CHT -> Success (label_bytes ClientHandshake)
  | T_CAT -> Success (label_bytes ClientApplication)
  | T_SAT -> Success (label_bytes ServerApplication)
  | _ -> Failure IncorrectState

let hash_length (a:hash_algorithm) : pos =
  match a with | SHA256 -> 32 | SHA384 -> 48 | SHA512 -> 64

noeq type primitives = {
  extract: hash_algorithm -> bytes -> bytes -> result bytes;
  hmac: hash_algorithm -> bytes -> bytes -> result bytes;
  expand_label: hash_algorithm -> bytes -> bytes -> bytes -> pos -> result bytes
}

let xpd_alg (p:primitives) (a:hash_algorithm) (key label context:bytes) : result bytes =
  if label = [] then p.hmac a key context
  else p.expand_label a key label context (hash_length a)

let replace_value (k:tagged_key) (r:result bytes) : result tagged_key =
  match r with
  | Failure e -> Failure e
  | Success v -> Success {k with value=v}

let xtr (p:primitives) (left right:tagged_key) : result tagged_key =
  replace_value left (p.extract left.algorithm left.value right.value)

let xpd (p:primitives) (key:tagged_key) (label context:bytes) : result tagged_key =
  replace_value key (xpd_alg p key.algorithm key.value label context)

let xpd_angle (n:tls_name) (_label:bytes) (parent:tls_handle) (_args:bytes)
  : result tls_handle =
  Success {parent with tls_handle_name=n}

let extract_spec (p:primitives) (left right:tagged_key)
  : Lemma
      (match p.extract left.algorithm left.value right.value with
       | Failure e -> xtr p left right == Failure e
       | Success v -> xtr p left right == Success {left with value=v})
  = ()

let expand_spec (p:primitives) (key:tagged_key) (label context:bytes)
  : Lemma
      (match (if label = [] then p.hmac key.algorithm key.value context
              else p.expand_label key.algorithm key.value label context (hash_length key.algorithm)) with
       | Failure e -> xpd p key label context == Failure e
       | Success v -> xpd p key label context == Success {key with value=v})
  = ()

let expansion_handle_abstraction (n:tls_name) (label context:bytes) (h:tls_handle)
  : Lemma
      (xpd_angle n label h context ==
        Success {tls_handle_name=n; tls_algorithm=h.tls_algorithm; level=h.level} /\
       abstract_handle {h with tls_handle_name=n} ==
        {handle_name=from_tls n; handle_algorithm=h.tls_algorithm})
  = ()
