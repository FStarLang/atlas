module TLS13.Crypto.P256Signing

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module E = TLS13.Crypto.ECDSAEncoding
module RT = TLS13.Crypto.RandomTrace
module T = TLS13.Types

let sign (chain secret message nonce:B.bytes) : GTot (option B.bytes) =
  match C.ecdsa_secp256r1_sha256_sign secret nonce message with
  | None -> None
  | Some raw ->
    let signature = E.encode raw in
    if C.verify_signature T.Ecdsa_secp256r1_sha256 chain message signature
    then Some signature
    else None

let sample (event:RT.event) : option B.bytes =
  match event.RT.value with
  | None -> None
  | Some bytes -> Some bytes

let attempt (chain secret message:B.bytes) (capacity:nat)
  (nonce:option B.bytes) : GTot (option B.bytes) =
  if capacity < 72 then None
  else match nonce with
    | None -> None
    | Some bytes -> sign chain secret message bytes

let execution (chain secret message:B.bytes) (capacity:nat)
  (result:option B.bytes) (draws:RT.trace) : prop =
  if capacity < 72 then draws == [] /\ result == None
  else match draws with
    | [event] ->
      event.RT.width == 32 /\
      result == attempt chain secret message capacity (sample event)
    | _ -> False

val successful (chain secret message nonce signature:B.bytes)
  : Lemma
      (requires sign chain secret message nonce == Some signature)
      (ensures
        8 <= B.length signature /\ B.length signature <= 72 /\
        C.verify_signature T.Ecdsa_secp256r1_sha256 chain message signature)
