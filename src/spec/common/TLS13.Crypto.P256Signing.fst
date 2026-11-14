module TLS13.Crypto.P256Signing

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module E = TLS13.Crypto.ECDSAEncoding
module T = TLS13.Types

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

let successful (chain secret message nonce signature:B.bytes)
  : Lemma
      (requires sign chain secret message nonce == Some signature)
      (ensures
        8 <= B.length signature /\ B.length signature <= 72 /\
        C.verify_signature T.Ecdsa_secp256r1_sha256 chain message signature)
=
  match C.ecdsa_secp256r1_sha256_sign secret nonce message with
  | None -> ()
  | Some raw -> E.encode_length raw
