module Atlas.KeySchedule.ClientHello

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CH = TLS13.Wire.Generated.ClientHello
module Sig = TLS13.Wire.Generated.SignatureScheme
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module L = FStar.List.Tot
module Seq = FStar.Seq
module CP = Atlas.KeySchedule.Checkpoints

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

noeq type public_inputs = {
  random:C.secret;
  server_name:(b:B.bytes{1 <= B.length b /\ B.length b <= 255});
  p256_public:B.bytes_of_len 65;
  hybrid_offered:bool;
  hybrid_public:B.bytes_of_len 1216;
  cipher_suites:(cs:CH.clientHello_cipher_suites{L.length cs <= 16});
  signature_schemes:(schemes:list Sig.signatureScheme{
    1 <= L.length schemes /\ L.length schemes <= 16})
}

// The model reads only hybrid-secret presence. This fixed public placeholder
// preserves that flag without retaining any actual private key.
let skeleton (input:public_inputs) (key:C.x25519_public) : CS.handshake_start = {
  CS.start_server_name = input.server_name;
  CS.start_client_random = input.random;
  CS.start_client_key_share_private = None;
  CS.start_client_key_share_public = key;
  CS.start_client_p256_private = None;
  CS.start_client_p256_public = input.p256_public;
  CS.start_client_hybrid_private =
    (if input.hybrid_offered then Some (Seq.create 96 0uy) else None);
  CS.start_client_hybrid_public = input.hybrid_public;
  CS.start_cipher_suites = input.cipher_suites;
  CS.start_signature_schemes = input.signature_schemes
}

let message (input:public_inputs) (key:C.x25519_public) : CH.clientHello =
  CM.client_hello_of_start (skeleton input key)

let of_start (start:CS.handshake_start{CM.valid_start start}) : public_inputs = {
  random = start.start_client_random;
  server_name = start.start_server_name;
  p256_public = start.start_client_p256_public;
  hybrid_offered = Some? start.start_client_hybrid_private;
  hybrid_public = start.start_client_hybrid_public;
  cipher_suites = start.start_cipher_suites;
  signature_schemes = start.start_signature_schemes
}

let profile (ch:CH.clientHello) (key:C.x25519_public) : GTot prop =
  CS.client_hello_kex ch C.KexX25519 == Some key /\
  B.length (W.serialize_handshake (M.ClientHello ch)) <= 16640

val constructed (input:public_inputs) (key:C.x25519_public)
  : Lemma
      (ensures CS.client_hello_matches_start (skeleton input key) (message input key) /\
        (message input key).CH.legacy_session_id == input.random /\
        profile (message input key) key)

val actual (start:CS.handshake_start{CM.valid_start start})
  : Lemma (message (of_start start) start.start_client_key_share_public ==
    CM.client_hello_of_start start)

val parseback (input:public_inputs) (key:C.x25519_public)
  : Lemma (CP.parseback (M.ClientHello (message input key)))

val sent_state (before after:CS.connection_state)
  (start:CS.handshake_start{CM.valid_start start}) (raw:B.bytes)
  : Lemma
      (requires before.cs_model.model_handshake.hs_start == Some start /\
        after == CM.sent_client_hello_state before (CM.client_hello_of_start start) raw)
      (ensures
        after.cs_model.model_handshake.hs_client_hello ==
          Some (message (of_start start) start.start_client_key_share_public) /\
        profile (message (of_start start) start.start_client_key_share_public)
          start.start_client_key_share_public)
