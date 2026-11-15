module Atlas.KeySchedule.ServerHello

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module Send = TLS13.Impl.Server.Send
module SH = TLS13.Wire.Generated.ServerHello
module SHB = TLS13.Wire.Generated.ServerHello_body
module Group = TLS13.Wire.Generated.NamedGroup
module Suite = TLS13.Wire.Generated.CipherSuite
module T = Atlas.KeySchedule.Transcript
module CP = Atlas.KeySchedule.Checkpoints
module Check = TLS.Check
module M = TLS13.Messages

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10"

let message (random key session:B.bytes) (suite:Suite.cipherSuite) : SH.serverHello =
  Send.mk_server_hello_witness Group.X25519 random key session suite

let inputs (random:C.secret) (session:B.bytes) (suite:Suite.cipherSuite) : prop =
  random <> SHB.serverHello_body_cst /\ B.length session <= 32 /\
  (suite == Suite.TLS_AES_128_GCM_SHA256 \/ suite == Suite.TLS_CHACHA20_POLY1305_SHA256)

let profile (sh:SH.serverHello) (key:C.x25519_public) : GTot prop =
  T.server_mode sh == Some (Check.WithoutPSK TLS.Types.SHA256) /\
  CS.server_hello_kex sh == Some (| C.KexX25519, key |) /\
  CP.parseback (M.ServerHello sh)

val constructed (random:C.secret) (key:C.x25519_public) (session:B.bytes) (suite:Suite.cipherSuite)
  : Lemma
      (requires inputs random session suite)
      (ensures profile (message random key session suite) key)

val length (random:C.secret) (key:C.x25519_public) (session:B.bytes) (suite:Suite.cipherSuite)
  : Lemma
      (requires inputs random session suite)
      (ensures B.length (TLS13.Wire.Spec.serialize_handshake
        (M.ServerHello (message random key session suite))) == 90 + B.length session)

val sent_state (before after:CS.connection_state)
  (random:C.secret) (key:C.x25519_public) (session:B.bytes) (suite:Suite.cipherSuite) (raw:B.bytes)
  : Lemma
      (requires inputs random session suite /\
        after == CM.sent_server_hello_state before (message random key session suite) raw)
      (ensures
        after.cs_model.model_handshake.hs_server_hello == Some (message random key session suite) /\
        profile (message random key session suite) key)
