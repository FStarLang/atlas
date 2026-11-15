module Atlas.KeySchedule.SelectedX25519

module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module CH = TLS13.Wire.Generated.ClientHello
module SH = TLS13.Wire.Generated.ServerHello
module X = Atlas.KeySchedule.X25519
module KEX = TLS13.KEX
module B = TLS13.Bytes

let client_snapshot (st:CS.connection_state) (start:CS.handshake_start)
  (ch:CH.clientHello) (sh:SH.serverHello) (sk:C.x25519_private) (shared:C.secret) : prop =
  st.cs_model.model_config.config_role == CS.ClientEndpoint /\
  st.cs_model.model_handshake.hs_start == Some start /\
  st.cs_model.model_handshake.hs_client_hello == Some ch /\
  st.cs_model.model_handshake.hs_server_hello == Some sh /\
  st.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared /\
  start.start_client_key_share_private == Some sk

let server_snapshot (st:CS.connection_state) (selection:CS.server_handshake_selection)
  (ch:CH.clientHello) (sh:SH.serverHello) (sk:C.x25519_private) (shared:C.secret) : prop =
  st.cs_model.model_config.config_role == CS.ServerEndpoint /\
  st.cs_model.model_handshake.hs_server_selection == Some selection /\
  st.cs_model.model_handshake.hs_client_hello == Some ch /\
  st.cs_model.model_handshake.hs_server_hello == Some sh /\
  st.cs_model.model_handshake.hs_keys.ks_shared_secret == Some shared /\
  selection.server_key_share_private == Some sk /\
  st.cs_model.model_control =!= CS.ControlHandshaking CS.HsClientHelloReceived /\
  ~(CS.ControlFailed? st.cs_model.model_control)

val client (st:CS.connection_state) (start:CS.handshake_start)
  (ch:CH.clientHello) (sh:SH.serverHello) (sk:C.x25519_private)
  (peer:C.x25519_public) (shared:C.secret)
  : Lemma
      (requires Reach.connection_state_consistent st /\
        client_snapshot st start ch sh sk shared /\
        CS.server_hello_kex sh == Some (| C.KexX25519, peer |))
      (ensures CS.client_hello_kex ch C.KexX25519 == Some (C.x25519_public_from_private sk) /\
        C.x25519_shared sk peer == Some shared)

val server (st:CS.connection_state) (selection:CS.server_handshake_selection)
  (ch:CH.clientHello) (sh:SH.serverHello) (sk:C.x25519_private)
  (own peer:C.x25519_public) (shared:C.secret)
  : Lemma
      (requires Reach.connection_state_consistent st /\
        server_snapshot st selection ch sh sk shared /\
        CS.server_hello_kex sh == Some (| C.KexX25519, own |) /\
        CS.client_hello_kex ch C.KexX25519 == Some peer)
      (ensures own == C.x25519_public_from_private sk /\
        C.x25519_shared sk peer == Some shared)

val matched (f:X.functions{X.realizes f}) (client server:CS.connection_state)
  (start:CS.handshake_start) (selection:CS.server_handshake_selection)
  (ch:CH.clientHello) (sh:SH.serverHello) (client_seed server_seed:C.x25519_private)
  (server_public:C.x25519_public) (client_shared server_shared:C.secret)
  : Lemma
      (requires Reach.connection_state_consistent client /\ Reach.connection_state_consistent server /\
        client_snapshot client start ch sh client_seed client_shared /\
        server_snapshot server selection ch sh server_seed server_shared /\
        CS.server_hello_kex sh == Some (| C.KexX25519, server_public |))
      (ensures (X.evaluate f (client_seed,server_seed)).client_public ==
          C.x25519_public_from_private client_seed /\
        (X.evaluate f (client_seed,server_seed)).server_public == server_public /\
        (X.evaluate f (client_seed,server_seed)).client_shared == Some client_shared /\
        (X.evaluate f (client_seed,server_seed)).server_shared == Some server_shared /\
        client_shared == server_shared)

val honest_call (f:X.functions{X.realizes f}) (own peer:C.x25519_private)
  (output:B.bytes) (ok:bool)
  : Lemma
      (requires KEX.kex_shared_call C.KexX25519 own (f.public peer) output ok)
      (ensures ok /\ B.length output == 32 /\
        (match f.shared own (f.public peer) with
         | None -> False
         | Some shared -> shared == output))
