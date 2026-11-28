module Atlas.KeySchedule.ActiveAppClientReadKey

// A client whose shared secret and ServerHello transcript agree with a
// resident flight-cache entry reads server handshake records with exactly the
// server handshake traffic secret cached for that entry. By
// ActiveClientHelloStable this stays true at every later client state with
// the same hellos and shared secret, i.e. through protected reads,
// CertificateVerify and the server Finished check (the Reading stage of
// ActiveAppClientKeyed). This is the key a read dispatcher can use without
// the client's private scalar. It is a correctness fact; it does not say the
// key is secret or that a Finished tag was produced by the server.

module F = Atlas.KeySchedule.ActiveAppFlightCache
module X = Atlas.KeySchedule.Encoding
module M = Atlas.KeySchedule.Derivations
module P = Atlas.KeySchedule.Plan
module Ans = Atlas.KeySchedule.AdaptiveExecution
module HS = Atlas.KeySchedule.ActiveAppPeerHandshake
module Stable = Atlas.KeySchedule.ActiveClientHelloStable
module Cr = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module K = TLS13.Keys
module B = TLS13.Bytes
module DB = TLS.Components

let secret (v:F.entry) (key:Cr.x25519_shared_secret) =
  K.server_handshake_traffic_secret (K.handshake_secret (K.early_secret B.empty) key) (Cr.sha256 v.transcript)

let cached (v:F.entry) (key:Cr.x25519_shared_secret) (bit:bool) (db:DB.state)
  : Lemma (requires F.resident v key bit db) (ensures X.decode v.server.value == secret v key) =
  let r = F.nodes v in let m = M.atlas key v.transcript v.transcript in
  Ans.answer_value (P.address r.server_handshake) (HS.stored m.server_handshake bit);
  X.decode_encode (secret v key)

let read (st:CS.connection_state) (v:F.entry) (key:Cr.x25519_shared_secret) (bit:bool) (db:DB.state)
  : Lemma (requires (let hs = st.cs_model.model_handshake in F.resident v key bit db /\
      Reach.connection_state_consistent st /\ hs.hs_keys.ks_shared_secret == Some key /\
      Corr.transcript_checkpoint_bytes Id.TH_SH hs == Some v.transcript /\
      Some? hs.hs_keys.ks_server_handshake_traffic))
    (ensures (let hs = st.cs_model.model_handshake in
      X.decode v.server.value == secret v key /\
      Some?.v hs.hs_keys.ks_server_handshake_traffic ==
        CS.traffic_key_material_for_secret (CS.negotiated_aead_alg hs) (secret v key))) =
  cached v key bit db;
  Atlas.KeySchedule.Reachable.server_handshake_material st key v.transcript
    (Some?.v st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic)

// The TH_SH checkpoint is a function of the two hellos.
let checkpoint (m n:CS.connection_model)
  : Lemma (requires Stable.fixed m n /\ Some? m.model_handshake.hs_client_hello /\ Some? m.model_handshake.hs_server_hello)
    (ensures Corr.transcript_checkpoint_bytes Id.TH_SH n.model_handshake ==
      Corr.transcript_checkpoint_bytes Id.TH_SH m.model_handshake) =
  match m.model_handshake.hs_client_hello,m.model_handshake.hs_server_hello with
  | Some _,Some _ -> ()

// The same key at every later state that keeps the origin's hellos and
// shared secret.
let later (origin:CS.connection_model) (st:CS.connection_state) (v:F.entry) (key:Cr.x25519_shared_secret)
  (bit:bool) (db:DB.state)
  : Lemma (requires (let h = origin.model_handshake in let hs = st.cs_model.model_handshake in
      F.resident v key bit db /\ Stable.fixed origin st.cs_model /\
      Some? h.hs_client_hello /\ Some? h.hs_server_hello /\ h.hs_keys.ks_shared_secret == Some key /\
      Corr.transcript_checkpoint_bytes Id.TH_SH h == Some v.transcript /\
      Reach.connection_state_consistent st /\ Some? hs.hs_keys.ks_server_handshake_traffic))
    (ensures (let hs = st.cs_model.model_handshake in
      X.decode v.server.value == secret v key /\
      Some?.v hs.hs_keys.ks_server_handshake_traffic ==
        CS.traffic_key_material_for_secret (CS.negotiated_aead_alg hs) (secret v key))) =
  checkpoint origin st.cs_model;
  read st v key bit db

module Derive = Atlas.KeySchedule.ActiveClientDerivationLaw
module Flight = Atlas.KeySchedule.ActiveClassicalFlight
module X25519 = Atlas.KeySchedule.X25519
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module Lem = TLS13.ConnectionState.Lemmas

// A consistent client's shared secret is its own DH value on the startup
// scalar and the ServerHello share; both are fixed after the ServerHello.
// So the value Derive.shared predicts at the ServerHello cursor (and that
// ActiveAppClientRegistration.matched installs in the cache on a locate hit)
// is the shared secret at every later state that keeps the hellos.
let own (f:Flight.functions) (x:X25519.functions{X25519.realizes x}) (c0:Ep.local{Derive.selected c0})
  (st:CS.connection_state) (key:Cr.x25519_shared_secret)
  : Lemma (requires (let h = c0.conn.cs_model.model_handshake in
      Derive.shared f x c0 == Some key /\
      dfst (Some?.v (CS.server_hello_kex (Some?.v h.hs_server_hello))) == Cr.KexX25519 /\
      Stable.fixed c0.conn.cs_model st.cs_model /\
      Reach.connection_state_consistent st /\ st.cs_model.model_config.config_role == CS.ClientEndpoint /\
      Some? st.cs_model.model_handshake.hs_keys.ks_shared_secret))
    (ensures st.cs_model.model_handshake.hs_keys.ks_shared_secret == Some key) =
  Lem.lemma_consistent_shared_secret_stable_client_x25519_projection st

let located (f:Flight.functions) (x:X25519.functions{X25519.realizes x}) (c0:Ep.local{Derive.selected c0})
  (st:CS.connection_state) (v:F.entry) (key:Cr.x25519_shared_secret) (bit:bool) (db:DB.state)
  : Lemma (requires (let h = c0.conn.cs_model.model_handshake in let hs = st.cs_model.model_handshake in
      Derive.shared f x c0 == Some key /\ F.resident v key bit db /\
      dfst (Some?.v (CS.server_hello_kex (Some?.v h.hs_server_hello))) == Cr.KexX25519 /\
      Some? h.hs_client_hello /\ Corr.transcript_checkpoint_bytes Id.TH_SH h == Some v.transcript /\
      Stable.fixed c0.conn.cs_model st.cs_model /\
      Reach.connection_state_consistent st /\ st.cs_model.model_config.config_role == CS.ClientEndpoint /\
      Some? hs.hs_keys.ks_shared_secret /\ Some? hs.hs_keys.ks_server_handshake_traffic))
    (ensures (let hs = st.cs_model.model_handshake in
      X.decode v.server.value == secret v key /\
      Some?.v hs.hs_keys.ks_server_handshake_traffic ==
        CS.traffic_key_material_for_secret (CS.negotiated_aead_alg hs) (secret v key))) =
  own f x c0 st key;
  checkpoint c0.conn.cs_model st.cs_model;
  read st v key bit db
