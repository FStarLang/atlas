module Atlas.KeySchedule.ActiveEndpointInitialization

module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActiveCredentialScheduler
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module S = Atlas.KeySchedule.ActiveServerClock
module Named = Atlas.KeySchedule.ActiveNamedConfiguration
module Sign = Atlas.KeySchedule.ActiveSigningSource
module Server = Atlas.KeySchedule.ActiveServerProvisioning
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module R = TLS13.Impl.ConnectionState.Repr
module CS = TLS13.Spec.StateMachine
module Bounds = TLS13.Impl.ConnectionState.Bounds
module C = TLS13.Crypto.Spec
module T = TLS13.Types
module B = TLS13.Bytes
module SZ = FStar.SizeT

// Total on the public argument type of the signing reduction. Equality with
// Pulse's allocation model is needed only for a provisioned P-256 leaf.
let server_cfg (leaf:B.bytes) =
  let base = R.default_connection_config in
  {base with CS.config_role=CS.ServerEndpoint;config_server=Some {
    CS.server_certificate_chain=leaf;server_credential_identity=leaf;
    server_allowed_signature_schemes=[T.Ecdsa_secp256r1_sha256];
    server_supported_cipher_suites=base.config_cipher_suites;
    server_supported_groups=[T.X25519;T.Secp256r1;T.X25519mlkem768];server_sni_policy=None}}

let server (fuel:SZ.t) (leaf:B.bytes) : E.local =
  let conn = CS.initial (server_cfg leaf) in
  {E.conn=conn;pc=E.Server (S.boundary (SZ.v fuel) conn);ahead=B.empty;physical=B.empty}

let init (fuel time:SZ.t) (pub:N.public_setup) : I.initializers E.local =
  {I.client=(fun name -> E.initial_client (R.configured_connection_config name pub.trust_anchors time) fuel);
   server=(fun _ leaf _ -> server fuel leaf)}

let allocation (fuel:SZ.t) (cred:N.credential{B.length cred.identity <= Bounds.max_server_certificate_chain_len}) :
  Lemma (let cfg = R.server_connection_config cred.identity cred.identity in
    server_cfg cred.identity == cfg /\ (server fuel cred.identity).conn == R.server_initial_state cred.identity cred.identity /\
    server fuel cred.identity == E.initial_server cfg fuel) =
  C.lemma_credential_signature_scheme_def cred.identity;
  let cfg = R.server_connection_config cred.identity cred.identity in
  let ep = E.initial_server cfg fuel in
  assert (cfg == server_cfg cred.identity);
  assert (ep.conn == CS.initial cfg /\ ep.pc == E.Server (S.boundary (SZ.v fuel) ep.conn) /\
    ep.ahead == B.empty /\ ep.physical == B.empty)

let provision (fuel time:SZ.t) (pub:N.public_setup) (k:N.kernel E.local{I.initializes k (init fuel time pub)})
  (v:N.kernel CS.connection_state{Proj.setup E.project k v}) :
  Lemma (Named.directory k /\ Sign.initializes v /\ Server.initializes v) =
  let cfg (_:T.hostname) (cred:N.credential) = server_cfg cred.identity in
  let one (name:T.hostname) (cred:N.credential) : Lemma (N.lookup name k.credentials == Some cred ==>
    k.init_server name cred == server fuel cred.identity /\ v.init_server name cred == CS.initial (cfg name cred) /\
    Named.identity (k.init_server name cred).conn.cs_model.model_config cred) =
    if N.lookup name k.credentials == Some cred then (
      assert ((init fuel time pub).server name cred.identity cred.verification_point == k.init_server name cred);
      assert (E.project (k.init_server name cred) == v.init_server name cred)) in
  FStar.Classical.forall_intro_2 one;
  assert (Sign.directory_setup v cfg); Sign.provision v cfg

module Client = Atlas.KeySchedule.ActiveClient
module Offer = Atlas.KeySchedule.ActiveNativeOffer
module Game = Atlas.KeySchedule.ActiveSignatureGame
module Startup = Atlas.KeySchedule.ActiveStartupOrigin

let trusted (time:SZ.t) (pub:N.public_setup) (d:N.directory) =
  pub.validation_time == SZ.v time /\ (forall name cred. N.lookup name d == Some cred ==>
    Client.binds_name (R.configured_connection_config name pub.trust_anchors time) cred.N.identity)

let profile (fuel time:SZ.t) (pub:N.public_setup) (k:N.kernel E.local{I.initializes k (init fuel time pub) /\ trusted time pub k.credentials})
  (v:N.kernel CS.connection_state{Proj.setup E.project k v}) :
  Lemma (Named.directory k /\ Game.profile v /\ (forall name. Startup.stored (v.init_client name) == None)) =
  provision fuel time pub k v;
  let client (name:T.hostname) :
    Lemma (let cfg = R.configured_connection_config name pub.trust_anchors time in
      v.init_client name == CS.initial cfg /\ Offer.invariant (v.init_client name) /\ Startup.stored (v.init_client name) == None) =
    let cfg = R.configured_connection_config name pub.trust_anchors time in
    let ep = E.initial_client cfg fuel in
    assert ((init fuel time pub).client name == ep /\ k.init_client name == ep);
    assert (v.init_client name == E.project ep) in
  FStar.Classical.forall_intro client
