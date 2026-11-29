module Atlas.KeySchedule.ActiveAppReadLocal

// The installed client reader's local checks (certificate-chain validation
// and the P-256 CertificateVerify check) for the key-holding simulator. A
// local check reads no input and emits nothing; its public outcome (Running
// or Failure) determines the successor reader state, so the simulator
// continues from the observed reply alone. `exact` shows the native classical
// kernel answers deterministically, consumes nothing, and on Running holds
// the predicted reader state, for every attacker input. Chain validation is
// covered for host names within `host_bound` (the dispatcher's name table);
// signature checks for P-256 leaves (other schemes reach the residual kernel).

module RS = Atlas.KeySchedule.ActiveAppReadSim
module J = Atlas.KeySchedule.ActivePairJointState
module V = Atlas.KeySchedule.ActivePairReaderState
module View = Atlas.KeySchedule.ActivePairReceiveState
module Op = Atlas.KeySchedule.ActivePairReaderDispatch
module L = Atlas.KeySchedule.ActivePairClientChecks
module LD = Atlas.KeySchedule.ActivePairLocalDrive
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Limit = Atlas.KeySchedule.ActiveTranscriptBounds
module Cert = Atlas.KeySchedule.ClientCertificate
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveClientClock
module Origin = Atlas.KeySchedule.ActiveClientOrigin
module PeerBound = Atlas.KeySchedule.ActiveClientPeerBound
module Leaf = Atlas.KeySchedule.ActiveClientPeerLeaf
module Start = Atlas.KeySchedule.ActiveEndpointStartup
module Setup = Atlas.KeySchedule.ActiveClientSetupLaw
module Chain = Atlas.KeySchedule.ActiveClientValidationLaw
module Sig = Atlas.KeySchedule.ActiveClientSignatureLaw
module Write = Atlas.KeySchedule.ActiveClientOfferLaw
module Peer = Atlas.KeySchedule.ActiveClientPeerLaw
module Derive = Atlas.KeySchedule.ActiveClientDerivationLaw
module Install = Atlas.KeySchedule.ActiveClientInstallLaw
module ChainStep = Atlas.KeySchedule.ActiveClientChainStep
module CVStep = Atlas.KeySchedule.ActiveClientCVStep
module Repr = TLS13.Impl.ConnectionState.Repr
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module Client = TLS13.Impl.Client
module X = TLS13.X509.Spec
module Sem = TLS13.Wire.Semantics
module C = TLS13.Crypto.Spec
module T = TLS13.Types
module RT = TLS13.Crypto.RandomTrace
module Reach = TLS13.Spec.StateMachine.Reachability
module B = TLS13.Bytes
module SZ = FStar.SizeT
module D = SSProve.Distribution

#set-options "--z3rlimit 40"

// RFC 6066 HostName is opaque<1..2^16-1>.
let host_bound : nat = 65535

let leaf_of (pre:View.projection) : option B.bytes =
  match pre.View.evidence.View.certificate with
  | None -> None
  | Some cert -> match Sem.certificate_entries cert with | leaf::_ -> Some leaf | [] -> None

// The reader state after a passing local check, when the simulator covers it.
let post (t:RS.tools) (p:U.profile) (rd:V.result) : option V.result =
  match rd.V.projection with None -> None | Some view ->
  match V.prepare rd.V.pc view rd.V.physical' rd.V.ahead' with None -> None | Some r ->
  match r.V.operation with
  | V.ValidateChain ->
    if B.length p.U.cfg.CS.config_server_name <= host_bound
    then Some (V.local_result r true (L.validated_view r.V.pre true)) else None
  | V.VerifyCV ->
    (match leaf_of r.V.pre with
     | Some leaf -> if B.length leaf <= Cert.wire_bound && t.RS.p256 leaf
       then Some (V.local_result r true (L.verified_view r.V.pre true)) else None
     | None -> None)
  | _ -> None

// One simulated drive: a covered protected read, or a covered local check
// whose observed reply is Running with no output.
let advance (t:RS.tools) (p:U.profile) (alg:C.aead_alg) (ks:C.secret) (rd:V.result) (q:B.bytes)
  (offered:nat) (reply:N.reply) : option (V.result & B.bytes) =
  match RS.step t p alg ks rd q offered with
  | Some (st,r',q') -> if reply = N.Output B.empty st && st = N.Running then Some (r',q') else None
  | None -> match post t p rd with
    | Some r' -> if reply = N.Output B.empty N.Running then Some (r',B.drop 0 q) else None
    | None -> None

// Post-states of the two checks over the reading pair (J.chain_post/cv_post
// for the shared reader part).

let chain_post_at (g:J.reading) (rd:V.result) (t:pos{rd.V.pc == K.Tick t})
  (ep:E.local{J.installed_at g rd ep}) (hist:RT.trace)
  (net:B.bytes{Client.local_action_enabled ep.E.conn (B.length net) 0 CT.LocalValidateCertificate})
  (capacity:nat{capacity <= TLS13.Impl.ConnectionState.Bounds.max_public_key_len}) (n cap:nat)
  (post:V.result{LD.matches (E.client_chain ep hist net capacity n cap) post}) :
  Lemma (let q = E.client_chain ep hist net capacity n cap in q.N.outcome == N.Running ==>
    J.installed_at g post q.N.local') =
  if ChainStep.checked ep.E.conn capacity then () else ()

let cv_post_at (g:J.reading) (rd:V.result) (t:pos{rd.V.pc == K.Tick t})
  (ep:E.local{J.installed_at g rd ep}) (hist:RT.trace)
  (net:B.bytes{Client.local_action_enabled ep.E.conn (B.length net) 0 CT.LocalVerifyCertificateSignature /\
    C.credential_signature_scheme (Some?.v ep.E.conn.CS.cs_model.CS.model_handshake.CS.hs_validated_peer).X.leaf_public_key ==
      T.Ecdsa_secp256r1_sha256}) (n cap:nat)
  (post:V.result{LD.matches (E.client_p256_cv ep hist net n cap) post}) :
  Lemma (let q = E.client_p256_cv ep hist net n cap in q.N.outcome == N.Running ==>
    J.installed_at g post q.N.local') =
  if CVStep.passes ep.E.conn then () else ()

// The validated peer's leaf key is the head certificate entry.
let leaf_key (ep:E.local) :
  Lemma (requires Reach.connection_state_consistent ep.E.conn /\ Some? ep.E.conn.CS.cs_model.CS.model_handshake.CS.hs_validated_peer)
    (ensures leaf_of (View.view ep.E.conn) ==
      Some (Some?.v ep.E.conn.CS.cs_model.CS.model_handshake.CS.hs_validated_peer).X.leaf_public_key) =
  let m = ep.E.conn.CS.cs_model in let hs = m.CS.model_handshake in
  Leaf.reachable ep.E.conn;
  let Some cert = hs.CS.hs_certificate in
  let cfg = m.CS.model_config in
  TLS13.X509.Spec.Def.validate_chain_def cfg.CS.config_server_name cfg.CS.config_validation_time cfg.CS.config_trust_store
    (Sem.certificate_entries cert)

// The classical kernel runs the native checks (ActiveClassicalReaderDispatch
// validate/verify_cv for the reading pair, with the P-256 scheme of the leaf
// in place of a pinned point).

let validate_at (#pub:N.public_setup) (#time:SZ.t) (#count:pos)
  (s:Prov.provisioning count) (bs:list (Alias.binding s)) (f:EP.parameters pub time Limit.limit)
  (fuel:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (ep:E.local{E.synchronized ep /\ Reach.connection_state_consistent ep.E.conn /\ E.Client? ep.E.pc /\ K.Tick? (E.Client?._0 ep.E.pc)})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (requires (let name = ep.E.conn.CS.cs_model.CS.model_config.CS.config_server_name in B.length name <= f.EP.names /\
    ep.E.conn.CS.cs_model.CS.model_config == Repr.configured_connection_config name pub.N.trust_anchors time) /\
    Client.local_action_enabled ep.E.conn 0 0 CT.LocalValidateCertificate)
    (ensures Client.local_action_enabled ep.E.conn (B.length B.empty) 0 CT.LocalValidateCertificate /\
      (EP.kernel s bs f fuel tail ()).N.drive N.Client ep h input cap work ==
      D.Return (E.client_chain ep [] B.empty f.EP.room (B.length input) cap)) =
  let name = ep.E.conn.CS.cs_model.CS.model_config.CS.config_server_name in
  let cfg = ep.E.conn.CS.cs_model.CS.model_config in let p = f.EP.profiles name in
  assert (Chain.selected cfg ep /\ not (Start.select ep));
  EP.client s bs f fuel tail () ep h input cap work;
  let ck = EP.checks f tail in
  assert (not (Write.quiet_drain ep) /\ not (Write.idle (SZ.v p.U.network) ep) /\
    not (Write.selected p.U.cfg (SZ.v p.U.network) ep) /\ not (Peer.selected ep));
  assert (not (Derive.selected ep) /\ None? (Install.selection Limit.limit ep));
  assert ((Setup.kernel p f.EP.hello f.EP.x f.protected.installs ck).N.drive N.Client ep h input cap work ==
    ck.N.drive N.Client ep h input cap work);
  let q = Chain.issue cfg f.EP.room (f.EP.chains name) ep (B.length input) cap in
  assert (ck.N.drive N.Client ep h input cap work == D.Return #(N.quantum E.local N.Client (B.length input) cap) q);
  Chain.native cfg f.EP.room (f.EP.chains name) ep [] B.empty (B.length input) cap

let verify_at (#pub:N.public_setup) (#time:SZ.t) (#count:pos)
  (s:Prov.provisioning count) (bs:list (Alias.binding s)) (f:EP.parameters pub time Limit.limit{Cert.wire_bound <= f.EP.leaf_bound})
  (fuel:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (ep:E.local{E.synchronized ep /\ Reach.connection_state_consistent ep.E.conn /\ E.Client? ep.E.pc /\ K.Tick? (E.Client?._0 ep.E.pc)})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (requires Client.local_action_enabled ep.E.conn 0 0 CT.LocalVerifyCertificateSignature /\
    Some? ep.E.conn.CS.cs_model.CS.model_handshake.CS.hs_validated_peer /\
    (let leaf = (Some?.v ep.E.conn.CS.cs_model.CS.model_handshake.CS.hs_validated_peer).X.leaf_public_key in
     B.length leaf <= Cert.wire_bound /\ C.credential_signature_scheme leaf == T.Ecdsa_secp256r1_sha256))
    (ensures Client.local_action_enabled ep.E.conn (B.length B.empty) 0 CT.LocalVerifyCertificateSignature /\
      (EP.kernel s bs f fuel tail ()).N.drive N.Client ep h input cap work ==
      D.Return (E.client_p256_cv ep [] B.empty (B.length input) cap)) =
  let name = ep.E.conn.CS.cs_model.CS.model_config.CS.config_server_name in let p = f.EP.profiles name in
  let hs = ep.E.conn.CS.cs_model.CS.model_handshake in let Some peer = hs.CS.hs_validated_peer in
  Origin.reachable ep.E.conn; PeerBound.reachable ep.E.conn;
  let Some msg = hs.CS.hs_buffers.CS.hb_certificate_verify_input in
  assert (B.length msg == 130);
  assert (Sig.selected f.signature ep /\ not (Start.select ep));
  EP.client s bs f fuel tail () ep h input cap work;
  let ck = EP.checks f tail in
  assert (not (Write.quiet_drain ep) /\ not (Write.idle (SZ.v p.U.network) ep) /\
    not (Write.selected p.U.cfg (SZ.v p.U.network) ep) /\ not (Peer.selected ep));
  assert (not (Derive.selected ep) /\ None? (Install.selection Limit.limit ep));
  assert ((Setup.kernel p f.hello f.x f.protected.installs ck).N.drive N.Client ep h input cap work ==
    ck.N.drive N.Client ep h input cap work);
  if B.length name <= f.names then assert (not (Chain.selected (Repr.configured_connection_config name pub.N.trust_anchors time) ep));
  let q = Sig.issue f.signature ep (B.length input) cap in
  assert (ck.N.drive N.Client ep h input cap work == D.Return #(N.quantum E.local N.Client (B.length input) cap) q);
  Sig.native f.signature ep [] B.empty (B.length input) cap

private let cv_view (ep:L.local) (h:RT.trace)
  (net:B.bytes{Client.local_action_enabled ep.E.conn (B.length net) 0 CT.LocalVerifyCertificateSignature /\
    C.credential_signature_scheme (Some?.v ep.E.conn.CS.cs_model.CS.model_handshake.CS.hs_validated_peer).X.leaf_public_key ==
      T.Ecdsa_secp256r1_sha256}) (n cap:nat) :
  Lemma (let q = E.client_p256_cv ep h net n cap in
    q.N.outcome == N.Running ==> View.view q.N.local'.E.conn == L.verified_view (View.view ep.E.conn) true) =
  if CVStep.passes ep.E.conn then () else ()

let exact (#pub:N.public_setup) (#time:SZ.t) (#count:pos)
  (s:Prov.provisioning count) (bs:list (Alias.binding s))
  (f:EP.parameters pub time Limit.limit{Cert.wire_bound <= f.EP.leaf_bound /\ host_bound <= f.EP.names})
  (fuel:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (t:RS.tools) (g:J.reading) (rd:V.result) (ep:E.local{RS.held g rd ep /\
    g.J.profile == f.EP.profiles ep.E.conn.CS.cs_model.CS.model_config.CS.config_server_name})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (requires Some? (post t g.J.profile rd))
    (ensures exists (x:N.quantum E.local N.Client (B.length input) cap).
      (EP.kernel s bs f fuel tail ()).N.drive N.Client ep h input cap work == D.Return x /\
      x.N.emitted == B.empty /\ x.N.draws == [] /\ x.N.attempts == [] /\ x.N.milestones == [] /\ x.N.consumed == 0 /\
      (x.N.outcome == N.Running ==> RS.held g (Some?.v (post t g.J.profile rd)) x.N.local')) =
  J.prepared_at g rd ep;
  J.enabled_at g rd ep 0 0;
  let p = g.J.profile in
  let Some r = V.prepare rd.V.pc (View.view ep.E.conn) rd.V.physical' rd.V.ahead' in
  let Some rd' = post t p rd in
  let n = B.length input in
  match r.V.operation with
  | V.ValidateChain ->
    let name = ep.E.conn.CS.cs_model.CS.model_config.CS.config_server_name in
    validate_at s bs f fuel tail () ep h input cap work;
    let x = E.client_chain ep [] B.empty f.EP.room n cap in
    L.chain_exact ep [] B.empty f.EP.room n cap (f.EP.chains name);
    if x.N.outcome = N.Running then (
      assert (LD.matches x rd');
      chain_post_at g rd r.V.ticks ep [] B.empty f.EP.room n cap rd')
  | V.VerifyCV ->
    leaf_key ep;
    verify_at s bs f fuel tail () ep h input cap work;
    let x = E.client_p256_cv ep [] B.empty n cap in
    cv_view ep [] B.empty n cap;
    if x.N.outcome = N.Running then (
      assert (LD.matches x rd');
      cv_post_at g rd r.V.ticks ep [] B.empty n cap rd')

// Predicted public outcomes of the covered local checks, computed from the
// endpoint parameters' executable verifiers.

module Enc = Atlas.KeySchedule.Encoding
module Prefix = Atlas.KeySchedule.ActivePrefix
module SigV = Atlas.KeySchedule.ClientSignature

let cv_check (#pub:N.public_setup) (#time:SZ.t) (#m:nat) (f:EP.parameters pub time m)
  (leaf:B.bytes) (pre:View.projection) : option bool =
  match pre.View.evidence.View.signature with
  | None -> None
  | Some cv ->
    let sg = Sem.certificateVerify_signature_bytes cv in
    let n = 8 + B.length sg in
    let tr = pre.View.transcript in
    if B.length sg <= Prefix.signature_limit && n <= B.length tr && B.length tr <= Limit.limit then
      Some (Sem.certificateVerify_scheme cv = T.Ecdsa_secp256r1_sha256 &&
        f.EP.signature.Sig.verify (Enc.from_bytes leaf)
          (f.EP.cv_input (Enc.from_bytes (B.take (B.length tr - n) tr))) (Enc.from_bytes sg))
    else None

let status (#pub:N.public_setup) (#time:SZ.t) (#m:nat) (f:EP.parameters pub time m)
  (name:T.hostname) (t:RS.tools) (rd:V.result) : option N.status =
  match post t (f.EP.profiles name) rd with None -> None | Some _ ->
  match rd.V.projection with None -> None | Some view ->
  match V.prepare rd.V.pc view rd.V.physical' rd.V.ahead' with None -> None | Some r ->
  match r.V.operation with
  | V.ValidateChain ->
    if B.length name <= f.EP.names
    then Some (if L.check_chain (f.EP.chains name) r.V.pre then N.Running else N.Failure) else None
  | V.VerifyCV ->
    (match leaf_of r.V.pre with
     | None -> None
     | Some leaf -> match cv_check f leaf r.V.pre with
       | None -> None | Some ok -> Some (if ok then N.Running else N.Failure))
  | _ -> None

private let cv_passes (#pub:N.public_setup) (#time:SZ.t) (f:EP.parameters pub time Limit.limit)
  (ep:E.local) (ok:bool) :
  Lemma (requires Reach.connection_state_consistent ep.E.conn /\
      ep.E.conn.CS.cs_model.CS.model_control == CS.ControlHandshaking CS.HsCertificateVerifyReceived /\
      Some? ep.E.conn.CS.cs_model.CS.model_handshake.CS.hs_validated_peer /\
      (let leaf = (Some?.v ep.E.conn.CS.cs_model.CS.model_handshake.CS.hs_validated_peer).X.leaf_public_key in
       B.length leaf <= f.EP.leaf_bound /\ C.credential_signature_scheme leaf == T.Ecdsa_secp256r1_sha256 /\
       cv_check f leaf (View.view ep.E.conn) == Some ok))
    (ensures ok <==> CVStep.passes ep.E.conn) =
  let hs = ep.E.conn.CS.cs_model.CS.model_handshake in
  Origin.reachable ep.E.conn;
  let Some peer = hs.CS.hs_validated_peer in let leaf = peer.X.leaf_public_key in
  let Some cv = hs.CS.hs_certificate_verify in
  eliminate exists (p:X.peer_identity) (tt:B.bytes) (cv':TLS13.Wire.Generated.CertificateVerify.certificateVerify).
    hs.CS.hs_validated_peer == Some p /\ Origin.validated ep.E.conn.CS.cs_model.CS.model_config p /\
    hs.CS.hs_certificate_verify == Some cv' /\ hs.CS.hs_transcript == Origin.cv_transcript tt cv' /\
    hs.CS.hs_buffers.CS.hb_certificate_verify_input == Some (Prefix.input_spec tt <: B.bytes)
  with (
    let wire = TLS13.Wire.Spec.serialize_handshake (TLS13.Messages.CertificateVerify cv) in
    TLS13.Impl.Server.Send.lemma_serialize_handshake_certificate_verify_len cv;
    FStar.Seq.Properties.append_slices tt wire;
    let sg = Sem.certificateVerify_signature_bytes cv in
    let tr = hs.CS.hs_transcript in
    assert (B.take (B.length tr - (8 + B.length sg)) tr == tt);
    Enc.bytes_inverse tt;
    let input : B.bytes = Prefix.input_spec tt in
    assert (f.EP.cv_input (Enc.from_bytes tt) == Enc.from_bytes input);
    SigV.correspondence f.EP.leaf_bound 130 Prefix.signature_limit f.EP.signature.Sig.verify leaf input sg)

// The prediction is the native outcome.
let predicted (#pub:N.public_setup) (#time:SZ.t) (#count:pos)
  (s:Prov.provisioning count) (bs:list (Alias.binding s))
  (f:EP.parameters pub time Limit.limit{Cert.wire_bound <= f.EP.leaf_bound /\ host_bound <= f.EP.names})
  (fuel:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (t:RS.tools) (g:J.reading) (rd:V.result) (ep:E.local{RS.held g rd ep /\
    g.J.profile == f.EP.profiles ep.E.conn.CS.cs_model.CS.model_config.CS.config_server_name})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) (st:N.status) :
  Lemma (requires status f ep.E.conn.CS.cs_model.CS.model_config.CS.config_server_name t rd == Some st)
    (ensures exists (x:N.quantum E.local N.Client (B.length input) cap).
      (EP.kernel s bs f fuel tail ()).N.drive N.Client ep h input cap work == D.Return x /\ x.N.outcome == st) =
  J.prepared_at g rd ep;
  J.enabled_at g rd ep 0 0;
  let name = ep.E.conn.CS.cs_model.CS.model_config.CS.config_server_name in
  let Some r = V.prepare rd.V.pc (View.view ep.E.conn) rd.V.physical' rd.V.ahead' in
  let n = B.length input in
  match r.V.operation with
  | V.ValidateChain ->
    validate_at s bs f fuel tail () ep h input cap work;
    L.chain_exact ep [] B.empty f.EP.room n cap (f.EP.chains name)
  | V.VerifyCV ->
    leaf_key ep;
    verify_at s bs f fuel tail () ep h input cap work;
    let Some leaf = leaf_of r.V.pre in
    let Some ok = cv_check f leaf r.V.pre in
    cv_passes f ep ok
