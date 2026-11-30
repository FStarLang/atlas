module Atlas.KeySchedule.ActiveAppClientCoverage

// The read simulator covers every drive of a held reader state, under one
// configuration premise: every peer the client's trust store validates for
// its server name has a P-256 leaf key (the classical kernel verifies only
// ECDSA P-256 signatures). The server name fits the dispatcher's name table
// (RL.host_bound) by reachability (ActiveClientNameBound), for every name the
// attacker starts a session for. Under the premise no reachable drive escapes
// the simulator (Keyed.covering).

module Keyed = Atlas.KeySchedule.ActiveAppClientKeyed
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module V = Atlas.KeySchedule.ActivePairReaderState
module J = Atlas.KeySchedule.ActivePairJointState
module View = Atlas.KeySchedule.ActivePairReceiveState
module RS = Atlas.KeySchedule.ActiveAppReadSim
module RL = Atlas.KeySchedule.ActiveAppReadLocal
module RW = Atlas.KeySchedule.ActiveAppReadWait
module Origin = Atlas.KeySchedule.ActiveClientOrigin
module PeerBound = Atlas.KeySchedule.ActiveClientPeerBound
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module CS = TLS13.Spec.StateMachine
module X = TLS13.X509.Spec
module C = TLS13.Crypto.Spec
module T = TLS13.Types
module B = TLS13.Bytes
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Limit = Atlas.KeySchedule.ActiveTranscriptBounds
module CVB = Atlas.KeySchedule.ActiveClientCVBound

#set-options "--z3rlimit 40 --fuel 1 --ifuel 1"

let p256_pki (cfg:CS.connection_config) : prop =
  forall (peer:X.peer_identity). Origin.validated cfg peer ==>
    C.credential_signature_scheme peer.X.leaf_public_key == T.Ecdsa_secp256r1_sha256

let premises (p:U.profile) : prop = p256_pki p.U.cfg

// The certificate check at a held CertificateVerifyReceived state passes the
// simulator's local guard.
private let verify_leaf (g:J.reading) (rd:V.result) (ep:Ep.local{RS.held g rd ep}) :
  Lemma (requires p256_pki g.J.profile.U.cfg /\
      ep.Ep.conn.CS.cs_model.CS.model_control == CS.ControlHandshaking CS.HsCertificateVerifyReceived)
    (ensures (match RL.leaf_of (View.view ep.Ep.conn) with
      | Some leaf -> B.length leaf <= Atlas.KeySchedule.ClientCertificate.wire_bound /\
        C.credential_signature_scheme leaf == T.Ecdsa_secp256r1_sha256
      | None -> False)) =
  Origin.reachable ep.Ep.conn; PeerBound.reachable ep.Ep.conn;
  RL.leaf_key ep

let drive (p:U.profile{premises p}) (t:RS.tools) (g:J.reading) (r:V.result) (ep:Ep.local)
  (q:B.bytes) (offered:nat) :
  Lemma (requires g.J.profile == p /\ RS.held g r ep)
    (ensures not (Keyed.uncovered t p g.J.alg g.J.ks r q offered)) =
  J.prepared_at g r ep;
  Atlas.KeySchedule.ActiveClientNameBound.named ep.Ep.conn;
  let Some rr = V.prepare r.V.pc (View.view ep.Ep.conn) r.V.physical' r.V.ahead' in
  match rr.V.operation with
  | V.VerifyCV -> verify_leaf g r ep
  | _ -> ()

let covering (p:U.profile{premises p}) : Lemma (Keyed.covering p) =
  introduce forall (t:RS.tools) (g:J.reading) (r:V.result) (ep:Ep.local) (q:B.bytes) (offered:nat).
    (g.J.profile == p /\ RS.held g r ep) ==> not (Keyed.uncovered t p g.J.alg g.J.ks r q offered)
  with introduce _ ==> _ with drive p t g r ep q offered

// A passing local check is also predicted by the dispatcher's executable
// verifiers: the name fits the chain table and the CertificateVerify fits the
// signature check's bounds (ActiveClientCVBound).
let status (#pub:Atlas.KeySchedule.ActiveHandshake.public_setup) (#time:FStar.SizeT.t)
  (f:EP.parameters pub time Limit.limit{RL.host_bound <= f.EP.names})
  (name:T.hostname) (t:RS.tools) (g:J.reading) (r:V.result) (ep:Ep.local{RS.held g r ep}) :
  Lemma (requires g.J.profile == f.EP.profiles name /\ premises (f.EP.profiles name) /\ Some? (RL.post t (f.EP.profiles name) r))
    (ensures Some? (RL.status f name t r)) =
  J.prepared_at g r ep;
  let Some rr = V.prepare r.V.pc (View.view ep.Ep.conn) r.V.physical' r.V.ahead' in
  match rr.V.operation with
  | V.VerifyCV -> verify_leaf g r ep; CVB.received ep.Ep.conn
  | _ -> ()
