module Atlas.KeySchedule.ActivePairLocalDrive

module S = Atlas.KeySchedule.ActivePairReaderState
module V = Atlas.KeySchedule.ActivePairReceiveState
module L = Atlas.KeySchedule.ActivePairClientChecks
module K = Atlas.KeySchedule.ActiveClientClock
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module P = Atlas.KeySchedule.ActivePrefix
module Cert = Atlas.KeySchedule.ClientCertificate
module RT = TLS13.Crypto.RandomTrace
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module Raw = TLS13.Crypto.RawKey
module X = TLS13.X509.Spec
module CT = TLS13.Impl.Client.Types
module Client = TLS13.Impl.Client

#set-options "--z3rlimit 10"

type drive (x:L.local) = r:S.reader{r.pre == V.view x.conn /\ r.physical == x.physical /\
  r.ahead == x.ahead /\ x.pc == E.Client (K.Tick r.ticks)}

let matches (#n #cap:nat) (q:N.quantum E.local N.Client n cap) (post:S.result) =
  q.consumed == 0 /\ q.emitted == B.empty /\ q.draws == [] /\ q.milestones == [] /\ q.attempts == [] /\
  post.physical' == q.local'.physical /\ post.ahead' == q.local'.ahead /\
  q.local'.pc == E.Client post.pc /\ K.public_status post.pc == q.outcome /\
  post.projection == Some (V.view q.local'.conn)

let chain (x:L.local) (r:drive x) (hist:RT.trace) (network:B.bytes{
    Client.local_action_enabled x.conn (B.length network) 0 CT.LocalValidateCertificate})
  (capacity:nat{capacity <= TLS13.Impl.ConnectionState.Bounds.max_public_key_len}) (n cap:nat)
  (checks:L.checks{let cfg = x.conn.cs_model.model_config in
    Cert.realizes Cert.wire_bound Cert.wire_bound cfg.config_server_name cfg.config_trust_store.anchors
      cfg.config_validation_time.seconds_since_epoch capacity checks.chain_verifier}) :
  Lemma (S.select_operation (K.Tick r.ticks) r.pre == Some (S.ValidateChain,r.ticks) /\
    matches (E.client_chain x hist network capacity n cap) (S.validate_chain r checks)) =
  L.chain_exact x hist network capacity n cap checks.chain_verifier;
  match L.check_chain checks.chain_verifier r.pre with | true | false -> ()

let signature (x:L.local) (r:drive x) (hist:RT.trace) (network:B.bytes{
    Client.local_action_enabled x.conn (B.length network) 0 CT.LocalVerifyCertificateSignature})
  (n cap:nat) (point:N.point) (checks:L.checks{
    C.certificate_raw_public_key checks.credential == Some (Raw.RawP256 point) /\
    (forall t. checks.cv_input t == P.input_spec t) /\
    Atlas.KeySchedule.ClientSignature.realizes (B.length checks.credential) 130 P.signature_limit checks.signature_verifier}) :
  Lemma (requires forall peer. Atlas.KeySchedule.ActiveClientOrigin.validated x.conn.cs_model.model_config peer ==>
      C.certificate_raw_public_key peer.X.leaf_public_key == Some (Raw.RawP256 point))
    (ensures (S.select_operation (K.Tick r.ticks) r.pre == Some (S.VerifyCV,r.ticks) /\
      C.credential_signature_scheme (Some?.v x.conn.cs_model.model_handshake.hs_validated_peer).X.leaf_public_key ==
        TLS13.Types.Ecdsa_secp256r1_sha256 /\
      matches (E.client_p256_cv x hist network n cap) (S.verify_cv r checks))) =
  L.cv_exact x hist network n cap point checks.credential checks.cv_input checks.signature_verifier;
  match L.check_cv checks.credential checks.cv_input checks.signature_verifier r.pre with | true | false -> ()

let probe (x:L.local) (r:drive x) (hist:RT.trace) (network n cap:nat) :
  Lemma (requires FStar.SizeT.fits r.ticks /\ S.passive r.pre.meta.control)
    (ensures (Atlas.KeySchedule.ActiveClientProbe.idle x.conn network /\
      S.select_operation (K.Tick r.ticks) r.pre == Some (S.ProbeRead,r.ticks) /\
      matches (E.client_probe x hist network n cap) (S.probe r))) =
  S.probe_enabled x.conn network

let probe_after_install (x:L.local) (r:drive x) (hist:RT.trace) (network n cap:nat) :
  Lemma (requires FStar.SizeT.fits r.ticks /\
      r.pre.meta.control == TLS13.Spec.StateMachine.ControlHandshaking TLS13.Spec.StateMachine.HsServerHelloReceived /\
      r.pre.meta.traffic_present /\ Some? x.conn.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic /\
      Some? x.conn.cs_model.model_handshake.hs_keys.ks_handshake_secret)
    (ensures (Atlas.KeySchedule.ActiveClientProbe.idle x.conn network /\
      S.select_operation (K.Tick r.ticks) r.pre == Some (S.ProbeRead,r.ticks) /\
      matches (E.client_probe x hist network n cap) (S.probe r))) =
  introduce forall kind. ~(Client.local_action_enabled x.conn network 0 kind) with
    (match kind with
     | CT.LocalStartHandshake | CT.LocalSendClientHello | CT.LocalDeriveSharedSecret
     | CT.LocalInstallClientHandshakeTrafficKeys | CT.LocalInstallServerHandshakeTrafficKeys
     | CT.LocalValidateCertificate | CT.LocalVerifyCertificateSignature | CT.LocalVerifyFinished
     | CT.LocalInstallClientApplicationTrafficKeys | CT.LocalInstallServerApplicationTrafficKeys
     | CT.LocalSendClientFinished | CT.LocalSendKeyUpdate | _ -> ())

module Cmt = Atlas.KeySchedule.ActivePairClientCommit
module Chron = Atlas.KeySchedule.ActiveChronology
module I = Atlas.KeySchedule.ActivePairInterleaving
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module T = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module F = Atlas.KeySchedule.ActiveFinishedInstall
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished

let resume_exact (#s #db:Type0) (#h:F.handle) (#alg:C.aead_alg)
  (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat)
  (st:Chron.state E.local) (u:N.world E.local{I.agrees (Mask.pair client server) (Mon.erase st.world) u})
  (cell:N.cell E.local{st.world.at client == Some cell /\ cell.live /\ cell.side == N.Client})
  (offered:nat) (cap:nat{cap <= st.world.output_left})
  (q:N.quantum E.local N.Client (min offered (B.length cell.pending)) cap) (post:S.result{matches q post})
  (resume:S.result -> I.boundary E.local -> s) (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce)
  (go:s -> R.program h) (handler:R.handler h db) (store:db) (tag:Mac.word -> Mac.word) (seen:list Mac.word) :
  Lemma (Some? (u.at client) /\
    (let shadow = Cmt.commit b client blank u (Some?.v (u.at client)) offered cap 0 (K.public_status post.pc) in
     let cont = Wait.clean (resume post) in
     let wait = Wait.turn #E.local #s #h #alg client server blank b k a remaining shadow cont in
     let native = Chron.driven k st client cell (min offered (B.length cell.pending)) cap
       (min b.per_drive u.work_left) (N.Drive client offered cap) q in
     R.run (T.advance hash key iv wait go) handler store tag seen ==
       Atlas.KeySchedule.ActiveGhostScore.expect (I.until (Mask.pair client server) b k a remaining native.world)
         (Wait.score client server blank cont go handler store tag seen))) =
  Cmt.frame client server b k st u blank cell offered cap q;
  let native = Chron.driven k st client cell (min offered (B.length cell.pending)) cap
    (min b.per_drive u.work_left) (N.Drive client offered cap) q in
  let shadow = Cmt.commit b client blank u (Some?.v (u.at client)) offered cap 0 (K.public_status post.pc) in
  Wait.clean_exact client server blank b k a remaining native.world shadow (resume post) hash key iv go handler store tag seen

open FStar.Real
module Await = Atlas.KeySchedule.ActivePairAwaitReport
module J = Atlas.KeySchedule.ActivePairJournalCut
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Score = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module Later = Atlas.KeySchedule.ActivePairLaterDrive
module Hist = Atlas.KeySchedule.ActivePairControllerHistory
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Proj = Atlas.KeySchedule.ActiveTraceProjection

let compare (#s #db:Type0) (#h:F.handle) (#alg:C.aead_alg)
  (client server:N.sid{client <> server}) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (i j:nat{i < j}) (remaining:nat)
  (st:Chron.state E.local{Await.waiting client i j st /\ j < FStar.List.Tot.length st.past})
  (u:N.world E.local{I.agrees (Mask.pair client server) (Mon.erase st.world) u})
  (cell:N.cell E.local{st.world.at client == Some cell /\ cell.live /\ cell.side == N.Client})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (r:S.reader) (checks:L.checks)
  (q:N.quantum E.local N.Client (min offered (B.length cell.pending)) cap)
  (post:S.result{S.local_post r checks == Some post /\ matches q post})
  (resume:S.result -> I.boundary E.local -> s) (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce)
  (go:s -> R.program h) (handler:R.handler h db) (store:db) (tag:Mac.word -> Mac.word) (seen:list Mac.word) :
  Lemma (requires (let n = min offered (B.length cell.pending) in
    let native = Chron.driven k st client cell n cap (min b.per_drive st.world.work_left) (N.Drive client offered cap) q in
    Hist.covered h st.past seen /\ Peer.issued server j h (Proj.trace E.project st.past) /\
    (q.outcome == N.Running ==> Later.smaller_drives client server i j h seen b k a hash remaining native
      (Wait.score client server blank (Wait.clean (resume post)) go handler store tag seen))))
    (ensures (Some? (u.at client) /\
      (let shadow = Cmt.commit b client blank u (Some?.v (u.at client)) offered cap 0 (K.public_status post.pc) in
       let wait = Wait.turn #E.local #s #h #alg client server blank b k a remaining shadow (Wait.clean (resume post)) in
       let native = Chron.driven k st client cell (min offered (B.length cell.pending)) cap
         (min b.per_drive st.world.work_left) (N.Drive client offered cap) q in
       Score.probability (Chron.run b k a remaining native) (Hit.hit hash (i,j)) <=.
         R.run (T.advance hash key iv wait go) handler store tag seen))) =
  let n = min offered (B.length cell.pending) in let work = min b.per_drive st.world.work_left in
  let native = Chron.driven k st client cell n cap work (N.Drive client offered cap) q in
  resume_exact client server blank b k a remaining st u cell offered cap q post resume hash key iv go handler store tag seen;
  Await.silent_client client i j b k a hash remaining st cell offered cap q;
  if q.outcome == N.Running then (
    let cont = Wait.clean (resume post) in let value = Wait.score client server blank cont go handler store tag seen in
    let positive (w:N.world E.local) : Lemma (0.0R <=. value (I.Ended w)) =
      R.range (go (Wait.red client server blank cont (I.Ended w))) handler store tag seen in
    FStar.Classical.forall_intro positive;
    Later.carry server j h seen st.past (Atlas.KeySchedule.ActiveCut.Ran client cell (B.take n cell.pending) cap work q);
    Later.recursive client server i j h seen b k a hash remaining native value;
    Await.drives client (Mask.pair client server) i j hash b k a remaining native value)
  else (
    let shadow = Cmt.commit b client blank u (Some?.v (u.at client)) offered cap 0 (K.public_status post.pc) in
    let wait = Wait.turn #E.local #s #h #alg client server blank b k a remaining shadow (Wait.clean (resume post)) in
    R.range (T.advance hash key iv wait go) handler store tag seen)
