module Atlas.KeySchedule.ActivePairJointState

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module J = Atlas.KeySchedule.ActivePairJournalCut
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Cut = Atlas.KeySchedule.ActiveCut
module S = Atlas.KeySchedule.ActivePairClientSetup
module O = Atlas.KeySchedule.ActivePairOfferWait
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module Keys = Atlas.KeySchedule.ActivePairSetupInstall
module P = Atlas.KeySchedule.ClientInstallationPrefix
module CK = Atlas.KeySchedule.ActivePairClientKeys
module R = Atlas.KeySchedule.ActivePairReaderState
module RR = Atlas.KeySchedule.ActivePairReaderRoom
module View = Atlas.KeySchedule.ActivePairReceiveState
module K = Atlas.KeySchedule.ActiveClientClock
module W = Atlas.KeySchedule.ActivePairWriterState
module Room = Atlas.KeySchedule.ActivePairWriterRoom
module Tail = Atlas.KeySchedule.ActivePairServerTail
module Src = Atlas.KeySchedule.ActiveAuthBranches
module H = Atlas.KeySchedule.ActiveFinishedInstall
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module Rec = TLS13.Record.Spec
module Reach = TLS13.Spec.StateMachine.Reachability
module L = FStar.List.Tot
module SZ = FStar.SizeT
module Client = TLS13.Impl.Client
module CT = TLS13.Impl.Client.Types
module Siblings = Atlas.KeySchedule.ActiveSiblingRecords
module Traffic = Atlas.KeySchedule.ActiveTrafficFinished
module Opener = Atlas.KeySchedule.ActiveClientRecord
module Ingress = Atlas.KeySchedule.ActiveClientIngress
module LD = Atlas.KeySchedule.ActivePairLocalDrive
module RT = TLS13.Crypto.RandomTrace

noeq type issued = {
  client:N.sid; server:id:N.sid{id <> client};
  client_point:option N.point; server_point:option N.point;
  profile:U.profile; src:Src.source; handle:H.handle; raw:B.bytes;
  alg:C.aead_alg; kc:C.secret; ks:C.secret; ingress:Tail.ingress
}

let origin (g:issued) (st:CS.connection_state) =
  P.pending st /\ Keys.projection g.profile.cfg g.raw st /\ st.cs_model.model_config == g.profile.cfg /\
  CS.negotiated_aead_alg st.cs_model.model_handshake == g.alg /\
  CK.material st CS.TrafficWrite == g.kc /\ CK.material st CS.TrafficRead == g.ks

// The part of a pair the installed client reader depends on: its profile and
// handshake traffic secrets. Shared by the pair model and the per-session
// application replay, which has no pair.
noeq type reading = { profile:U.profile; alg:C.aead_alg; kc:C.secret; ks:C.secret }
let reader (g:issued) : reading = {profile=g.profile;alg=g.alg;kc=g.kc;ks=g.ks}

let installed_at (g:reading) (rd:R.result) (ep:E.local) =
  let st = ep.conn in let keys = st.cs_model.model_handshake.hs_keys in
  Reach.connection_state_consistent st /\ E.synchronized ep /\ st.cs_model.model_config == g.profile.cfg /\
  RR.reading st.cs_model.model_control /\ ep.pc == E.Client rd.pc /\ rd.projection == Some (View.view st) /\
  rd.physical' == ep.physical /\ rd.ahead' == ep.ahead /\
  (match rd.pc with | K.Read t | K.Tick t | K.Drain t -> SZ.fits t | K.Stop _ -> False) /\
  st.cs_model.model_record.record_read.epoch == Rec.Handshake /\ st.cs_model.model_record.record_read.alg == g.alg /\
  keys.ks_server_handshake_traffic == Some (CS.traffic_key_material_for_secret g.alg g.ks) /\
  keys.ks_client_handshake_traffic == Some (CS.traffic_key_material_for_secret g.alg g.kc) /\ Some? keys.ks_handshake_secret

let installed (g:issued) (rd:R.result) (ep:E.local) = installed_at (reader g) rd ep

let probed (g:issued) (st:CS.connection_state{origin g st}) (ticks:pos{SZ.fits ticks})
  (physical:B.bytes) (ahead:R.pending) (ep:E.local) :
  Lemma (requires Keys.next g.profile.cfg g.raw st
    (S.Installed (S.installed g.profile.cfg g.raw (K.Read ticks) physical ahead)) ep N.Running)
    (ensures (let rd = S.installed g.profile.cfg g.raw (K.Read ticks) physical ahead in
      installed g rd ep /\ R.sequence_bound 0 rd)) =
  P.state_frame st 2;
  P.completed_keys st

// The installed reader of a key-schedule origin, without a pair.
let origin_reading (p:U.profile) (st:CS.connection_state{P.pending st}) : GTot reading =
  {profile=p;alg=CS.negotiated_aead_alg st.cs_model.model_handshake;
   kc=CK.material st CS.TrafficWrite;ks=CK.material st CS.TrafficRead}

let probed_at (p:U.profile) (raw:B.bytes)
  (st:CS.connection_state{P.pending st /\ Keys.projection p.cfg raw st /\ st.cs_model.model_config == p.cfg})
  (ticks:pos{SZ.fits ticks}) (physical:B.bytes) (ahead:R.pending) (ep:E.local) :
  Lemma (requires Keys.next p.cfg raw st (S.Installed (S.installed p.cfg raw (K.Read ticks) physical ahead)) ep N.Running)
    (ensures (let rd = S.installed p.cfg raw (K.Read ticks) physical ahead in
      installed_at (origin_reading p st) rd ep /\ R.sequence_bound 0 rd)) =
  P.state_frame st 2;
  P.completed_keys st

let prepared_at (g:reading) (rd:R.result) (ep:E.local{installed_at g rd ep}) :
  Lemma (match R.prepare rd.pc (View.view ep.conn) rd.physical' rd.ahead' with
    | None -> False
    | Some r -> SZ.fits r.ticks /\ r.pre == View.view ep.conn /\
      r.physical == ep.physical /\ r.ahead == ep.ahead /\
      R.select_operation rd.pc r.pre == Some (r.operation,r.ticks)) =
  RR.room ep.conn;
  match rd.pc with
  | K.Stop _ -> false_elim ()
  | K.Drain t -> RR.prepare ep rd R.LocalDrain t
  | K.Read t -> RR.prepare ep rd R.NetworkRead t
  | K.Tick t ->
    (match ep.conn.cs_model.model_control with
    | CS.ControlHandshaking CS.HsCertificateReceived -> RR.prepare ep rd R.ValidateChain t
    | CS.ControlHandshaking CS.HsCertificateVerifyReceived -> RR.prepare ep rd R.VerifyCV t
    | CS.ControlHandshaking CS.HsServerHelloReceived
    | CS.ControlHandshaking CS.HsEncryptedExtensionsReceived
    | CS.ControlHandshaking CS.HsCertificateValidated
    | CS.ControlHandshaking CS.HsCertificateVerifyVerified -> RR.prepare ep rd R.ProbeRead t
    | _ -> false_elim ())

let enabled_at (g:reading) (rd:R.result) (ep:E.local{installed_at g rd ep}) (net:nat) (cert:nat{
  cert <= TLS13.Impl.ConnectionState.Bounds.max_public_key_len}) :
  Lemma (match R.prepare rd.pc (View.view ep.conn) rd.physical' rd.ahead' with
  | None -> False | Some r -> match r.operation with
    | R.ValidateChain -> Client.local_action_enabled ep.conn net cert CT.LocalValidateCertificate
    | R.VerifyCV -> Client.local_action_enabled ep.conn net cert CT.LocalVerifyCertificateSignature
    | R.NetworkRead -> E.reads ep
    | R.ProbeRead -> Atlas.KeySchedule.ActiveClientProbe.idle ep.conn net /\
        TLS13.Impl.Client.HandshakeTrace.Workflow.handshake_read_allowed ep.conn
    | R.LocalDrain -> ep.pc == E.Client (K.Drain r.ticks)) =
  prepared_at g rd ep;
  Atlas.KeySchedule.ActiveClientOrigin.reachable ep.conn;
  match rd.pc with
  | K.Tick t ->
    (match ep.conn.cs_model.model_control with
     | CS.ControlHandshaking CS.HsCertificateReceived | CS.ControlHandshaking CS.HsCertificateVerifyReceived -> ()
     | CS.ControlHandshaking CS.HsServerHelloReceived ->
       introduce forall kind. ~(Client.local_action_enabled ep.conn net 0 kind) with
         (match kind with
          | CT.LocalStartHandshake | CT.LocalSendClientHello | CT.LocalDeriveSharedSecret
          | CT.LocalInstallClientHandshakeTrafficKeys | CT.LocalInstallServerHandshakeTrafficKeys
          | CT.LocalValidateCertificate | CT.LocalVerifyCertificateSignature | CT.LocalVerifyFinished
          | CT.LocalInstallClientApplicationTrafficKeys | CT.LocalInstallServerApplicationTrafficKeys
          | CT.LocalSendClientFinished | CT.LocalSendKeyUpdate | _ -> ())
     | CS.ControlHandshaking CS.HsEncryptedExtensionsReceived
     | CS.ControlHandshaking CS.HsCertificateValidated
     | CS.ControlHandshaking CS.HsCertificateVerifyVerified -> R.probe_enabled ep.conn net
     | _ -> false_elim ())
  | K.Drain _ | K.Read _ -> ()
  | K.Stop _ -> false_elim ()

let prepared (g:issued) (rd:R.result) (ep:E.local{installed g rd ep}) :
  Lemma (match R.prepare rd.pc (View.view ep.conn) rd.physical' rd.ahead' with
    | None -> False
    | Some r -> SZ.fits r.ticks /\ r.pre == View.view ep.conn /\
      r.physical == ep.physical /\ r.ahead == ep.ahead /\
      R.select_operation rd.pc r.pre == Some (r.operation,r.ticks)) = prepared_at (reader g) rd ep

let enabled (g:issued) (rd:R.result) (ep:E.local{installed g rd ep}) (net:nat) (cert:nat{
  cert <= TLS13.Impl.ConnectionState.Bounds.max_public_key_len}) :
  Lemma (match R.prepare rd.pc (View.view ep.conn) rd.physical' rd.ahead' with
  | None -> False | Some r -> match r.operation with
    | R.ValidateChain -> Client.local_action_enabled ep.conn net cert CT.LocalValidateCertificate
    | R.VerifyCV -> Client.local_action_enabled ep.conn net cert CT.LocalVerifyCertificateSignature
    | R.NetworkRead -> E.reads ep
    | R.ProbeRead -> Atlas.KeySchedule.ActiveClientProbe.idle ep.conn net /\
        TLS13.Impl.Client.HandshakeTrace.Workflow.handshake_read_allowed ep.conn
    | R.LocalDrain -> ep.pc == E.Client (K.Drain r.ticks)) = enabled_at (reader g) rd ep net cert

let opening (g:issued) (rd:R.result) (ep:E.local{installed g rd ep}) (limit:nat)
  (ops:(nat -> Siblings.operation g.alg (option Opener.opened)){
    forall seq. seq <= limit ==> ops seq == Siblings.open_record g.alg seq Ingress.capacity}) :
  Lemma (requires R.sequence_bound limit rd)
    (ensures (let reader = ep.conn.cs_model.model_record.record_read in
      Opener.opens Ingress.capacity reader
        (ops reader.seq (Traffic.native g.alg g.ks Traffic.RecordKey) (Traffic.native g.alg g.ks Traffic.RecordIV)))) =
  Siblings.client_reader ep.conn

let chain_post (g:issued) (rd:R.result) (t:pos{rd.pc == K.Tick t})
  (ep:E.local{installed g rd ep}) (hist:RT.trace)
  (net:B.bytes{Client.local_action_enabled ep.conn (B.length net) 0 CT.LocalValidateCertificate})
  (capacity:nat{capacity <= TLS13.Impl.ConnectionState.Bounds.max_public_key_len}) (n cap:nat)
  (post:R.result{LD.matches (E.client_chain ep hist net capacity n cap) post}) :
  Lemma (let q = E.client_chain ep hist net capacity n cap in q.outcome == N.Running ==>
    installed g post q.local' /\ R.sequence_bound ep.conn.cs_model.model_record.record_read.seq post) =
  if Atlas.KeySchedule.ActiveClientChainStep.checked ep.conn capacity then () else ()

let cv_post (g:issued) (rd:R.result) (t:pos{rd.pc == K.Tick t})
  (ep:E.local{installed g rd ep}) (hist:RT.trace)
  (net:B.bytes{Client.local_action_enabled ep.conn (B.length net) 0 CT.LocalVerifyCertificateSignature /\
    C.credential_signature_scheme (Some?.v ep.conn.cs_model.model_handshake.hs_validated_peer).TLS13.X509.Spec.leaf_public_key ==
      TLS13.Types.Ecdsa_secp256r1_sha256}) (n cap:nat)
  (post:R.result{LD.matches (E.client_p256_cv ep hist net n cap) post}) :
  Lemma (let q = E.client_p256_cv ep hist net n cap in q.outcome == N.Running ==>
    installed g post q.local' /\ R.sequence_bound ep.conn.cs_model.model_record.record_read.seq post) =
  if Atlas.KeySchedule.ActiveClientCVStep.passes ep.conn then () else ()

let probe_post (g:issued) (rd:R.result) (t:pos{rd.pc == K.Tick t})
  (ep:E.local{installed g rd ep}) (hist:RT.trace)
  (net:nat{Atlas.KeySchedule.ActiveClientProbe.idle ep.conn net}) (n cap:nat)
  (post:R.result{LD.matches (E.client_probe ep hist net n cap) post}) :
  Lemma (let q = E.client_probe ep hist net n cap in q.outcome == N.Running ==>
    installed g post q.local' /\ R.sequence_bound ep.conn.cs_model.model_record.record_read.seq post) = ()

let pending (g:issued) (pc:S.cursor) (rd:R.result) (ep:E.local) : prop =
  match pc with
  | S.Offer v -> U.aligned g.profile v ep /\ S.resume g.raw v == Some pc
  | S.Keys S.Derive _ _ _ -> exists (v:O.local). O.Received? v.progress /\
      U.aligned g.profile v ep /\ S.resume g.raw v == Some pc
  | S.Keys phase ticks physical ahead -> exists (st:CS.connection_state).
      origin g st /\ Keys.aligned st phase ticks physical ahead ep
  | S.Installed r -> installed g r ep
  | S.Closed -> False

let key_successor (g:issued) (st:CS.connection_state{origin g st}) (rd:R.result)
  (phase:S.phase) (ticks:pos{SZ.fits ticks}) (physical:B.bytes) (ahead:R.pending) (ep:E.local) :
  Lemma (requires (let pc,status = S.key_next g.profile.cfg g.raw phase ticks physical ahead in
    Keys.next g.profile.cfg g.raw st pc ep status))
    (ensures (let pc,status = S.key_next g.profile.cfg g.raw phase ticks physical ahead in
      status == N.Running ==> pending g pc rd ep /\
      (match pc with | S.Installed r -> R.sequence_bound 0 r | _ -> True))) =
  let aligned (p:S.phase{p <> S.Derive}) (n:pos) :
    Lemma (Keys.aligned st p n physical ahead ep ==> pending g (S.Keys p n physical ahead) rd ep) =
    if Keys.aligned st p n physical ahead ep then
      introduce exists (s:CS.connection_state). origin g s /\ Keys.aligned s p n physical ahead ep with st and () in
  match phase with
  | S.Probe -> probed g st ticks physical ahead ep
  | S.Install n -> aligned (S.DrainKeys (n+1)) ticks
  | S.Derive -> aligned (S.DrainKeys 0) ticks
  | S.DrainKeys n -> if ticks > 1 then aligned (if n < 2 then S.Install n else S.Probe) (ticks-1)

let client_at (g:issued) (pre:option S.cursor) (rd:R.result) (st:T.state E.local) : prop =
  match J.last g.client st with | Some (N.Client,pt,ep,live) ->
    pt == g.client_point /\ (live ==> (match pre with | Some pc -> pending g pc rd ep | None -> installed g rd ep))
  | _ -> False

let server_at (g:issued) (w:W.progress) =
  Room.recorded g.server g.server_point (Room.active g.src g.alg g.kc g.ks g.handle g.ingress w)

let client_selected (g:issued) (pre:option S.cursor) (rd:R.result)
  (st:T.state E.local{client_at g pre rd st})
  (c:N.cell E.local{st.world.at g.client == Some c /\ c.live}) :
  Lemma (c.side == N.Client /\ c.intended == g.client_point /\
    (match pre with | Some pc -> pending g pc rd c.local | None -> installed g rd c.local)) =
  assert (Chain.slot st.world st.past g.client);
  match J.last g.client st with | Some (N.Client,_,_,_) -> () | _ -> false_elim ()

let sequence (pre:option S.cursor) (rd:R.result) (n:nat) =
  match pre with | None -> R.sequence_bound n rd | Some (S.Installed r) -> R.sequence_bound n r | _ -> True

let joint (g:issued) (pre:option S.cursor) (rd:R.result) (w:W.progress) (st:T.state E.local) =
  client_at g pre rd st /\ server_at g w st /\ sequence pre rd (L.length st.past)

let transport (g:issued) (pre:option S.cursor) (rd:R.result) (w:W.progress)
  (post:T.state E.local{joint g pre rd w post}) (st:T.state E.local) :
  Lemma (requires J.last g.client st == J.last g.client post /\ J.last g.server st == J.last g.server post /\
    L.length post.past <= L.length st.past)
    (ensures joint g pre rd w st) =
  match pre with | None -> (match rd.projection with | Some _ | None -> ())
  | Some (S.Installed r) -> (match r.projection with | Some _ | None -> ()) | _ -> ()

let client_step (g:issued) (pre:option S.cursor) (rd:R.result) (w:W.progress)
  (k:N.kernel E.local) (b:N.limits) (st:T.state E.local{server_at g w st})
  (c:N.cell E.local{st.world.at g.client == Some c /\ c.side == N.Client /\ c.live /\ c.intended == g.client_point})
  (o:nat) (cap:nat{cap <= st.world.output_left}) (q:N.quantum E.local N.Client (min o (B.length c.pending)) cap) :
  Lemma (requires (q.outcome == N.Running ==> (match pre with | Some pc -> pending g pc rd q.local' | None -> installed g rd q.local')) /\
    sequence pre rd (L.length st.past+1))
    (ensures (let n = min o (B.length c.pending) in
      joint g pre rd w (T.driven k st g.client c n cap (min b.per_drive st.world.work_left) (N.Drive g.client o cap) q))) =
  let n = Atlas.KeySchedule.ActivePairWriterSteps.offered_length o c.pending in
  let post = T.driven k st g.client c n cap (min b.per_drive st.world.work_left) (N.Drive g.client o cap) q in
  assert (J.last g.server post == J.last g.server st);
  assert (J.last g.client post == Some (N.Client,c.intended,q.local',q.outcome = N.Running))

let server_step (g:issued) (pre:option S.cursor) (rd:R.result) (w:W.progress)
  (k:N.kernel E.local) (b:N.limits) (st:T.state E.local{client_at g pre rd st /\ sequence pre rd (L.length st.past)})
  (c:N.cell E.local{st.world.at g.server == Some c /\ c.side == N.Server /\ c.live /\ c.intended == g.server_point})
  (o:nat) (cap:nat{cap <= st.world.output_left}) (q:N.quantum E.local N.Server (min o (B.length c.pending)) cap{
    Room.running g.src g.alg g.kc g.ks g.handle g.ingress w q}) :
  Lemma (let n = min o (B.length c.pending) in
    joint g pre rd w (T.driven k st g.server c n cap (min b.per_drive st.world.work_left) (N.Drive g.server o cap) q)) =
  let n = Atlas.KeySchedule.ActivePairWriterSteps.offered_length o c.pending in
  Room.journal g.server g.src g.alg g.kc g.ks g.handle g.ingress w b k st c o cap q;
  let post = T.driven k st g.server c n cap (min b.per_drive st.world.work_left) (N.Drive g.server o cap) q in
  assert (J.last g.client post == J.last g.client st);
  match pre with | None -> (match rd.projection with | Some _ | None -> ())
  | Some (S.Installed r) -> (match r.projection with | Some _ | None -> ()) | _ -> ()
