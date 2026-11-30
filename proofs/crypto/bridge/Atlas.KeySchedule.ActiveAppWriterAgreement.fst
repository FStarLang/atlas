module Atlas.KeySchedule.ActiveAppWriterAgreement

module A = Atlas.KeySchedule.ActiveAgreement
module F = Atlas.KeySchedule.ActiveAppFlightCache
module W = Atlas.KeySchedule.ActiveAppProtectedWrite
module R = Atlas.KeySchedule.ActiveAppWriterReplay
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module G = Atlas.KeySchedule.ActiveClassicalFlight
module H = Atlas.KeySchedule.ActivePairHello
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module C = TLS13.Crypto.Spec
module S = TLS13.Spec.StateMachine
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module B = TLS13.Bytes
module CL = TLS13.ConnectionLog
module CM = TLS13.Impl.ConnectionState.Model
module Wire = TLS13.Wire.Spec
module Msg = TLS13.Messages
module Prod = Atlas.KeySchedule.ActiveProductionLaw
module Native = Atlas.KeySchedule.ActiveServer
module Sem = TLS13.Wire.Semantics
module CP = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers

let hello_fields (st:S.connection_state) =
  let h = st.cs_model.model_handshake in
  st.cs_model.model_config.config_role,h.hs_client_hello,h.hs_server_hello,h.hs_server_selection,h.hs_keys.ks_shared_secret

let anchored (st:S.connection_state) (l:A.local) (sel:S.server_handshake_selection) =
  A.server l /\ sel.server_key_share_private == Some l.seed /\
  hello_fields st == (S.ServerEndpoint,Some l.messages.ch,Some l.messages.sh,Some sel,Some (l.shared <: C.kex_shared_secret_any))

let anchor (d:N.directory) (v:I.image{I.gate (Atlas.KeySchedule.ActiveRefreshInterpreter.leaves d) v.ep})
  (peer:C.x25519_public{H.peer_selected v.ep.conn peer}) (f:G.functions) (x:X.functions{X.realizes x})
  (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function) (av cap:nat) (material:B.bytes_of_len 128)
  (shared:C.secret{x.shared (CL.raw_slice material 32 64) peer == Some shared}) :
  Lemma (if G.selected d v.ep then let q = G.issue d f x p v.ep av cap (Some material) in
    q.outcome == N.Running ==> (exists (l:A.local) (sel:S.server_handshake_selection). anchored q.local'.conn l sel /\ l.shared == shared /\
      l.messages.client_public == peer /\ l.messages.server_public == x.public (CL.raw_slice material 32 64) /\
      A.hellos l.messages == F.transcript q.local' /\
      F.transcript q.local' == (H.produce (H.header_of v.ep.conn) (CL.raw_slice material 0 32)
        (x.public (CL.raw_slice material 32 64))).transcript) else False) =
  I.exact_gate d v.ep;
  let ep = v.ep in let st = ep.conn in let q = G.issue d f x p ep av cap (Some material) in
  if q.outcome = N.Running then (
    let Some ch = st.cs_model.model_handshake.hs_client_hello in let seed = CL.raw_slice material 32 64 in
    let sel = G.public_selection x p st material in let pk = x.public seed in
    let derived = G.derived f (CM.selected_server_parameters_state st sel) shared in
    assert (G.derive f x st sel material == Some derived);
    let after,wire = G.produce f x p derived material in assert (q.local'.conn == after);
    let hdr = H.header_of st in let rand = CL.raw_slice material 0 32 in
    let sh,body,raw = (f.hello C.KexX25519 hdr.suite) rand pk hdr.session_id in
    assert (after == G.sent derived sh body raw);
    Atlas.KeySchedule.ActiveServerOffer.reachable st;
    Atlas.KeySchedule.ActivePairCheckpoint.before st;
    Atlas.KeySchedule.ServerHello.constructed rand pk hdr.session_id hdr.suite;
    let messages:A.flight = {ch;sh;suite=hdr.suite;through_cert_suffix=B.empty;cv_wire=B.empty;client_public=peer;server_public=pk} in
    let l:A.local = {messages;seed;shared} in
    assert (sh == Atlas.KeySchedule.ServerHello.message rand pk hdr.session_id hdr.suite);
    assert (A.local_hellos messages);
    assert (A.server l);
    assert (hello_fields after == (S.ServerEndpoint,Some ch,Some sh,Some sel,Some (shared <: C.kex_shared_secret_any)));
    introduce exists (l:A.local) (sel:S.server_handshake_selection). anchored after l sel /\ l.shared == shared /\ l.messages.client_public == peer /\
      l.messages.server_public == pk /\ A.hellos l.messages == F.transcript q.local' /\
      F.transcript q.local' == (H.produce hdr rand pk).transcript with l sel and ())

let complete (n:nat) (ep:Ep.local{Prod.selected n ep /\ TLS13.Impl.Server.Types.server_end_to_end_invariant ep.conn})
  (l:A.local) (sel:S.server_handshake_selection{anchored ep.conn l sel}) :
  Ghost (u:A.local{A.server u /\ Native.local_receipt u ep.conn sel /\ u.shared == l.shared /\
    u.messages.client_public == l.messages.client_public /\ u.messages.server_public == l.messages.server_public /\
    A.hellos u.messages == A.hellos l.messages /\ A.pre_finished u.messages == F.transcript ep}) =
  let st = ep.conn in let h = st.cs_model.model_handshake in
  TLS13.ConnectionState.Lemmas.lemma_finished_producer_checkpoint st;
  let Some ee = h.hs_encrypted_extensions in let Some cert = h.hs_certificate in let Some cv = h.hs_certificate_verify in
  let a = Wire.serialize_handshake (Msg.EncryptedExtensions ee) in let b = Wire.serialize_handshake (Msg.Certificate cert) in
  let c = Wire.serialize_handshake (Msg.CertificateVerify cv) in let hello = A.hellos l.messages in
  assert (CP.transcript_checkpoint_bytes Id.TH_before_SF h == Some (B.append (B.append (B.append hello a) b) c)) by
    (FStar.Tactics.norm [delta_only [`%CP.transcript_checkpoint_bytes;`%CP.append_handshake_bytes];iota;zeta]; FStar.Tactics.smt ());
  FStar.Seq.append_assoc hello a b;
  {l with messages={l.messages with through_cert_suffix=B.append a b;cv_wire=c}}

module Hist = Atlas.KeySchedule.ActiveAppPeerHistory
module DB = TLS.Components
module Install = Atlas.KeySchedule.ActiveInstallLaw
module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module Sign = Atlas.KeySchedule.ActiveSigningLaw
module EE = Atlas.KeySchedule.ActiveExtensionsLaw
module Cert = Atlas.KeySchedule.ActiveCertificateLaw
module CV = Atlas.KeySchedule.ActiveCertificateVerifyLaw

let linked (ep:Ep.local) (slot:F.entry) (past:Hist.past) (db:DB.state) =
  exists (l:A.local) (sel:S.server_handshake_selection) (bit:bool).
    anchored ep.conn l sel /\ F.matches slot l /\ F.tracked past slot l.shared bit db

let birth (d:N.directory) (v:I.image{I.gate (Atlas.KeySchedule.ActiveRefreshInterpreter.leaves d) v.ep})
  (peer:C.x25519_public{H.peer_selected v.ep.conn peer}) (f:G.functions) (x:X.functions{X.realizes x})
  (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function) (av cap:nat) (material:B.bytes_of_len 128)
  (shared:C.secret{x.shared (CL.raw_slice material 32 64) peer == Some shared})
  (slot:F.entry{slot.peer == peer /\ slot.own == DH.encode (x.public (CL.raw_slice material 32 64))})
  (past:Hist.past) (db:DB.state) (bit:bool{F.tracked past slot shared bit db}) :
  Lemma (if G.selected d v.ep then let q = G.issue d f x p v.ep av cap (Some material) in
    q.outcome == N.Running /\ slot.transcript == F.transcript q.local' ==> linked q.local' slot past db else False) =
  anchor d v peer f x p av cap material shared

let install_frame (#n:nat) (tab:Install.tables n) (ep:Ep.local) (v:R.image{R.installing n ep v}) (av cap:nat) :
  Lemma (let q = Install.issue tab ep av cap in hello_fields q.local'.conn == hello_fields ep.conn) =
  let Some ev = Atlas.KeySchedule.ActiveServerInstall.event ep.conn in
  let after = CM.installed_traffic_keys_for_role_state ep.conn ev in
  assert ((Install.issue tab ep av cap).local'.conn == after);
  match v.stage with | R.ReadInstall | R.WriteInstall -> () | _ -> false_elim ()

let write_frame (#n:nat) (f:Server.tools n) (ep:Ep.local) (m:W.message{W.selected ep m}) (av cap:nat) :
  Lemma (let q = W.quantum f ep m av cap in hello_fields q.local'.conn == hello_fields ep.conn) =
  let w = ep.conn.cs_model.model_record.record_write in let Some k = w.key in let Some iv = w.static_iv in
  let q = W.quantum f ep m av cap in
  match m with
  | W.Extensions -> assert (q.local'.conn == EE.sent f.extensions ep.conn (f.extensions.packet w.alg k iv))
  | W.Certificate chain ->
    let cert,body,wire = f.certificate w.alg k iv chain in
    assert (q.local'.conn == Cert.sent ep.conn chain cert body wire)
  | W.Verify sigbytes ->
    let Some cv = ep.conn.cs_model.model_handshake.hs_certificate_verify in
    let body,wire = f.verify w.alg k iv sigbytes in assert (q.local'.conn == CV.sent ep.conn cv body wire)

let sign_frame (#n:nat) (input:Sign.input n) (src:Atlas.KeySchedule.ActiveAuthBranches.source)
  (ep:Ep.local{Sign.selected n src ep}) (ticks:pos) (av cap:nat) (nonce:option Atlas.KeySchedule.Signing.nonce) :
  Lemma (let q = Sign.sample input src ep ticks av cap nonce in hello_fields q.local'.conn == hello_fields ep.conn) =
  let t = F.transcript ep in let reply = Atlas.KeySchedule.ActiveSigningCall.observed src.signer (input t) nonce in
  let Some u = Atlas.KeySchedule.ActiveServerSignStep.resume t reply in
  let q = Sign.sample input src ep ticks av cap nonce in
  assert (q.local'.conn == Sign.commit input ep.conn u);
  match u.cv with | None | Some _ -> ()

module Cut = Atlas.KeySchedule.ActiveCut
module Origin = Atlas.KeySchedule.ActiveAppShareOrigin
module Store = Atlas.KeySchedule.ActiveSharedSchedule
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module T = Atlas.KeySchedule.ActiveChronology
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Alias = Atlas.KeySchedule.ActiveAliases
module Ledger = Atlas.KeySchedule.ActiveAppStartupLedger
module After = Atlas.KeySchedule.ActiveAppAfterReads
module HS = Atlas.KeySchedule.ActiveAppPeerHandshake

let preserve (pr:TLS.Crypto.primitives) (past:Hist.past) (t:Cut.tick S.connection_state)
  (ep ep':Ep.local{hello_fields ep'.conn == hello_fields ep.conn}) (v:F.entry) (progress:F.cursor)
  (db:DB.state{Store.valid pr db /\ linked ep v past db})
  (db':DB.state{TLS.StateExtension.extends db db'}) :
  Lemma (requires (match Origin.issued t with | None -> True | Some pk ->
    not (FStar.List.Tot.mem (DH.encode pk) (Atlas.KeySchedule.ActiveSharedPreplay.prior db))))
    (ensures linked ep' {v with progress} (t::past) db') =
  eliminate exists (l:A.local) (sel:S.server_handshake_selection) (bit:bool).
    anchored ep.conn l sel /\ F.matches v l /\ F.tracked past v l.shared bit db
    with (
      F.advance pr past t v l.shared bit db db';
      let v' = {v with progress} in
      introduce exists (u:A.local) (s:S.server_handshake_selection) (b:bool).
        anchored ep'.conn u s /\ F.matches v' u /\ F.tracked (t::past) v' u.shared b db'
        with l sel bit and ())

let finished (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat) (#count:pos)
  (keys:Atlas.KeySchedule.ActiveCredentialUnion.provisioning count) (bs:list (Alias.binding keys))
  (f:End.parameters pub time n) (clock:FStar.SizeT.t) (tail:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (b:N.limits) (st:T.state Ep.local) (id:N.sid)
  (c:N.cell Ep.local{st.world.at id == Some c /\ c.live /\ c.side == N.Server /\ Prod.selected n c.local /\
    Ep.synchronized c.local /\ TLS13.Impl.Server.Types.server_end_to_end_invariant c.local.conn})
  (cred:Alias.binding keys{FStar.List.Tot.memP cred bs /\ (match c.local.conn.cs_model.model_config.config_server with
    | Some cfg -> cfg.S.server_credential_identity == cred.leaf | None -> False)})
  (offered cap:nat{cap <= st.world.output_left /\ st.world.work_left > 0}) (s:F.state)
  (v:F.entry{F.lookup id s.flights == Some v /\ v.progress == F.Signed (F.transcript c.local)})
  (p:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees n p})
  (parse:TLS.Check.transcript{Atlas.KeySchedule.Transcript.agrees n parse}) (dh:TLS.Core.dh)
  (db:DB.state{Store.valid p db /\ Ledger.ledger st db /\ linked c.local v (Proj.trace Ep.project st.past) db}) :
  Lemma (requires (match c.local.conn.cs_model.model_handshake.hs_certificate_verify with
    | Some cv -> Sem.certificateVerify_scheme cv == TLS13.Types.Ecdsa_secp256r1_sha256 | None -> False))
  (ensures (match F.writer_tick f.mac s id with | None -> False | Some ops ->
    After.joint_step (Origin.policy Ep.project st) p db
      (T.step b (End.kernel keys bs f clock tail ()) st (N.Drive id offered cap)) (HS.run p parse dh db ops))) =
  let past = Proj.trace Ep.project st.past in
  eliminate exists (l:A.local) (sel:S.server_handshake_selection) (bit:bool).
    anchored c.local.conn l sel /\ F.matches v l /\ F.tracked past v l.shared bit db
    with (
      let server = complete n c.local l sel in
      F.provisioned_write keys bs f clock tail () b st id c cred offered cap s v server sel (F.transcript c.local) bit p parse dh db)

module Controller = Atlas.KeySchedule.ActiveAppController
module Traffic = Atlas.KeySchedule.ActiveTrafficFinished
module Clock = Atlas.KeySchedule.ActiveServerClock
module D = SSProve.Distribution

private let prefix_length (b:B.bytes) (i:nat{i <= B.length b}) : Lemma (B.length (B.take i b) == i) = ()

private let project_cons (t:Cut.tick Ep.local) (ts:list (Cut.tick Ep.local)) :
  Lemma (Proj.trace Ep.project (t::ts) == Proj.tick Ep.project t::Proj.trace Ep.project ts) = ()

private let server_tick (id:N.sid) (c:N.cell Ep.local{c.side == N.Server}) (input:B.bytes) (cap work:nat)
  (q:N.quantum Ep.local c.side (B.length input) cap) :
  Lemma (Origin.issued (Proj.tick Ep.project (Cut.Ran id c input cap work q)) == None) = ()

// After the Finished write the slot keeps the session's client handshake
// traffic secret, encoded.
let tail_key (ep:Ep.local) (v:F.entry) =
  match ep.conn.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic with
  | Some m -> v.F.client.TLS.Store.value == Atlas.KeySchedule.Encoding.encode m.S.traffic_secret | None -> True

let signature_receipt (ep:Ep.local) (v:F.entry) =
  match v.progress with
  | F.Signature prior bytes -> F.transcript ep == prior /\
    ep.conn.cs_model.model_control == S.ControlHandshaking S.HsServerEncryptedFlightSent /\
    (B.length prior + 8 + B.length bytes <= TLS13.Impl.ConnectionState.Bounds.max_transcript_len ==>
      CV.selected ep) /\
    (let alg = ep.conn.cs_model.model_record.record_write.alg in
     forall (expand:Atlas.KeySchedule.ActiveTrafficFinished.expand alg).
       (forall s l. expand s l == Atlas.KeySchedule.ActiveTrafficFinished.native alg s l) ==> W.keys_for ep alg v expand) /\
    (match ep.conn.cs_model.model_handshake.hs_certificate_verify with
     | Some cv -> cv.TLS13.Wire.Generated.CertificateVerify.signature == bytes | None -> False)
  | F.Extensions prior | F.Certificate prior | F.Signed prior -> F.transcript ep == prior
  | F.Finished raw -> F.transcript ep == raw /\ tail_key ep v /\
    ep.conn.cs_model.model_control == S.ControlHandshaking S.HsServerFinishedSent
  | _ -> True

let origin_at (st:T.state Ep.local) (db:DB.state) (xs:F.cache) (id:N.sid) =
  match F.lookup id xs with | None -> True | Some v ->
    match st.world.at id with | Some c -> c.live /\ c.side == N.Server /\
      signature_receipt c.local v /\ linked c.local v (Proj.trace Ep.project st.past) db | None -> False

let verify_receipt (ep:Ep.local) (alg:C.aead_alg{ep.conn.cs_model.model_record.record_write.alg == alg})
  (v:F.entry{signature_receipt ep v}) (prior:B.bytes) (bytes:B.bytes{B.length bytes <= 4096 /\
    v.progress == F.Signature prior bytes /\ B.length prior + 8 + B.length bytes <= TLS13.Impl.ConnectionState.Bounds.max_transcript_len})
  (expand:Atlas.KeySchedule.ActiveTrafficFinished.expand alg{forall s l. expand s l == Atlas.KeySchedule.ActiveTrafficFinished.native alg s l}) :
  Lemma (W.selected ep (W.Verify bytes) /\ W.aligned ep (W.Verify bytes) v /\ W.keys_for ep alg v expand) =
  assert (CV.selected ep);
  let Some cv = ep.conn.cs_model.model_handshake.hs_certificate_verify in assert (cv.TLS13.Wire.Generated.CertificateVerify.signature == bytes)

private let hello_receipt (ep:Ep.local) (v:F.entry{v.progress == F.Hellos}) :
  Lemma (signature_receipt ep v) = ()

let linked_at (e:Controller.setup) (z:F.aligned e) (id:N.sid) =
  origin_at (fst (fst z)) (snd (fst z)) (snd z) id

module Quiet = Atlas.KeySchedule.ActiveAppQuiet

private let administrative_cell (b:N.limits) (k:N.kernel Ep.local) (w:N.world Ep.local)
  (a:N.action{not (T.enabled b w a)}) (u:N.world Ep.local{N.step b k w a == D.Return u})
  (id:N.sid{id < w.next}) (c:N.cell Ep.local{w.at id == Some c /\ c.live}) :
  Lemma (requires (match a with | N.Disconnect other -> id <> other | _ -> True))
    (ensures (match u.at id with | Some after -> after.local == c.local /\ after.side == c.side /\ after.live | None -> False)) =
  match a with
  | N.Start r name -> (match r,N.lookup name k.credentials with
    | N.Server,None | N.Client,None | N.Server,Some _ | N.Client,Some _ -> ())
  | N.CorruptSigningKey name -> (match N.lookup name k.credentials with | None | Some _ -> ())
  | N.Drive i _ _ | N.Feed i _ | N.Disconnect i -> (match w.at i with | None | Some _ -> ())

private let quiet_lookup (xs:F.cache) (a:N.action) (id:N.sid) :
  Lemma (match F.lookup id (F.quiet_slots xs a) with | None -> True | Some v ->
    F.lookup id xs == Some v /\ (match a with | N.Disconnect other -> id <> other | _ -> True)) =
  match a with | N.Disconnect other -> () | _ -> ()

let administrative (e:Controller.setup) (z:F.aligned e) (a:N.action{not (Controller.ready e (F.control e z).base a)}) :
  Lemma (let u = F.quiet e z a in forall id. linked_at e z id ==> linked_at e u id) =
  let st,db = fst z in let u = F.quiet e z a in let native,after = fst u in
  let w = st.world in Quiet.decide e.limits e.kernel w (Quiet.replay e.limits w.public_log) a;
  let t:Cut.tick Ep.local = Cut.Quiet (T.disclosure e.kernel a) in
  Quiet.public_turn e.limits e.pub e.kernel e.decode e.index st a db (Controller.step e);
  assert (native.past == t::st.past);
  assert (N.step e.limits e.kernel w a == D.Return native.world);
  assert (snd u == F.quiet_slots (snd z) a /\ after == db);
  TLS.StateExtension.reflexive db; project_cons t st.past;
  let tick = Proj.tick Ep.project t in let past = Proj.trace Ep.project st.past in
  let point (id:N.sid) : Lemma (linked_at e z id ==> linked_at e u id) =
    if linked_at e z id then match F.lookup id (snd u) with | None -> () | Some v ->
      quiet_lookup (snd z) a id;
      let Some c = w.at id in assert (Atlas.KeySchedule.ActiveSessionChain.slot w st.past id);
      administrative_cell e.limits e.kernel w a native.world id c;
      preserve e.pr past tick c.local c.local v v.progress db db in
  FStar.Classical.forall_intro point

let retained (v:F.entry) (next:option F.entry) (outcome:N.status) =
  match next with | None -> True | Some slot -> outcome == N.Running /\ slot == {v with progress=slot.progress}

let server_frame (e:Controller.setup) (z:F.aligned e) (id offered cap:nat{cap <= (fst (fst z)).world.output_left})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server})
  (q:N.quantum Ep.local c.side (min offered (B.length c.pending)) cap)
  (u:F.aligned e{let st = fst (fst z) in fst (fst u) == T.driven e.kernel st id c
    (min offered (B.length c.pending)) cap (min e.limits.per_drive st.world.work_left) (N.Drive id offered cap) q /\
    snd (fst u) == snd (fst z)}) :
  Lemma (requires (Some? (F.lookup id (snd u)) ==> hello_fields q.local'.conn == hello_fields c.local.conn) /\
    (match F.lookup id (snd u) with | Some slot -> linked_at e z id ==> signature_receipt q.local' slot | None -> True) /\
    (match F.lookup id (snd z) with | None -> None? (F.lookup id (snd u))
    | Some v -> retained v (F.lookup id (snd u)) q.outcome) /\
    (forall j. j <> id ==> F.lookup j (snd u) == F.lookup j (snd z)))
    (ensures (forall j. linked_at e z j ==> linked_at e u j)) =
  let st,db = fst z in let av = min offered (B.length c.pending) in let work = min e.limits.per_drive st.world.work_left in
  prefix_length c.pending av;
  let input = B.take av c.pending in let head = Cut.Ran id c input cap work q in let tick = Proj.tick Ep.project head in
  let past = Proj.trace Ep.project st.past in
  let native = T.driven e.kernel st id c av cap work (N.Drive id offered cap) q in
  project_cons head st.past; server_tick id c input cap work q;
  assert (Proj.trace Ep.project native.past == tick::past);
  Atlas.KeySchedule.ActiveSessionChain.drive_table st.world id c av cap work q;
  TLS.StateExtension.reflexive db;
  let point (j:N.sid) : Lemma (linked_at e z j ==> linked_at e u j) =
    if linked_at e z j then match F.lookup j (snd u) with | None -> () | Some slot ->
      let Some old = F.lookup j (snd z) in
      if j = id then (
        assert (signature_receipt q.local' slot);
        preserve e.pr past tick c.local q.local' old slot.progress db db;
        assert (slot == {old with progress=slot.progress});
        assert (linked q.local' slot (Proj.trace Ep.project native.past) db))
      else (let Some other = st.world.at j in
        assert (native.world.at j == Some other /\ slot == old);
        preserve e.pr past tick other.local other.local old old.progress db db;
        assert (linked other.local slot (Proj.trace Ep.project native.past) db);
        assert (linked_at e u j)) in
  FStar.Classical.forall_intro point

private let issue_other (#n:nat) (f:Server.tools n) (alg:C.aead_alg) (expand:Traffic.expand alg)
  (ticks:pos) (m:W.message) (j:nat) (s:F.state) (id offered cap:nat) (u:F.state{W.issue f alg expand ticks m j s id offered cap == Some u}) :
  Lemma (forall i. i <> id ==> F.lookup i u.flights == F.lookup i s.flights) =
  let Some slot = F.lookup id s.flights in let bytes = Atlas.KeySchedule.Encoding.decode slot.server.value in
  let body,wire = W.packet f alg m (expand bytes Traffic.RecordKey) (expand bytes Traffic.RecordIV) in
  let status = if cap < B.length wire || ticks = 1 then N.Failure else N.Running in
  assert (u.flights == F.record_write s.flights id (W.part m) body (status = N.Running))

let protected_turn (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat) (#count:pos)
  (keys:Atlas.KeySchedule.ActiveCredentialUnion.provisioning count) (bs:list (Alias.binding keys))
  (f:End.parameters pub time n) (clock:FStar.SizeT.t) (tail:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (e:Controller.setup{e.kernel == End.kernel keys bs f clock tail ()}) (z:F.aligned e)
  (id offered cap:nat{let w = (fst (fst z)).world in cap <= w.output_left /\ w.work_left > 0 /\ linked_at e z id})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server})
  (m:W.message{W.selected c.local m}) (ticks:pos{c.local.pc == Ep.Server (Clock.Tick ticks)})
  (alg:C.aead_alg) (expand:Traffic.expand alg)
  (v:F.entry{F.lookup id (snd z) == Some v /\ W.aligned c.local m v /\ W.keys_for c.local alg v expand}) :
  Tot (u:F.aligned e{linked_at e u id /\ (forall j. linked_at e z j ==> linked_at e u j) /\
    snd (fst u) == snd (fst z) /\
    T.step e.limits e.kernel (fst (fst z)) (N.Drive id offered cap) == D.Return (fst (fst u)) /\
    W.issue f.protected alg expand ticks m e.index (F.control e z) id offered cap == Some (F.control e u) /\
    (let q = W.quantum f.protected c.local m (min offered (B.length c.pending)) cap in
     (q.outcome == N.Running ==> (match (fst (fst u)).world.at id with | Some cell ->
       cell.N.live /\ cell.N.side == N.Server /\ cell.N.local == q.local' | None -> False)) /\
     (match m with | W.Verify _ -> F.lookup id (snd u) == (if q.outcome = N.Running
       then Some {v with progress=F.Signed (F.transcript q.local')} else None) | _ -> True))}) =
  let st,db = fst z in let av = min offered (B.length c.pending) in let work = min e.limits.per_drive st.world.work_left in
  let q = W.quantum f.protected c.local m av cap in let input = B.take av c.pending in
  prefix_length c.pending av;
  W.routed keys bs f clock tail () c.local m st.world.rng input cap work;
  T.driven_step e.limits e.kernel st id offered cap c;
  let u = W.drive keys bs f clock tail () e z id offered cap c m ticks alg expand v in
  let native = T.driven e.kernel st id c av cap work (N.Drive id offered cap) q in
  assert (fst (fst u) == native);
  write_frame f.protected c.local m av cap;
  Atlas.KeySchedule.ActiveSessionChain.drive_table st.world id c av cap work q;
  issue_other f.protected alg expand ticks m e.index (F.control e z) id offered cap (F.control e u);
  [@@FStar.Attributes.inline_let_vc] let progress = match m with | W.Extensions -> F.Extensions (F.transcript q.local')
    | W.Certificate _ -> F.Certificate (F.transcript q.local') | W.Verify _ -> F.Signed (F.transcript q.local') in
  assert (F.lookup id (snd u) == (if q.outcome = N.Running then Some {v with progress} else None));
  (match m with | W.Extensions | W.Certificate _ | W.Verify _ ->
    assert (signature_receipt q.local' {v with progress}) by
      (FStar.Tactics.norm [delta_only [`%signature_receipt];iota;zeta]; FStar.Tactics.smt ()));
  server_frame e z id offered cap c q u;
  match m with | W.Extensions | W.Certificate _ | W.Verify _ -> u

let installation (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat) (#count:pos)
  (keys:Atlas.KeySchedule.ActiveCredentialUnion.provisioning count) (bs:list (Alias.binding keys))
  (f:End.parameters pub time n) (clock:FStar.SizeT.t) (tail:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (e:Controller.setup{e.kernel == End.kernel keys bs f clock tail ()}) (z:F.aligned e)
  (id offered cap:nat{let w = (fst (fst z)).world in cap <= w.output_left /\ w.work_left > 0})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server})
  (img:R.image{R.installing n c.local img}) :
  Lemma (let u = R.turn keys bs f clock tail () e z id offered cap c img in
    forall j. linked_at e z j ==> linked_at e u j) =
  let st = fst (fst z) in let av = min offered (B.length c.pending) in let work = min e.limits.per_drive st.world.work_left in
  let input = B.take av c.pending in prefix_length c.pending av;
  let q = Install.issue f.protected.installs c.local av cap in
  R.install_quantum f.protected.installs c.local img av cap; install_frame f.protected.installs c.local img av cap;
  R.routed keys bs f clock tail () c.local img st.world.rng input cap work;
  T.driven_step e.limits e.kernel st id offered cap c;
  let u = R.turn keys bs f clock tail () e z id offered cap c img in
  assert (fst (fst u) == T.driven e.kernel st id c av cap work (N.Drive id offered cap) q);
  if img.ticks = 1 then assert (snd u == (id,None)::snd z) else assert (snd u == snd z);
  let Some ev = Atlas.KeySchedule.ActiveServerInstall.event c.local.conn in
  assert (q.local'.conn == CM.installed_traffic_keys_for_role_state c.local.conn ev);
  assert (F.transcript q.local' == F.transcript c.local);
  (match F.lookup id (snd u) with | None -> () | Some slot ->
    if linked_at e z id then (
      assert (signature_receipt c.local slot);
      match slot.progress with | F.Signature _ _ | F.Finished _ -> assert False
      | F.Hellos | F.Extensions _ | F.Certificate _ | F.Signed _ -> assert (signature_receipt q.local' slot)));
  server_frame e z id offered cap c q u

module WS = Atlas.KeySchedule.ActiveAppWriterSign
module Call = Atlas.KeySchedule.ActiveSigningCall
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module ST = TLS13.Impl.Server.Types
module Bounds = TLS13.Impl.ConnectionState.Bounds

let finished_room (n:nat) (ep:Ep.local) =
  let h = ep.conn.cs_model.model_handshake in
  B.length h.hs_transcript + 36 <= Bounds.max_transcript_len /\ Prod.bounded n h /\
  (match h.hs_keys.ks_server_handshake_traffic with | Some k -> B.length k.traffic_secret == 32 | None -> False)

private let verified_cv (n:nat) (cv:CV.functions) (src:Auth.source)
  (ep:Ep.local{CV.selected ep /\ Ep.synchronized ep /\ ST.server_end_to_end_invariant ep.conn /\ ep.conn.cs_model.model_config == src.cfg})
  (av cap:nat) :
  Lemma (let q = CV.issue cv ep av cap in q.outcome == N.Running /\ finished_room n q.local' ==>
    Prod.selected n q.local' /\ Ep.synchronized q.local' /\ ST.server_end_to_end_invariant q.local'.conn /\
    q.local'.conn.cs_model.model_config == src.cfg /\
    (match q.local'.conn.cs_model.model_handshake.hs_certificate_verify with | Some s ->
      Sem.certificateVerify_scheme s == TLS13.Types.Ecdsa_secp256r1_sha256 | None -> False)) =
  Prod.after_verify n cv src ep av cap; CV.next_finished cv src ep av cap;
  CV.native cv src ep av cap;
  let w = ep.conn.cs_model.model_record.record_write in let Some k = w.key in let Some iv = w.static_iv in
  let Some s = ep.conn.cs_model.model_handshake.hs_certificate_verify in
  let body,wire = cv w.alg k iv s.TLS13.Wire.Generated.CertificateVerify.signature in
  let q = CV.issue cv ep av cap in assert (q.local'.conn == CV.sent ep.conn s body wire)

unfold let production (e:Controller.setup) (z:F.aligned e) (mac:Atlas.KeySchedule.Finished.builder) (id offered cap:nat) =
  let st = fst (fst z) in let db = snd (fst z) in match F.writer_tick mac (F.control e z) id with | None -> False | Some ops ->
    After.joint_step (Origin.policy Ep.project st) e.pr db
      (T.step e.limits e.kernel st (N.Drive id offered cap)) (HS.run e.pr e.parse (DH.completion e.dh) db ops)

let verify_then_finished (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat) (#count:pos)
  (keys:Atlas.KeySchedule.ActiveCredentialUnion.provisioning count) (bs:list (Alias.binding keys))
  (f:End.parameters pub time n) (clock:FStar.SizeT.t) (tail:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (e:Controller.setup{e.kernel == End.kernel keys bs f clock tail () /\
    Atlas.KeySchedule.Primitives.agrees n e.pr /\ Atlas.KeySchedule.Transcript.agrees n e.parse}) (z:F.aligned e)
  (id offered cap:nat{let w = (fst (fst z)).world in cap <= w.output_left /\ w.work_left > 0 /\ linked_at e z id})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server /\
    Ep.synchronized c.local /\ ST.server_end_to_end_invariant c.local.conn /\ Some? (Server.route bs c.local)})
  (signature:(b:B.bytes{B.length b <= 4096}){W.selected c.local (W.Verify signature)}) (ticks:pos{c.local.pc == Ep.Server (Clock.Tick ticks)})
  (alg:C.aead_alg) (expand:Traffic.expand alg) (v:F.entry{F.lookup id (snd z) == Some v /\
    W.aligned c.local (W.Verify signature) v /\ W.keys_for c.local alg v expand}) :
  Tot (u:F.aligned e{T.step e.limits e.kernel (fst (fst z)) (N.Drive id offered cap) == D.Return (fst (fst u)) /\
    W.issue f.protected alg expand ticks (W.Verify signature) e.index (F.control e z) id offered cap == Some (F.control e u) /\
    (let q = W.quantum f.protected c.local (W.Verify signature) (min offered (B.length c.pending)) cap in
     if q.outcome = N.Running then
       (finished_room n q.local' ==> (forall (o quota:nat). quota <= (fst (fst u)).world.output_left /\
         (fst (fst u)).world.work_left > 0 ==> production e u f.mac id o quota))
     else None? (F.writer_tick f.mac (F.control e u) id))}) =
  [@@FStar.Attributes.inline_let_vc] let av = min offered (B.length c.pending) in
  [@@FStar.Attributes.inline_let_vc] let q = W.quantum f.protected c.local (W.Verify signature) av cap in
  assert (q == CV.issue f.protected.verify c.local av cap);
  let Some cred = Server.route bs c.local in let cfg = c.local.conn.cs_model.model_config in
  let Some scfg = cfg.config_server in
  assert (Server.by_leaf bs scfg.S.server_credential_identity == Some cred);
  let src = Server.source keys cred cfg in verified_cv n f.protected.verify src c.local av cap;
  let u = protected_turn keys bs f clock tail () e z id offered cap c (W.Verify signature) ticks alg expand v in
  [@@FStar.Attributes.inline_let_vc] let st = fst (fst u) in
  [@@FStar.Attributes.inline_let_vc] let db = snd (fst u) in
  if q.outcome = N.Running then (
   if finished_room n q.local' then (
    let Some cell = st.world.at id in let Some slot = F.lookup id (snd u) in
    let each (o quota:nat) : Lemma (quota <= st.world.output_left /\ st.world.work_left > 0 ==> production e u f.mac id o quota) =
      if quota <= st.world.output_left && st.world.work_left > 0 then
        finished keys bs f clock tail () e.limits st id cell cred o quota (F.control e u) slot e.pr e.parse (DH.completion e.dh) db in
    FStar.Classical.forall_intro_2 each); u)
  else (
    assert (F.lookup id (F.control e u).flights == None);
    assert (F.writer_tick f.mac (F.control e u) id == None); u)

private let sampled_receipt (#n:nat) (input:Sign.input n) (src:Auth.source)
  (ep:Ep.local{WS.sign_entry n src ep}) (ticks:pos{ep.pc == Ep.Server (Clock.Tick ticks)})
  (av cap:nat) (alg:C.aead_alg) (expand:Traffic.expand alg{forall s l. expand s l == Traffic.native alg s l})
  (v:F.entry{v.progress == F.Certificate (F.transcript ep) /\ W.keys_for ep alg v expand})
  (nonce:option Atlas.KeySchedule.Signing.nonce) :
  Lemma (let q = Sign.sample input src ep ticks av cap nonce in
    let reply = Call.observed src.signer (input (F.transcript ep)) nonce in
    match WS.record v ticks reply with | None -> True | Some slot -> signature_receipt q.local' slot) =
  let q = Sign.sample input src ep ticks av cap nonce in
  let reply = Call.observed src.signer (input (F.transcript ep)) nonce in
  WS.native input src ep ticks av cap nonce alg expand v;
  W.signing_cursor input src ep ticks av cap nonce alg expand v;
  CV.after_signing input src ep ticks av cap nonce;
  match WS.record v ticks reply with | None -> () | Some slot ->
    let F.Signature prior bytes = slot.progress in
    let Some update = Atlas.KeySchedule.ActiveServerSignStep.resume (F.transcript ep) reply in
    assert (q.local'.conn == Sign.commit input ep.conn update);
    assert (q.outcome == N.Running /\ W.keys_for q.local' alg slot expand);
    assert (W.aligned q.local' (W.Verify bytes) slot);
    let Some cv = q.local'.conn.cs_model.model_handshake.hs_certificate_verify in
    assert (cv.TLS13.Wire.Generated.CertificateVerify.signature == bytes);
    let exact (ex:Traffic.expand alg{forall s l. ex s l == Traffic.native alg s l}) :
      Lemma (W.keys_for q.local' alg slot ex) =
      let key = Atlas.KeySchedule.Encoding.decode slot.server.value in
      assert (ex key Traffic.RecordKey == expand key Traffic.RecordKey /\ ex key Traffic.RecordIV == expand key Traffic.RecordIV) in
    FStar.Classical.forall_intro exact

let signing (#n:nat) (input:Sign.input n) (e:Controller.setup) (z:F.aligned e)
  (id offered cap:nat{let w = (fst (fst z)).world in cap <= w.output_left /\ w.work_left > 0})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server}) (src:Auth.source{WS.sign_entry n src c.local})
  (ticks:pos{c.local.pc == Ep.Server (Clock.Tick ticks)}) (alg:C.aead_alg)
  (expand:Traffic.expand alg{forall s l. expand s l == Traffic.native alg s l})
  (v:F.entry{F.lookup id (snd z) == Some v /\ v.progress == F.Certificate (F.transcript c.local) /\ W.keys_for c.local alg v expand})
  (nonce:option Atlas.KeySchedule.Signing.nonce) :
  Tot (u:F.aligned e{let st = fst (fst z) in let av = min offered (B.length c.pending) in
    let q = Sign.sample input src c.local ticks av cap nonce in
    let reply = Call.observed src.signer (input (F.transcript c.local)) nonce in
    fst (fst u) == T.driven e.kernel st id c av cap (min e.limits.per_drive st.world.work_left) (N.Drive id offered cap) q /\
    snd (fst u) == snd (fst z) /\
    F.control e u == WS.observed e.index (F.control e z) id offered cap ticks v reply /\
    (forall j. linked_at e z j ==> linked_at e u j)}) =
  let av = min offered (B.length c.pending) in let q = Sign.sample input src c.local ticks av cap nonce in
  let reply = Call.observed src.signer (input (F.transcript c.local)) nonce in
  WS.native input src c.local ticks av cap nonce alg expand v; sign_frame input src c.local ticks av cap nonce;
  sampled_receipt input src c.local ticks av cap alg expand v nonce;
  let u = WS.successor e z id offered cap c ticks v reply q in
  assert (snd u == (id,WS.record v ticks reply)::snd z);
  assert (F.lookup id (snd u) == WS.record v ticks reply);
  (match WS.record v ticks reply with | None -> () | Some slot -> assert (slot == {v with progress=slot.progress}));
  server_frame e z id offered cap c q u;
  u

module Refresh = Atlas.KeySchedule.ActiveAppRefreshLedger
module Joint = Atlas.KeySchedule.ActiveSharedRefresh
module Flight = Atlas.KeySchedule.ActivePairHelloGame
module Pair = Atlas.KeySchedule.ActivePairRefresh
module E = SSProve.Stopped

let live_origin (id:N.sid) (out:Refresh.resumed F.state) = let sample = fst out in
  match snd out with | E.Win -> False | E.Normal (s,db) ->
  origin_at sample.native db s.flights id

private let random_field (m:B.bytes_of_len 128) : r:C.secret{r == CL.raw_slice m 0 32} = FStar.Seq.slice m 0 32

#push-options "--z3rlimit 40"
let sampled_birth (d:N.directory) (e:Controller.setup) (z:Controller.joint e)
  (v:I.image{I.gate (Atlas.KeySchedule.ActiveRefreshInterpreter.leaves d) v.ep})
  (peer:C.x25519_public{H.peer_selected v.ep.conn peer}) (codec:G.functions) (x:X.functions{X.realizes x /\ e.dh == x})
  (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function)
  (old:F.cache) (id offered cap:nat{cap <= (fst z).world.output_left}) (c:Pair.cell (fst z) id{c.local == v.ep})
  (build:Flight.builder{forall r k. build r k == H.produce (H.header_of v.ep.conn) r k})
  (ready room:bool) (ticks:pos) (out:Refresh.resumed F.state{F.clean_result e z old id offered cap peer out}) :
  Lemma (requires (if G.selected d v.ep then
    let sample = fst out in let q = G.issue d codec x p v.ep (min offered (B.length c.pending)) cap sample.draw in
    sample.native == Joint.advance e.limits e.kernel id offered cap (fst z) c q /\
    sample.core == Joint.endpoint x (snd z) build ready room cap ticks sample.draw else False))
    (ensures live_origin id out) =
  I.exact_gate d v.ep;
  let sample,end_ = out in let E.Normal (s,db) = end_ in let E.Normal (receipt,mid) = sample.core in
  let (_,value)::_ = s.flights in assert (F.lookup id s.flights == value);
  match value with | None -> () | Some slot ->
  let Some material = sample.draw in let seed = Flight.exponent material in let pk = x.public seed in
  let Some shared = x.shared seed peer in
  let q = G.issue d codec x p v.ep (min offered (B.length c.pending)) cap sample.draw in
  let r = random_field material in DH.roundtrip pk;
  assert (receipt == Flight.finish build ready room cap ticks r (DH.encode pk));
  assert (build r pk == H.produce (H.header_of v.ep.conn) r pk);
  assert (slot.own == DH.encode pk /\ slot.transcript == (build r pk).transcript);
  let Some cell = sample.native.world.at id in
  assert (receipt.reply == N.Output q.emitted q.outcome);
  assert (q.outcome == N.Running /\ cell.local == q.local' /\ cell.live);
  assert (slot.progress == F.Hellos /\ cell.side == N.Server);
  hello_receipt cell.local slot;
  anchor d v peer codec x p (min offered (B.length c.pending)) cap material shared;
  birth d v peer codec x p (min offered (B.length c.pending)) cap material shared slot
    (Proj.trace Ep.project sample.native.past) db (Some? (mid.DB.exponents (DH.encode peer)));
  assert (linked cell.local slot (Proj.trace Ep.project sample.native.past) db)
#pop-options

module Plan = Atlas.KeySchedule.ActiveAppFlightPlan
module RNG = Atlas.KeySchedule.RandomTrace
module Start = Atlas.KeySchedule.ActiveClientStart
module Focus = Atlas.KeySchedule.ActiveFocusedDH

let refresh_others (e:Controller.setup) (z:Controller.joint e) (old:F.cache)
  (id offered cap:nat{cap <= (fst z).world.output_left}) (c:Pair.cell (fst z) id) (peer:C.x25519_public)
  (q:N.quantum Ep.local c.side (min offered (B.length c.pending)) cap)
  (out:Refresh.resumed F.state{(fst out).native == Joint.advance e.limits e.kernel id offered cap (fst z) c q /\
    F.clean_result e z old id offered cap peer out /\ F.preserved e z old id out}) :
  Lemma (forall j. j <> id /\ origin_at (fst z) (snd z) old j ==> live_origin j out) =
  let st,db = z in let sample,end_ = out in let E.Normal (s,after) = end_ in
  let (_,value)::_ = s.flights in
  Atlas.KeySchedule.ActiveSessionChain.drive_table st.world id c (min offered (B.length c.pending)) cap
    (min e.limits.per_drive st.world.work_left) q;
  let point (j:N.sid) : Lemma (j <> id /\ origin_at st db old j ==> live_origin j out) =
    if j <> id && origin_at st db old j then (
      assert (sample.native.world.at j == st.world.at j /\ F.lookup j s.flights == F.lookup j old);
      match F.lookup j old with | None -> () | Some v ->
      let Some cell = st.world.at j in
      eliminate exists (l:A.local) (sel:S.server_handshake_selection) (bit:bool).
        anchored cell.local.conn l sel /\ F.matches v l /\ F.tracked (Proj.trace Ep.project st.past) v l.shared bit db
      with (
        assert (F.tracked (Proj.trace Ep.project sample.native.past) v l.shared bit after);
        introduce exists (a:A.local) (b:S.server_handshake_selection) (h:bool).
          anchored cell.local.conn a b /\ F.matches v a /\ F.tracked (Proj.trace Ep.project sample.native.past) v a.shared h after
          with l sel bit and ())) in
  FStar.Classical.forall_intro point

private let retain (#a:Type0) (h:N.rng_history) (parse:TLS.Check.transcript) (limit:nat) (peer:C.x25519_public)
  (finish:Refresh.resume a) (step:E.handler TLS.Core.request TLS.Core.response DB.state)
  (prior:Refresh.sample -> prop) (d:D.dist Refresh.sample{D.supported d prior}) :
  Lemma (D.supported (Refresh.clocked_law h parse limit peer finish step d) (fun out -> prior (fst out))) =
  let keep (out:Refresh.resumed a) = prior (fst out) in let next = Refresh.clocked_joint h parse limit peer finish step in
  let each (sample:Refresh.sample) : Lemma (prior sample ==> D.supported (next sample) keep) =
    match sample.core with | E.Win -> () | E.Normal (receipt,mid) ->
      let done_ = finish (Refresh.record_draw h (Some? sample.draw)) in
      let sub = E.run (Refresh.read_turn parse limit peer done_ receipt) step mid in
      assert (next sample == D.map (Refresh.attach sample) sub);
      if prior sample then (D.supported_all sub (fun out -> keep (Refresh.attach sample out)); D.supported_map sub (Refresh.attach sample) keep) in
  FStar.Classical.forall_intro each; D.supported_mono d prior (fun sample -> D.supported (next sample) keep);
  D.supported_bind d next keep

let draw_origins (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat)
  (dir:N.directory) (f:End.parameters pub time n) (e:Controller.setup) (z:Controller.joint e) (old:F.cache)
  (id offered cap:nat{cap <= (fst z).world.output_left}) (c:Pair.cell (fst z) id)
  (ep:Ep.local{G.selected dir ep}) (limit:nat) (p:Plan.selection) :
  Lemma (let left v = Joint.advance e.limits e.kernel id offered cap (fst z) c
      (G.issue dir f.hello f.x f.p256 ep (min offered (B.length c.pending)) cap v) in
    let right = Joint.endpoint f.x (snd z) (Plan.build f.hello p.flight) (Flight.probe f.x p.pk) (Plan.room p.flight) cap p.ticks in
    D.supported (F.refresh_draw dir f e z old id offered cap c ep limit p)
      (fun out -> let sample = fst out in sample.Refresh.native == left sample.draw /\ sample.core == right sample.draw)) =
  [@@FStar.Attributes.inline_let_vc] let st = fst z in
  [@@FStar.Attributes.inline_let_vc] let db = snd z in
  [@@FStar.Attributes.inline_let_vc] let h = st.world.rng in
  [@@FStar.Attributes.inline_let_vc] let d = RNG.ideal_source f.policy (Start.representative h) 128 in
  [@@FStar.Attributes.inline_let_vc] let left v = Joint.advance e.limits e.kernel id offered cap st c
    (G.issue dir f.hello f.x f.p256 ep (min offered (B.length c.pending)) cap v) in
  [@@FStar.Attributes.inline_let_vc] let right = Joint.endpoint f.x db (Plan.build f.hello p.flight) (Flight.probe f.x p.pk) (Plan.room p.flight) cap p.ticks in
  [@@FStar.Attributes.inline_let_vc] let tag = Refresh.mark f.x p.pk db (Refresh.shares st) left right in
  [@@FStar.Attributes.inline_let_vc] let prior (sample:Refresh.sample) = sample.native == left sample.draw /\ sample.core == right sample.draw in
  [@@FStar.Attributes.inline_let_vc] let base = D.map #Joint.draw #Refresh.sample tag d in
  [@@FStar.Attributes.inline_let_vc] let finish = F.finish e.index {F.base=Controller.pc e z;flights=old} id offered cap p.pk in
  [@@FStar.Attributes.inline_let_vc] let step = Focus.step e.pr f.x e.parse in
  assert (F.refresh_draw dir f e z old id offered cap c ep limit p ==
    Refresh.clocked_law h e.parse limit p.pk finish step base) by
      (FStar.Tactics.norm [delta_only [`%F.refresh_draw;`%Refresh.refresh_draw;`%G.emit];iota;zeta]; FStar.Tactics.smt ());
  D.supported_all #Joint.draw d (fun v -> prior (tag v)); D.supported_map #Joint.draw #Refresh.sample d tag prior;
  retain h e.parse limit p.pk finish step prior base

let refresh_origins (st:T.state Ep.local) (db:DB.state) (old:F.cache) (id:N.sid) (out:Refresh.resumed F.state) =
  let sample = fst out in not sample.prior_hit /\ not sample.mismatch ==>
    live_origin id out /\ (forall j. origin_at st db old j ==> live_origin j out)

#push-options "--z3rlimit 40"
let refresh_link (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat) (#count:pos)
  (keys:Atlas.KeySchedule.ActiveCredentialUnion.provisioning count) (bs:list (Alias.binding keys)) (f:End.parameters pub time n)
  (clock:FStar.SizeT.t) (tail:N.kernel Ep.local{X.realizes f.x /\ Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (e:Controller.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.dh == f.x})
  (z:Controller.joint e) (old:F.cache) (id offered cap:nat{cap <= (fst z).world.output_left /\ (fst z).world.work_left > 0})
  (p:Plan.selection{Plan.select id (Controller.pc e z).arrivals == Some p}) (src:Atlas.KeySchedule.ActiveAuthBranches.source)
  (c:Pair.cell (fst z) id{Atlas.KeySchedule.ActiveSessionChain.slot (fst z).world (fst z).past id /\
    G.selected (Alias.directory bs) c.local})
  (v:I.image{v.ep == c.local /\ I.gate (Atlas.KeySchedule.ActiveRefreshInterpreter.leaves (Alias.directory bs)) v.ep})
  (ep:Atlas.KeySchedule.ActiveMixedRefresh.endpoint src p.ticks{ep == v.ep})
  (limit:nat{Atlas.KeySchedule.Primitives.agrees limit e.pr}) :
  Lemma (let law = F.refresh_draw (Alias.directory bs) f e z old id offered cap c ep limit p in
    D.supported law (refresh_origins (fst z) (snd z) old id)) =
  [@@FStar.Attributes.inline_let_vc] let dir = Alias.directory bs in
  [@@FStar.Attributes.inline_let_vc] let st = fst z in
  [@@FStar.Attributes.inline_let_vc] let db = snd z in
  [@@FStar.Attributes.inline_let_vc] let av = min offered (B.length c.pending) in
  Plan.current st.world st.past id c p; Plan.selected f.hello p.flight ep.conn p.pk ();
  let law = F.sampled keys bs f clock tail () e z old id offered cap p src c ep limit (fun _ -> 0.0R) (fun _ -> 0.0R) in
  draw_origins dir f e z old id offered cap c ep limit p;
  [@@FStar.Attributes.inline_let_vc] let origin (out:Refresh.resumed F.state) = let sample = fst out in
    sample.native == Joint.advance e.limits e.kernel id offered cap st c (G.issue dir f.hello f.x f.p256 ep av cap sample.draw) /\
    sample.core == Joint.endpoint f.x db (Plan.build f.hello p.flight) (Flight.probe f.x p.pk) (Plan.room p.flight) cap p.ticks sample.draw in
  [@@FStar.Attributes.inline_let_vc] let clean (out:Refresh.resumed F.state) = not (fst out).prior_hit /\ not (fst out).mismatch ==>
    F.clean_result e z old id offered cap p.pk out /\ F.preserved e z old id out in
  [@@FStar.Attributes.inline_let_vc] let post = refresh_origins st db old id in
  let each (out:Refresh.resumed F.state) : Lemma (origin out /\ clean out ==> post out) =
    if origin out && clean out && not (fst out).prior_hit && not (fst out).mismatch then (
      sampled_birth dir e z v p.pk f.hello f.x f.p256 old id offered cap c (Plan.build f.hello p.flight)
        (Flight.probe f.x p.pk) (Plan.room p.flight) p.ticks out;
      refresh_others e z old id offered cap c p.pk (G.issue dir f.hello f.x f.p256 ep av cap (fst out).draw) out) in
  FStar.Classical.forall_intro each;
  D.supported_conj law origin clean;
  D.supported_mono law (fun out -> origin out /\ clean out) post
#pop-options
