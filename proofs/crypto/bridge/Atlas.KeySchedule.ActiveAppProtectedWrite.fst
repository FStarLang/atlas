module Atlas.KeySchedule.ActiveAppProtectedWrite

module W = Atlas.KeySchedule.ActiveAppFlightWrite
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module Clock = Atlas.KeySchedule.ActiveServerClock
module EE = Atlas.KeySchedule.ActiveExtensionsLaw
module Cert = Atlas.KeySchedule.ActiveCertificateLaw
module CV = Atlas.KeySchedule.ActiveCertificateVerifyLaw
module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Alias = Atlas.KeySchedule.ActiveAliases
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Traffic = Atlas.KeySchedule.ActiveTrafficFinished
module X = Atlas.KeySchedule.Encoding
module Cr = TLS13.Crypto.Spec
module B = TLS13.Bytes
module D = SSProve.Distribution
module SZ = FStar.SizeT

type message = | Extensions | Certificate : Cert.chain -> message | Verify : b:B.bytes{B.length b <= 4096} -> message
let part (m:message) = match m with | Extensions -> F.EE | Certificate _ -> F.Cert | Verify _ -> F.CV

let packet (#n:nat) (f:Server.tools n) (alg:Cr.aead_alg) (m:message) (key:Cr.aead_key alg) (iv:Cr.aead_nonce) : B.bytes & B.bytes =
  match m with
  | Extensions -> f.extensions.body,f.extensions.packet alg key iv
  | Certificate chain -> let _,body,wire = f.certificate alg key iv chain in body,wire
  | Verify sigbytes -> f.verify alg key iv sigbytes

let issue (#n:nat) (f:Server.tools n) (alg:Cr.aead_alg) (expand:Traffic.expand alg)
  (ticks:pos) (m:message) (j:nat) (s:F.state) (id offered cap:nat) =
  match F.lookup id s.flights with | None -> None | Some v ->
    let bytes = X.decode v.server.value in
    let ordered = match v.progress,m with | F.Hellos,Extensions | F.Extensions _,Certificate _ | F.Certificate _,Verify _ -> true
      | F.Signature _ sigbytes,Verify bytes -> bytes = sigbytes | _ -> false in
    if B.length bytes <> 32 || not ordered then None else
    let body,wire = packet f alg m (expand bytes Traffic.RecordKey) (expand bytes Traffic.RecordIV) in
    let status = if cap < B.length wire || ticks = 1 then N.Failure else N.Running in
    Some (W.observe j s id offered cap (part m) body (N.Output (B.take (min cap (B.length wire)) wire) status))

let selected (ep:Ep.local) (m:message) =
  match m with
  | Extensions -> EE.selected ep
  | Certificate chain -> Cert.selected ep && (match ep.conn.cs_model.model_config.config_server with
      | Some cfg -> cfg.server_certificate_chain = chain | _ -> false)
  | Verify sigbytes -> CV.selected ep && (match ep.conn.cs_model.model_handshake.hs_certificate_verify with
      | Some cv -> cv.signature = sigbytes | _ -> false)

let aligned (ep:Ep.local) (m:message) (v:F.entry) =
  let t = F.transcript ep in match m with | Extensions -> v.progress == F.Hellos /\ v.transcript == t
  | Certificate _ -> v.progress == F.Extensions t | Verify bytes -> (match v.progress with
    | F.Certificate prior -> prior == t | F.Signature prior sigbytes -> prior == t /\ bytes == sigbytes | _ -> False)

let quantum (#n:nat) (f:Server.tools n) (ep:Ep.local) (m:message{selected ep m}) (av cap:nat) : N.quantum Ep.local N.Server av cap =
  match m with | Extensions -> EE.issue f.extensions ep av cap
  | Certificate _ -> Cert.issue f.certificate ep av cap
  | Verify _ -> CV.issue f.verify ep av cap

let routed (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (ep:Ep.local) (m:message{selected ep m}) (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma ((End.kernel keys bs f clock tail ()).drive N.Server ep h input cap work ==
    D.Return (quantum f.protected ep m (B.length input) cap)) =
  let d = Alias.directory bs in let k = End.kernel keys bs f clock tail () in
  let other = Atlas.KeySchedule.ActiveNamedOfferLaw.kernel f.profiles (End.after_offer f tail) in
  let sk = Server.kernel keys bs f.protected f.policy other in
  (match m with | Extensions | Certificate _ | Verify _ -> ());
  assert (not (Atlas.KeySchedule.ActiveServerStartupInstance.select ep) /\ not (Atlas.KeySchedule.ActiveServerStartupInstance.awaits_hello ep) /\
    not (Atlas.KeySchedule.ActiveServerHelloIngress.selected ep));
  assert (not (Atlas.KeySchedule.ActiveServerRefreshRefusal.selected d ep) /\
    not (Atlas.KeySchedule.ActiveClassicalFlight.selected d ep) /\ not (Atlas.KeySchedule.ActiveHybridServerFlight.selected d ep));
  assert (k.drive N.Server ep h input cap work == sk.drive N.Server ep h input cap work);
  let rest = Server.writes f.protected other in
  (match Server.route bs ep with | None -> () | Some b ->
    assert (not (Atlas.KeySchedule.ActiveProductionLaw.selected n ep));
    let src = Server.source keys b ep.conn.cs_model.model_config in
    assert (not (Atlas.KeySchedule.ActiveSigningLaw.selected n src ep)));
  assert (sk.drive N.Server ep h input cap work == rest.drive N.Server ep h input cap work);
  match m with | Extensions | Certificate _ | Verify _ -> ()

let keys_for (ep:Ep.local) (alg:Cr.aead_alg) (v:F.entry) (expand:Traffic.expand alg) =
  let w = ep.conn.cs_model.model_record.record_write in let bytes = X.decode v.server.value in
  w.alg == alg /\ B.length bytes == 32 /\
  (if B.length bytes = 32 then w.key == Some (expand bytes Traffic.RecordKey) /\ w.static_iv == Some (expand bytes Traffic.RecordIV) else False)

module Install = Atlas.KeySchedule.ActiveInstallLaw
module S = TLS13.Spec.StateMachine
module K = TLS13.Keys
module Sch = TLS13.Impl.Server.Schedule

let installed (#bound:nat) (tab:Install.tables bound)
  (ep:Ep.local{Install.selected bound ep /\ Sch.installation_kind ep.conn ==
    Some TLS13.Impl.Server.Types.LocalInstallServerHandshakeTrafficKeys})
  (av cap:nat) (v:F.entry{v.transcript == F.transcript ep}) (shared:Cr.x25519_shared_secret)
  (bit:bool) (db:TLS.Components.state{F.resident v shared bit db})
  (expand:Traffic.expand (S.negotiated_aead_alg ep.conn.cs_model.model_handshake){
    forall s l. expand s l == Traffic.native (S.negotiated_aead_alg ep.conn.cs_model.model_handshake) s l}) :
  Lemma (requires ep.conn.cs_model.model_handshake.hs_keys.ks_handshake_secret ==
    Some (K.handshake_secret (K.early_secret B.empty) shared))
    (ensures keys_for (Install.issue tab ep av cap).local'
      (S.negotiated_aead_alg ep.conn.cs_model.model_handshake) v expand) =
  let h = ep.conn.cs_model.model_handshake in let alg = S.negotiated_aead_alg h in
  let base = K.handshake_secret (K.early_secret B.empty) shared in
  let secret = K.server_handshake_traffic_secret base (Cr.sha256 v.transcript) in
  assert (v.server.value == X.encode secret); X.decode_encode secret;
  let material = tab S.TrafficHandshake S.TrafficWrite alg base v.transcript in
  let ev = {S.install_role=S.ServerEndpoint; install_payload={S.install_epoch=S.TrafficHandshake;
    install_direction=S.TrafficWrite; install_material=material}} in
  let after = TLS13.Impl.ConnectionState.Model.installed_traffic_keys_for_role_state ep.conn ev in
  let q = Install.issue tab ep av cap in assert (q.local'.conn == after)

let read_install (#bound:nat) (tab:Install.tables bound)
  (ep:Ep.local{Install.selected bound ep /\ Sch.installation_kind ep.conn ==
    Some TLS13.Impl.Server.Types.LocalInstallClientHandshakeTrafficKeys})
  (av cap:nat) (alg:Cr.aead_alg) (expand:Traffic.expand alg) (v:F.entry{keys_for ep alg v expand}) :
  Lemma (let ep' = (Install.issue tab ep av cap).local' in
    keys_for ep' alg v expand /\ F.transcript ep' == F.transcript ep) =
  let h = ep.conn.cs_model.model_handshake in let Some base = h.hs_keys.ks_handshake_secret in
  let material = tab S.TrafficHandshake S.TrafficRead (S.negotiated_aead_alg h) base h.hs_transcript in
  let ev = {S.install_role=S.ServerEndpoint; install_payload={S.install_epoch=S.TrafficHandshake;
    install_direction=S.TrafficRead; install_material=material}} in
  let after = TLS13.Impl.ConnectionState.Model.installed_traffic_keys_for_role_state ep.conn ev in
  assert ((Install.issue tab ep av cap).local'.conn == after)

module Bounds = TLS13.Impl.ConnectionState.Bounds
module ST = TLS13.Impl.Server.Types

let install_pair (#bound:nat) (tab:Install.tables bound)
  (ep:Ep.local{Install.selected bound ep /\ Atlas.KeySchedule.ActiveServerInstallStep.enabled ep.conn /\
    ep.conn.cs_model.model_control == S.ControlHandshaking S.HsServerHelloSent /\
    Sch.installation_kind ep.conn == Some ST.LocalInstallServerHandshakeTrafficKeys /\
    ep.conn.cs_model.model_config.config_role == S.ServerEndpoint /\
    (let h = ep.conn.cs_model.model_handshake in None? h.hs_keys.ks_client_handshake_traffic /\
      None? h.hs_keys.ks_server_handshake_traffic /\ None? h.hs_encrypted_extensions /\
      None? h.hs_certificate /\ None? h.hs_certificate_verify /\ not h.hs_certificate_verify_verified /\
      None? h.hs_buffers.hb_certificate_leaf_der /\ None? h.hs_buffers.hb_certificate_verify_input /\
      B.length h.hs_transcript + 6 <= Bounds.max_transcript_len) /\
    (match ep.conn.cs_model.model_config.config_server with | None -> False | Some cfg ->
      0 < B.length cfg.server_certificate_chain /\ B.length cfg.server_certificate_chain <= Bounds.max_server_certificate_chain_len)})
  (ticks:pos{ticks > 2 /\ ep.pc == Ep.Server (Clock.Tick ticks)})
  (av1 cap1 av2 cap2:nat) (v:F.entry{v.progress == F.Hellos /\ v.transcript == F.transcript ep})
  (shared:Cr.x25519_shared_secret) (bit:bool) (db:TLS.Components.state{F.resident v shared bit db})
  (expand:Traffic.expand (S.negotiated_aead_alg ep.conn.cs_model.model_handshake){
    forall s l. expand s l == Traffic.native (S.negotiated_aead_alg ep.conn.cs_model.model_handshake) s l}) :
  Lemma (requires ep.conn.cs_model.model_handshake.hs_keys.ks_handshake_secret ==
    Some (K.handshake_secret (K.early_secret B.empty) shared))
    (ensures (let w = Install.issue tab ep av1 cap1 in
      match Install.selected bound w.local' with | false -> False | true ->
      let r = Install.issue tab w.local' av2 cap2 in w.outcome == N.Running /\ r.outcome == N.Running /\
      r.local'.pc == Ep.Server (Clock.Tick (ticks-2)) /\ selected r.local' Extensions /\
      aligned r.local' Extensions v /\ keys_for r.local' (S.negotiated_aead_alg ep.conn.cs_model.model_handshake) v expand)) =
  installed tab ep av1 cap1 v shared bit db expand;
  Install.handshake_next tab ep ticks av1 cap1;
  let w = Install.issue tab ep av1 cap1 in let Some ev = Atlas.KeySchedule.ActiveServerInstall.event ep.conn in
  let after = TLS13.Impl.ConnectionState.Model.installed_traffic_keys_for_role_state ep.conn ev in
  assert (w.local'.conn == after);
  read_install tab w.local' av2 cap2 (S.negotiated_aead_alg ep.conn.cs_model.model_handshake) expand v;
  EE.after_reader tab w.local' (ticks-1) av2 cap2;
  let Some ev' = Atlas.KeySchedule.ActiveServerInstall.event after in
  let last = TLS13.Impl.ConnectionState.Model.installed_traffic_keys_for_role_state after ev' in
  let r = Install.issue tab w.local' av2 cap2 in
  assert (r.local'.pc == Ep.Server (Clock.boundary (ticks-2) last))

private let actual (#n:nat) (f:Server.tools n) (ep:Ep.local) (m:message{selected ep m})
  (ticks:pos{ep.pc == Ep.Server (Clock.Tick ticks)}) (av cap:nat) :
  Lemma (let w = ep.conn.cs_model.model_record.record_write in
    let body,wire = packet f w.alg m (Some?.v w.key) (Some?.v w.static_iv) in let q = quantum f ep m av cap in
    q.draws == [] /\ q.milestones == [] /\ q.emitted == B.take (min cap (B.length wire)) wire /\
    q.outcome == (if cap < B.length wire || ticks = 1 then N.Failure else N.Running) /\
    F.transcript q.local' == B.append (F.transcript ep) body /\
    (let w' = q.local'.conn.cs_model.model_record.record_write in
     w'.alg == w.alg /\ w'.key == w.key /\ w'.static_iv == w.static_iv) /\
    (q.outcome == N.Running ==> ticks > 1 /\ q.local'.pc == Ep.Server (Clock.Tick (ticks-1)))) =
  let w = ep.conn.cs_model.model_record.record_write in let Some k = w.key in let Some iv = w.static_iv in
  match m with
  | Extensions ->
    let wire = f.extensions.packet w.alg k iv in let after = EE.sent f.extensions ep.conn wire in
    let q = EE.issue f.extensions ep av cap in assert (q.local'.conn == after);
    if cap >= B.length wire then (if ticks = 1 then () else ())
  | Certificate chain ->
    let cert,body,wire = f.certificate w.alg k iv chain in let after = Cert.sent ep.conn chain cert body wire in
    let q = Cert.issue f.certificate ep av cap in assert (q.local'.conn == after);
    if cap >= B.length wire then (if ticks = 1 then () else ())
  | Verify sigbytes ->
    let Some cv = ep.conn.cs_model.model_handshake.hs_certificate_verify in let body,wire = f.verify w.alg k iv sigbytes in
    let after = CV.sent ep.conn cv body wire in let q = CV.issue f.verify ep av cap in assert (q.local'.conn == after);
    if cap >= B.length wire then (if ticks = 1 then () else ())

private let prefix_length (b:B.bytes) (n:nat{n <= B.length b}) : Lemma (B.length (B.take n b) == n) = ()

private let computed (#n:nat) (f:Server.tools n) (alg:Cr.aead_alg) (expand:Traffic.expand alg)
  (ep:Ep.local) (m:message{selected ep m}) (ticks:pos{ep.pc == Ep.Server (Clock.Tick ticks)})
  (s:F.state) (j id offered cap av:nat)
  (v:F.entry{F.lookup id s.flights == Some v /\ aligned ep m v /\ keys_for ep alg v expand}) :
  Lemma (let bytes = X.decode v.server.value in
    let body,_ = packet f alg m (expand bytes Traffic.RecordKey) (expand bytes Traffic.RecordIV) in
    let q = quantum f ep m av cap in
    issue f alg expand ticks m j s id offered cap ==
      Some (W.observe j s id offered cap (part m) body (N.Output q.emitted q.outcome))) =
  actual f ep m ticks av cap;
  match m with | Extensions | Certificate _ | Verify _ -> ()

let drive (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (z:F.aligned e)
  (id offered cap:nat{let w = (fst (fst z)).world in cap <= w.output_left /\ w.work_left > 0})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server})
  (m:message{selected c.local m}) (ticks:pos{c.local.pc == Ep.Server (Clock.Tick ticks)})
  (alg:Cr.aead_alg) (expand:Traffic.expand alg) (v:F.entry{F.lookup id (snd z) == Some v /\ aligned c.local m v /\ keys_for c.local alg v expand}) :
  Tot (u:F.aligned e{T.step e.limits e.kernel (fst (fst z)) (N.Drive id offered cap) == D.Return (fst (fst u)) /\
    snd (fst u) == snd (fst z) /\
    issue f.protected alg expand ticks m e.index (F.control e z) id offered cap == Some (F.control e u) /\
    (let q = quantum f.protected c.local m (min offered (B.length c.pending)) cap in
     F.lookup id (snd u) == (if q.outcome = N.Running then Some {v with progress=(match m with
       | Extensions -> F.Extensions (F.transcript q.local') | Certificate _ -> F.Certificate (F.transcript q.local')
       | Verify _ -> F.Signed (F.transcript q.local'))} else None) /\
     (q.outcome == N.Running ==> (match (fst (fst u)).world.at id with | None -> False | Some cell ->
       cell.live /\ cell.local == q.local' /\ cell.local.pc == Ep.Server (Clock.Tick (ticks-1)) /\
       keys_for cell.local alg v expand)))}) =
  let st,db = fst z in let ep = c.local in let av = min offered (B.length c.pending) in let q = quantum f.protected ep m av cap in
  let input = B.take av c.pending in prefix_length c.pending av;
  routed keys bs f clock tail () ep m st.world.rng input cap (min e.limits.per_drive st.world.work_left);
  actual f.protected ep m ticks av cap;
  let bytes = X.decode v.server.value in let body,wire = packet f.protected alg m (expand bytes Traffic.RecordKey) (expand bytes Traffic.RecordIV) in
  let r = N.Output q.emitted q.outcome in
  computed f.protected alg expand ep m ticks (F.control e z) e.index id offered cap av v;
  let u = W.turn e z id offered cap c (part m) body r q in
  match m with
  | Extensions -> F.extensions_cursor f.protected.extensions ep av cap (snd z) id v; u
  | Certificate _ -> F.certificate_cursor f.protected.certificate ep av cap (snd z) id v; u
  | Verify _ -> F.verify_cursor f.protected.verify ep av cap (snd z) id v; u

module SignLaw = Atlas.KeySchedule.ActiveSigningLaw
module Signing = Atlas.KeySchedule.Signing
module Call = Atlas.KeySchedule.ActiveSigningCall
module Update = Atlas.KeySchedule.ActiveServerSignStep
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module BS = Atlas.KeySchedule.ActiveBufferedSigner

let signed_message (reply:Call.reply) (ticks:pos) =
  match reply with
  | true,Some bytes -> if ticks > 1 && B.length bytes <= 4096 then Some (Verify bytes) else None
  | _ -> None

let signing_cursor (#n:nat) (input:SignLaw.input n) (src:Auth.source)
  (ep:BS.endpoint{SignLaw.selected n src ep}) (ticks:pos{ep.pc == Ep.Server (Clock.Tick ticks)})
  (av cap:nat) (nonce:option Signing.nonce) (alg:Cr.aead_alg) (expand:Traffic.expand alg)
  (v:F.entry{v.progress == F.Certificate (F.transcript ep) /\ keys_for ep alg v expand}) :
  Lemma (let t = F.transcript ep in let reply = Call.observed src.signer (input t) nonce in
    let q = SignLaw.sample input src ep ticks av cap nonce in
    q.attempts == [{N.transcript=t;result=snd reply}] /\ q.draws == [(32,fst reply)] /\ q.milestones == [] /\
    (match signed_message reply ticks with | None -> q.outcome == N.Failure
     | Some m -> q.outcome == N.Running /\ q.local'.pc == Ep.Server (Clock.Tick (ticks-1)) /\
       aligned q.local' m v /\ keys_for q.local' alg v expand /\
       (match m,q.local'.conn.cs_model.model_handshake.hs_certificate_verify with
        | Verify bytes,Some cv -> cv.TLS13.Wire.Generated.CertificateVerify.signature == bytes | _,_ -> False))) =
  let t = F.transcript ep in let reply = Call.observed src.signer (input t) nonce in
  let q = SignLaw.sample input src ep ticks av cap nonce in
  assert (BS.resume ep (SignLaw.replay input ep.conn ticks av cap) reply == Some q);
  let Some u = Update.resume t reply in let after = SignLaw.commit input ep.conn u in
  assert (q.local'.conn == after);
  match u.cv with | None -> assert (q.outcome == N.Failure)
  | Some cv -> Cert.boundary ticks after

module Walk = Atlas.KeySchedule.ActiveAppCachedWalk
module O = SSProve.Oracle
module E = SSProve.Stopped

type address = {alg:Cr.aead_alg; ticks:pos; msg:message}
type locate = F.state -> N.sid -> option address
type expansions = alg:Cr.aead_alg -> Traffic.expand alg

let dispatch (#n:nat) (f:Server.tools n) (expand:expansions) (at:locate) (e:C.setup) (rest:Walk.drive e) : Walk.drive e =
  fun s a -> match a with | N.Drive id offered cap ->
    (match at s id with | None -> rest s a | Some x ->
      match issue f x.alg (expand x.alg) x.ticks x.msg e.index s id offered cap with
      | Some next -> O.Ret next | None -> rest s a)
    | _ -> rest s a

let normal (#n:nat) (f:Server.tools n) (expand:expansions) (at:locate) (e:C.setup)
  (rest:Walk.drive e) (norm:Walk.normalized e rest) : Walk.normalized e (dispatch f expand at e rest) =
  fun s a db -> match a with | N.Drive id offered cap ->
    (match at s id with | None -> norm s a db | Some x ->
      match issue f x.alg (expand x.alg) x.ticks x.msg e.index s id offered cap with
      | Some _ -> () | None -> norm s a db)
    | _ -> norm s a db

private let point_mass (#a #b:Type0) (x:a) (p:a -> Tot b) (d:D.dist b{d == D.Return #b (p x)}) (test:b -> Tot FStar.Real.real) :
  Lemma (D.expect #a (D.Return #a x) (fun y -> test (p y)) == D.expect #b d test) = ()

private let ret (e:C.setup) (s:F.state) (db:TLS.Components.state)
  (cmd:Atlas.KeySchedule.ActiveAppScheduler.code F.state{cmd == O.Ret s}) :
  Lemma (E.run cmd (C.step e) db == D.Return #(E.result (F.state & TLS.Components.state)) (E.Normal (s,db))) = ()

let law (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (z:F.aligned e)
  (expand:expansions) (at:locate) (rest:Walk.drive e)
  (id offered cap:nat{Walk.enabled e (F.control e z) (N.Drive id offered cap)})
  (x:address{at (F.control e z) id == Some x})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server /\
    selected c.local x.msg /\ c.local.pc == Ep.Server (Clock.Tick x.ticks)})
  (v:F.entry{F.lookup id (snd z) == Some v /\ aligned c.local x.msg v /\ keys_for c.local x.alg v (expand x.alg)}) :
  Tot (d:D.dist (Walk.branch e){let st,db = fst z in let a = N.Drive id offered cap in
    let cmd = dispatch f.protected expand at e rest (F.control e z) a in
    (forall l. D.expect d (fun b -> l (fst (Walk.boundary e b))) == D.expect (T.step e.limits e.kernel st a) l) /\
    (forall r. D.expect d (fun b -> r (snd (Walk.boundary e b))) == D.expect (E.run cmd (C.step e) db) r) /\
    D.probability d Inr? == 0.0R}) =
  let st,db = fst z in let a = N.Drive id offered cap in
  Atlas.KeySchedule.ActiveAppQuiet.decide e.limits e.kernel st.world
    (Atlas.KeySchedule.ActiveAppQuiet.replay e.limits st.world.public_log) a;
  let u = drive keys bs f clock tail () e z id offered cap c x.msg x.ticks x.alg (expand x.alg) v in
  let cmd = dispatch f.protected expand at e rest (F.control e z) a in
  assert (cmd == O.Ret (F.control e u));
  [@@FStar.Attributes.inline_let_vc] let b:Walk.branch e = Inl u in
  [@@FStar.Attributes.inline_let_vc] let d = D.Return #(Walk.branch e) b in
  ret e (F.control e u) db cmd;
  assert (snd (fst u) == db);
  assert (Walk.boundary e b == (fst (fst u),E.Normal (F.control e u,snd (fst u)))) by (FStar.Tactics.trefl ());
  assert (Walk.boundary e b == (fst (fst u),E.Normal (F.control e u,db)));
  assert (E.run cmd (C.step e) db == D.Return #(E.result (F.state & TLS.Components.state)) (snd (Walk.boundary e b)));
  assert (T.step e.limits e.kernel st a == D.Return #(T.state Ep.local) (fst (Walk.boundary e b)));
  let left (l:T.state Ep.local -> Tot FStar.Real.real) :
    Lemma (D.expect d (fun t -> l (fst (Walk.boundary e t))) == D.expect (T.step e.limits e.kernel st a) l) =
    point_mass #(Walk.branch e) #(T.state Ep.local) b (fun t -> fst (Walk.boundary e t)) (T.step e.limits e.kernel st a) l in
  let right (r:E.result (F.state & TLS.Components.state) -> Tot FStar.Real.real) :
    Lemma (D.expect d (fun t -> r (snd (Walk.boundary e t))) == D.expect (E.run cmd (C.step e) db) r) =
    point_mass #(Walk.branch e) #(E.result (F.state & TLS.Components.state)) b (fun t -> snd (Walk.boundary e t)) (E.run cmd (C.step e) db) r in
  FStar.Classical.forall_intro left; FStar.Classical.forall_intro right;
  assert (D.probability #(Walk.branch e) d Inr? == 0.0R) by (FStar.Tactics.trefl ());
  d
