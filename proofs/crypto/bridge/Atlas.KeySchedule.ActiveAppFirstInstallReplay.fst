module Atlas.KeySchedule.ActiveAppFirstInstallReplay

module R = Atlas.KeySchedule.ActiveAppWriterReplay
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module F = Atlas.KeySchedule.ActiveAppFlightCache
module Flight = Atlas.KeySchedule.ActiveClassicalFlight
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module N = Atlas.KeySchedule.ActiveHandshake
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module Read = Atlas.KeySchedule.ActiveServerHelloIngress
module D = SSProve.Distribution
module B = TLS13.Bytes
module SZ = FStar.SizeT
module Cr = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module Ag = Atlas.KeySchedule.ActiveAppWriterAgreement
module A = Atlas.KeySchedule.ActiveAgreement
module K = TLS13.Keys
module Install = Atlas.KeySchedule.ActiveInstallLaw
module EE = Atlas.KeySchedule.ActiveExtensionsLaw
module CM = TLS13.Impl.ConnectionState.Model
module Clock = Atlas.KeySchedule.ActiveServerClock
module Cert = Atlas.KeySchedule.ActiveCertificateLaw
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module BS = Atlas.KeySchedule.ActiveBufferedSigner
module ST = TLS13.Impl.Server.Types
module P = Atlas.KeySchedule.ActiveProductionLaw
module CV = Atlas.KeySchedule.ActiveCertificateVerifyLaw

let signing_limit = 16762 + 19 + TLS13.Impl.ConnectionState.Bounds.max_server_certificate_chain_len

let valid (ep:Ep.local) = Ep.synchronized ep /\ ST.server_end_to_end_invariant ep.conn
let provisioned (ep:Ep.local) (chain:B.bytes) =
  exists (src:Auth.source). src.cred.identity == chain /\ src.cfg == ep.conn.cs_model.model_config

let origin (ep:Ep.local) =
  exists (l:A.local) (sel:CS.server_handshake_selection).
    Ag.anchored ep.conn l sel /\ F.transcript ep == A.hellos l.messages /\
    ep.conn.cs_model.model_handshake.hs_keys.ks_handshake_secret == Some (A.hs l)

private let frame (ep:Ep.local{origin ep}) (u:Ep.local{Ag.hello_fields u.conn == Ag.hello_fields ep.conn /\
  F.transcript u == F.transcript ep /\ u.conn.cs_model.model_handshake.hs_keys.ks_handshake_secret ==
  ep.conn.cs_model.model_handshake.hs_keys.ks_handshake_secret}) : Lemma (origin u) =
  eliminate exists (l:A.local) (sel:CS.server_handshake_selection). Ag.anchored ep.conn l sel /\
    F.transcript ep == A.hellos l.messages /\ ep.conn.cs_model.model_handshake.hs_keys.ks_handshake_secret == Some (A.hs l)
  with (introduce exists (m:A.local) (s:CS.server_handshake_selection). Ag.anchored u.conn m s /\
    F.transcript u == A.hellos m.messages /\ u.conn.cs_model.model_handshake.hs_keys.ks_handshake_secret == Some (A.hs m)
    with l sel and ())

let material (ep:Ep.local) (alg:Cr.aead_alg) (seq:nat) (hello:B.bytes) =
  let h = ep.conn.cs_model.model_handshake in let w = ep.conn.cs_model.model_record.record_write in
  match h.hs_keys.ks_handshake_secret with | None -> False | Some base ->
    let secret = K.server_handshake_traffic_secret base (Cr.sha256 hello) in
    w.epoch == TLS13.Record.Spec.Handshake /\ w.seq == seq /\ w.alg == alg /\
    w.key == Some (K.derive_aead_key alg secret) /\ w.static_iv == Some (K.derive_aead_iv secret)

let writer (ep:Ep.local) (alg:Cr.aead_alg) = material ep alg 0 (F.transcript ep)

module RK = Atlas.KeySchedule.ActiveServerReadKeys

let credential (ep:Ep.local) (chain:B.bytes) =
  let m = ep.conn.cs_model in
  match m.model_config.config_server,m.model_handshake.hs_server_selection with
  | Some cfg,Some sel ->
    cfg.CS.server_credential_identity == chain /\ sel.CS.server_selected_credential == chain /\
    sel.CS.server_selected_signature_scheme == TLS13.Types.Ecdsa_secp256r1_sha256 /\
    FStar.List.Tot.mem sel.CS.server_selected_signature_scheme m.model_config.config_signature_schemes
  | _,_ -> False

let certificate (ep:Ep.local) (v:R.image) =
  valid ep /\ provisioned ep v.chain /\ credential ep v.chain /\ Cert.selected ep /\ ep.pc == Ep.Server (Clock.Tick v.ticks) /\
  B.length (P.hello ep.conn.cs_model.model_handshake) <= 16762 /\ B.length (F.transcript ep) <= 16762 + 6 /\
  (match ep.conn.cs_model.model_config.config_server with | None -> False | Some cfg -> cfg.CS.server_certificate_chain == v.chain) /\
  (exists (l:A.local) (sel:CS.server_handshake_selection).
    Ag.anchored ep.conn l sel /\ ep.conn.cs_model.model_handshake.hs_keys.ks_handshake_secret == Some (A.hs l) /\
    F.transcript ep == B.append (A.hellos l.messages) (TLS13.Wire.Spec.serialize_handshake EE.message) /\
    material ep v.alg 1 (A.hellos l.messages)) /\ RK.reads ep.conn v.alg

let prepared (ep:Ep.local) (v:R.image) =
  let m = ep.conn.cs_model in let h = m.model_handshake in
  valid ep /\ provisioned ep v.chain /\ credential ep v.chain /\ origin ep /\ m.model_config.config_role == CS.ServerEndpoint /\
  None? h.hs_encrypted_extensions /\ None? h.hs_certificate /\ None? h.hs_certificate_verify /\
  not h.hs_certificate_verify_verified /\ None? h.hs_buffers.hb_certificate_leaf_der /\
  None? h.hs_buffers.hb_certificate_verify_input /\
  (match m.model_config.config_server with | None -> False | Some cfg ->
    cfg.CS.server_certificate_chain == v.chain /\ 0 < B.length v.chain /\
    B.length v.chain <= TLS13.Impl.ConnectionState.Bounds.max_server_certificate_chain_len) /\
  (not (R.WriteInstall? v.stage) ==> writer ep v.alg)

module Sig = Atlas.KeySchedule.ActiveSigningLaw

let certificate_body (chain:Cert.chain) =
  TLS13.Wire.Spec.serialize_handshake (TLS13.Messages.Certificate (TLS13.Impl.Server.Send.mk_cert_witness chain))

let signing (n:nat) (ep:Ep.local) (v:R.image) =
  credential ep v.chain /\ ep.pc == Ep.Server (Clock.Tick v.ticks) /\
  B.length (F.transcript ep) <= signing_limit /\ B.length (P.hello ep.conn.cs_model.model_handshake) <= 16762 /\
  ep.conn.cs_model.model_record.record_write.alg == v.alg /\
  (forall (src:Auth.source). src.cred.identity == v.chain /\ src.cfg == ep.conn.cs_model.model_config ==>
    BS.ready ep v.ticks src v.chain) /\
  (match ep.conn.cs_model.model_config.config_server with | None -> False | Some cfg ->
    cfg.CS.server_credential_identity == v.chain /\ cfg.CS.server_certificate_chain == v.chain) /\
  0 < B.length v.chain /\ B.length v.chain <= TLS13.Impl.ConnectionState.Bounds.max_server_certificate_chain_len /\
  (B.length (F.transcript ep) <= n ==> Sig.selected_leaf n v.chain ep) /\
  (forall (src:Atlas.KeySchedule.ActiveAuthBranches.source). src.cred.identity == v.chain /\ B.length (F.transcript ep) <= n ==>
    Atlas.KeySchedule.ActiveAppWriterSign.sign_entry n src ep) /\
  (exists (l:A.local) (sel:CS.server_handshake_selection). Ag.anchored ep.conn l sel /\
    ep.conn.cs_model.model_handshake.hs_keys.ks_handshake_secret == Some (A.hs l) /\
    F.transcript ep == B.append (B.append (A.hellos l.messages) (TLS13.Wire.Spec.serialize_handshake EE.message)) (certificate_body v.chain) /\
    material ep v.alg 2 (A.hellos l.messages)) /\ RK.reads ep.conn v.alg

let verify_table (n:nat) = n >= 16762 && n >= TLS13.Impl.ConnectionState.Bounds.max_transcript_len
let address (ep:Ep.local) (v:R.image) =
  valid ep /\ provisioned ep v.chain /\ credential ep v.chain /\
  ep.pc == Ep.Server (Clock.Tick v.ticks) /\ ep.conn.cs_model.model_record.record_write.alg == v.alg /\
  RK.reads ep.conn v.alg

let verifying (ep:Ep.local) (v:R.image) =
  address ep v /\ CV.selected ep /\ B.length (F.transcript ep) <= signing_limit /\
  B.length (P.hello ep.conn.cs_model.model_handshake) <= 16762

let producing (n:nat) (ep:Ep.local) (v:R.image) =
  address ep v /\ P.selected n ep /\
  (match ep.conn.cs_model.model_handshake.hs_certificate_verify with | Some cv ->
    TLS13.Wire.Semantics.certificateVerify_scheme cv == TLS13.Types.Ecdsa_secp256r1_sha256 | None -> False)

let install_stage (n:nat) (v:R.image) = R.WriteInstall? v.stage || (n >= 16762 && (R.ReadInstall? v.stage || R.Extensions? v.stage || R.Certificate? v.stage || R.Sign? v.stage)) || (verify_table n && (R.Verify? v.stage || R.Finished? v.stage))

let signing_keys (n:nat) (ep:Ep.local) (v:R.image{signing n ep v})
  (slot:F.entry) (ts:Atlas.KeySchedule.ActiveAppPeerHistory.past)
  (db:TLS.Components.state{Ag.linked ep slot ts db}) :
  Lemma (let t = B.append (B.append slot.transcript (TLS13.Wire.Spec.serialize_handshake EE.message)) (certificate_body v.chain) in
    F.transcript ep == t /\
    (forall (expand:Atlas.KeySchedule.ActiveTrafficFinished.expand v.alg).
      (forall s l. expand s l == Atlas.KeySchedule.ActiveTrafficFinished.native v.alg s l) ==>
      Atlas.KeySchedule.ActiveAppProtectedWrite.keys_for ep v.alg slot expand)) =
  eliminate exists (l:A.local) (sel:CS.server_handshake_selection) (bit:bool).
    Ag.anchored ep.conn l sel /\ F.matches slot l /\ F.tracked ts slot l.shared bit db with (
    eliminate exists (m:A.local) (s:CS.server_handshake_selection). Ag.anchored ep.conn m s /\
      ep.conn.cs_model.model_handshake.hs_keys.ks_handshake_secret == Some (A.hs m) /\
      F.transcript ep == B.append (B.append (A.hellos m.messages) (TLS13.Wire.Spec.serialize_handshake EE.message)) (certificate_body v.chain) /\
      material ep v.alg 2 (A.hellos m.messages) with (
        assert (l.shared == m.shared /\ l.messages.ch == m.messages.ch /\ l.messages.sh == m.messages.sh);
        assert (slot.server.value == Atlas.KeySchedule.Encoding.encode (A.sht l)); Atlas.KeySchedule.Encoding.decode_encode (A.sht l)))

let stage (n:nat) (ep:Ep.local) (v:R.image) =
  if R.Certificate? v.stage then certificate ep v else
    prepared ep v /\ ep.pc == Ep.Server (Clock.Tick v.ticks) /\
    (if R.Extensions? v.stage then EE.selected ep /\ RK.reads ep.conn v.alg else
      R.installing n ep v /\ Atlas.KeySchedule.ServerKeyInstallation.application_uninstalled ep.conn)

module W = Atlas.KeySchedule.ActiveAppProtectedWrite
module Traffic = Atlas.KeySchedule.ActiveTrafficFinished
module X = Atlas.KeySchedule.Encoding

let extensions (ep:Ep.local) (img:R.image{img.stage == R.Extensions /\ prepared ep img})
  (slot:F.entry{F.Hellos? slot.progress}) (ts:Atlas.KeySchedule.ActiveAppPeerHistory.past)
  (db:TLS.Components.state{Ag.linked ep slot ts db}) (expand:Traffic.expand img.alg{
    forall s l. expand s l == Traffic.native img.alg s l}) :
  Lemma (W.aligned ep W.Extensions slot /\ W.keys_for ep img.alg slot expand) =
  eliminate exists (l:A.local) (sel:CS.server_handshake_selection) (bit:bool).
    Ag.anchored ep.conn l sel /\ F.matches slot l /\ F.tracked ts slot l.shared bit db with (
    eliminate exists (other:A.local) (s:CS.server_handshake_selection). Ag.anchored ep.conn other s /\
      F.transcript ep == A.hellos other.messages /\ ep.conn.cs_model.model_handshake.hs_keys.ks_handshake_secret == Some (A.hs other)
    with (
      assert (l.shared == other.shared /\ l.messages.ch == other.messages.ch /\ l.messages.sh == other.messages.sh);
      assert (F.transcript ep == A.hellos l.messages);
      assert (slot.server.value == X.encode (A.sht l));
      X.decode_encode (A.sht l)))

let certificate_keys (ep:Ep.local) (img:R.image{certificate ep img})
  (slot:F.entry{slot.progress == F.Extensions (F.transcript ep)})
  (ts:Atlas.KeySchedule.ActiveAppPeerHistory.past) (db:TLS.Components.state{Ag.linked ep slot ts db})
  (expand:Traffic.expand img.alg{forall s l. expand s l == Traffic.native img.alg s l}) :
  Lemma (W.selected ep (W.Certificate img.chain) /\ W.aligned ep (W.Certificate img.chain) slot /\
    W.keys_for ep img.alg slot expand) =
  eliminate exists (l:A.local) (sel:CS.server_handshake_selection) (bit:bool).
    Ag.anchored ep.conn l sel /\ F.matches slot l /\ F.tracked ts slot l.shared bit db with (
    eliminate exists (other:A.local) (s:CS.server_handshake_selection). Ag.anchored ep.conn other s /\
      ep.conn.cs_model.model_handshake.hs_keys.ks_handshake_secret == Some (A.hs other) /\
      F.transcript ep == B.append (A.hellos other.messages) (TLS13.Wire.Spec.serialize_handshake EE.message) /\
      material ep img.alg 1 (A.hellos other.messages) with (
        assert (l.shared == other.shared /\ l.messages.ch == other.messages.ch /\ l.messages.sh == other.messages.sh);
        assert (slot.server.value == X.encode (A.sht l)); X.decode_encode (A.sht l)))

module Tail = Atlas.KeySchedule.ActivePairServerTail

let holds (ep:Ep.local) (v:R.image) = ep.physical == v.saved.Tail.physical /\ ep.ahead == v.saved.Tail.ahead

let agrees (n:nat) (img:option R.image) (slot:option (N.cell Ep.local)) =
  match img with | Some v -> (if install_stage n v then match slot with
    | None -> False | Some c -> c.live /\ c.side == N.Server /\ holds c.local v /\ c.pending == v.queue /\
      (if R.Finished? v.stage then producing n c.local v else if R.Verify? v.stage then verifying c.local v else if R.Sign? v.stage then signing n c.local v else if R.Certificate? v.stage then certificate c.local v else B.length (F.transcript c.local) <= 16762 /\
        (B.length (F.transcript c.local) <= n ==> stage n c.local v))
    else True) | None -> True

let tracks (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf) (n:nat) (w:N.world Ep.local) =
  forall id. agrees n (snd (R.replay pub clock rd xs id w.public_log)) (w.at id)

private let result (#r:N.role) (#av #cap:nat) (n:nat) (img:R.image) (q:N.quantum Ep.local r av cap) : prop =
  q.outcome == N.Running ==> q.consumed == 0 /\ holds q.local' img /\ (if R.Finished? img.stage then producing n q.local' img else if R.Verify? img.stage then verifying q.local' img else if R.Sign? img.stage then signing n q.local' img else if R.Certificate? img.stage then certificate q.local' img else
    B.length (F.transcript q.local') <= 16762 /\ (B.length (F.transcript q.local') <= n ==> stage n q.local' img))

private let sampled (d:N.directory) (f:Flight.functions) (x:Atlas.KeySchedule.X25519.functions)
  (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function) (ep:Ep.local{Flight.selected d ep}) (av cap:nat)
  (w:D.weight) (post:N.quantum Ep.local N.Server av cap -> prop)
  (each:(v:Flight.draw -> Lemma (post (Flight.issue d f x p ep av cap v)))) :
  Lemma (D.supported (Flight.mapped d f x p ep av cap w) post) =
  FStar.Classical.forall_intro each;
  D.supported_all (Atlas.KeySchedule.Entropy.attempt 128 w) (fun v -> post (Flight.emit d f x p ep av cap v));
  D.supported_map (Atlas.KeySchedule.Entropy.attempt 128 w) (Flight.emit d f x p ep av cap) post;
  let _ = Flight.mapped d f x p ep av cap w in ()

private let chose (d:N.directory) (v:I.image{Flight.selected d v.ep})
  (f:Flight.functions) (x:Atlas.KeySchedule.X25519.functions)
  (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function)
  (peer:Cr.x25519_public{Atlas.KeySchedule.ActivePairHello.peer_selected v.ep.conn peer})
  (av cap:nat) (bytes:B.bytes_of_len 128)
  (shared:Cr.secret{x.shared (TLS13.ConnectionLog.raw_slice bytes 32 64) peer == Some shared}) :
  Lemma (let q = Flight.issue d f x p v.ep av cap (Some bytes) in q.outcome == N.Running ==> credential q.local' v.leaf) =
  let st = v.ep.conn in let sel = Flight.public_selection x p st bytes in
  let derived = Flight.derived f (CM.selected_server_parameters_state st sel) shared in
  assert (Flight.derive f x st sel bytes == Some derived);
  let after,_ = Flight.produce f x p derived bytes in
  let hdr = Atlas.KeySchedule.ActivePairHello.header_of st in
  let random = TLS13.ConnectionLog.raw_slice bytes 0 32 in let pk = x.public (TLS13.ConnectionLog.raw_slice bytes 32 64) in
  let sh,body,raw = (f.hello Cr.KexX25519 hdr.suite) random pk hdr.session_id in
  assert (after == Flight.sent derived sh body raw);
  assert (after.cs_model.model_config == st.cs_model.model_config /\ after.cs_model.model_handshake.hs_server_selection == Some sel)

private let birth (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256}) (v:I.image) (img:R.image{
    R.begin_flight (Reg.leaves (Alias.directory bs)) v == Some img})
  (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (D.supported ((End.kernel keys bs f clock tail ()).drive N.Server v.ep hist input cap work)
    (result n img)) =
  let d = Alias.directory bs in let ep = v.ep in let av = B.length input in
  let Ep.Server (Atlas.KeySchedule.ActiveServerClock.Tick ticks) = ep.pc in
  let Some ch = ep.conn.cs_model.model_handshake.hs_client_hello in
  let Some peer = CS.client_hello_kex ch Cr.KexX25519 in
  I.exact_gate d ep;
  let (|src,actual|) = I.source keys bs v ticks in
  assert (src.cfg == ep.conn.cs_model.model_config /\ src.cred.identity == v.leaf);
  [@@FStar.Attributes.inline_let_vc] let emit = Flight.emit d f.hello f.x f.p256 ep av cap in
  let ok = result #N.Server #av #cap n img in
  let one (x:Flight.draw) : Lemma (ok (emit x)) =
    R.first_install n d v peer f.hello f.x f.p256 av cap x;
    R.refresh d v peer f.hello f.x f.p256 av cap x;
    if (emit x).outcome = N.Running then (
      let Some material = x in let random = TLS13.ConnectionLog.raw_slice material 0 32 in
      let seed = TLS13.ConnectionLog.raw_slice material 32 64 in let Some shared = f.x.shared seed peer in
      Ag.anchor d v peer f.hello f.x f.p256 av cap material shared;
      chose d v f.hello f.x f.p256 peer av cap material shared;
      Flight.native d f.hello f.x f.p256 src ticks ep av cap x;
      assert (valid (emit x).local');
      introduce exists (s:Auth.source). s.cred.identity == v.leaf /\ s.cfg == (emit x).local'.conn.cs_model.model_config with src and ();
      Atlas.KeySchedule.ActivePairCheckpoint.hello_bound ep.conn random (f.x.public seed);
      let q = emit x in
      eliminate exists (l:A.local) (sel:CS.server_handshake_selection). Ag.anchored q.local'.conn l sel /\
        l.shared == shared /\ l.messages.client_public == peer /\ l.messages.server_public == f.x.public seed /\
        A.hellos l.messages == F.transcript q.local' /\ F.transcript q.local' ==
        (Atlas.KeySchedule.ActivePairHello.produce (Atlas.KeySchedule.ActivePairHello.header_of ep.conn) random (f.x.public seed)).transcript
      with (introduce exists (m:A.local) (s:CS.server_handshake_selection). Ag.anchored q.local'.conn m s /\
        F.transcript q.local' == A.hellos m.messages /\ q.local'.conn.cs_model.model_handshake.hs_keys.ks_handshake_secret == Some (A.hs m)
        with l sel and ());
      assert (origin q.local');
      assert (Atlas.KeySchedule.ServerKeyInstallation.pending q.local'.conn);
      assert (Atlas.KeySchedule.ServerKeyInstallation.application_uninstalled q.local'.conn);
      assert (v.leaf == img.chain /\ img.stage == R.WriteInstall);
      assert (prepared q.local' img);
      assert (img.saved == {Tail.physical=ep.physical;Tail.ahead=ep.ahead});
      assert (holds q.local' img);
      assert (q.consumed == 0);
      assert (B.length (F.transcript q.local') <= 16762);
      assert (B.length (F.transcript q.local') <= n ==> stage n q.local' img);
      assert (result n img q) by
        (FStar.Tactics.norm [delta_only [`%result];iota;zeta]; FStar.Tactics.smt ())) in
  sampled d f.hello f.x f.p256 ep av cap (f.policy hist 128) ok one;
  let fl = Flight.law d f.hello f.x f.p256 f.policy hist ep av cap work in
  assert (D.supported #(N.quantum Ep.local N.Server av cap) fl ok);
  assert ((End.kernel keys bs f clock tail ()).drive N.Server ep hist input cap work == fl)

private let previous (n:nat) (v:R.image) (wire:B.bytes) : Lemma (match R.advance v wire with
  | None -> True | Some after -> install_stage n after ==> (R.WriteInstall? v.stage \/ R.ReadInstall? v.stage \/ R.Extensions? v.stage \/ R.Certificate? v.stage \/ ((R.Sign? v.stage \/ R.Verify? v.stage) /\ verify_table n)) /\ n >= 16762) =
  match v.stage with | R.WriteInstall | R.ReadInstall | R.Extensions | R.Certificate | R.Sign | R.Verify | R.Finished -> ()

private let next (#r:N.role) (#av #cap:nat) (n:nat) (img:option R.image) (q:N.quantum Ep.local r av cap) =
  match img with | Some v -> (match R.advance v q.emitted with | Some after ->
    install_stage n after ==> r == N.Server /\ result n after q
    | None -> b2t (not (verify_table n) || R.Finished? v.R.stage || q.outcome <> N.Running)) | _ -> True

private let staged (#av #cap:nat) (n:nat) (u:R.image) (q:N.quantum Ep.local N.Server av cap) :
  Lemma (requires q.outcome == N.Running ==> q.consumed == 0 /\ holds q.local' u /\
      ((R.Certificate? u.stage /\ certificate q.local' u) \/ (R.Sign? u.stage /\ signing n q.local' u)))
    (ensures result n u q) = ()

private let sent (f:EE.functions) (ep:Ep.local{EE.selected ep /\ B.length (F.transcript ep) <= 16762})
  (img:R.image{img.stage == R.Extensions /\ prepared ep img /\ ep.pc == Ep.Server (Clock.Tick img.ticks) /\ RK.reads ep.conn img.alg})
  (av cap:nat) :
  Lemma (let q = EE.issue f ep av cap in q.outcome == N.Running ==>
    (match R.advance img q.emitted with | None -> False | Some v -> certificate q.local' v)) =
  let q = EE.issue f ep av cap in
  if q.outcome = N.Running then (
    let w = ep.conn.cs_model.model_record.record_write in let Some k = w.key in let Some iv = w.static_iv in
    let after = EE.sent f ep.conn (f.packet w.alg k iv) in
    assert (q.local'.conn == after); RK.kept ep.conn after img.alg;
    Cert.boundary img.ticks after;
    assert (img.ticks > 1 /\ q.local'.pc == Ep.Server (Clock.Tick (img.ticks-1)));
    eliminate exists (src:Auth.source). src.cred.identity == img.chain /\ src.cfg == ep.conn.cs_model.model_config
    with (EE.native f src ep av cap; assert (valid q.local'));
    Atlas.KeySchedule.ServerFlight.unsigned_length img.chain;
    Cert.after_extensions f ep av cap;
    Atlas.KeySchedule.ActiveHelloBuffers.reachable ep.conn;
    let v = {img with R.ticks=img.ticks-1;R.stage=R.Certificate} in
    eliminate exists (l:A.local) (sel:CS.server_handshake_selection). Ag.anchored ep.conn l sel /\
      F.transcript ep == A.hellos l.messages /\ ep.conn.cs_model.model_handshake.hs_keys.ks_handshake_secret == Some (A.hs l)
    with (assert (P.hello ep.conn.cs_model.model_handshake == A.hellos l.messages);
      introduce exists (m:A.local) (s:CS.server_handshake_selection).
      Ag.anchored after m s /\ after.cs_model.model_handshake.hs_keys.ks_handshake_secret == Some (A.hs m) /\
      F.transcript q.local' == B.append (A.hellos m.messages) (TLS13.Wire.Spec.serialize_handshake EE.message) /\
      material q.local' v.alg 1 (A.hellos m.messages) with l sel and ()))

private let certified (n:nat) (f:Cert.functions) (ep:Ep.local)
  (v:R.image{v.stage == R.Certificate /\ certificate ep v}) (av cap:nat) :
  Lemma (let q = Cert.issue f ep av cap in q.outcome == N.Running ==>
    (match R.advance v q.emitted with | None -> False | Some u -> signing n q.local' u)) =
  let q = Cert.issue f ep av cap in
  if q.outcome = N.Running then (
    let w = ep.conn.cs_model.model_record.record_write in let Some k = w.key in let Some iv = w.static_iv in
    let cert,body,wire = f w.alg k iv v.chain in let after = Cert.sent ep.conn v.chain cert body wire in
    assert (q.local'.conn == after); RK.kept ep.conn after v.alg; Cert.boundary v.ticks after;
    assert (q.local'.pc == Ep.Server (Clock.Tick (v.ticks-1)) /\ v.ticks > 1);
    let ready (src:Auth.source{src.cred.identity == v.chain /\ src.cfg == q.local'.conn.cs_model.model_config}) :
      Lemma (BS.ready q.local' (v.ticks-1) src v.chain) =
      Cr.lemma_credential_signature_scheme_def src.cred.identity;
      Atlas.KeySchedule.ActiveServerRefreshRefusal.sigs src.cfg.config_signature_schemes TLS13.Types.Ecdsa_secp256r1_sha256;
      Cert.after_certificate f src ep av cap in
    FStar.Classical.forall_intro ready;
    Atlas.KeySchedule.ServerFlight.unsigned_length v.chain;
    assert (B.length (F.transcript q.local') <= n ==> Sig.selected_leaf n v.chain q.local');
    eliminate exists (l:A.local) (sel:CS.server_handshake_selection). Ag.anchored ep.conn l sel /\
      ep.conn.cs_model.model_handshake.hs_keys.ks_handshake_secret == Some (A.hs l) /\
      F.transcript ep == B.append (A.hellos l.messages) (TLS13.Wire.Spec.serialize_handshake EE.message) /\
      material ep v.alg 1 (A.hellos l.messages) with (
      introduce exists (m:A.local) (s:CS.server_handshake_selection). Ag.anchored after m s /\
        after.cs_model.model_handshake.hs_keys.ks_handshake_secret == Some (A.hs m) /\
        F.transcript q.local' == B.append (B.append (A.hellos m.messages) (TLS13.Wire.Spec.serialize_handshake EE.message)) (certificate_body v.chain) /\
        material q.local' v.alg 2 (A.hellos m.messages) with l sel and ()))

module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module WS = Atlas.KeySchedule.ActiveAppWriterSign

let reg_image (xs:list Reg.leaf) (img:option R.image) =
  match img with | Some v -> Reg.lookup xs v.R.chain | None -> true

let rec registered (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf)
  (id:N.sid) (h:N.history) : Lemma (ensures reg_image xs (snd (R.replay pub clock rd xs id h))) (decreases h) =
  match h with | [] -> () | (a,r)::tl ->
    registered pub clock rd xs id tl;
    let pre,img = R.replay pub clock rd xs id tl in
    match a,r with | N.Drive i _ _,N.Output wire N.Running -> if i = id then
      (match pre with | Some v -> (match R.begin_flight xs v with | None | Some _ -> ())
       | None -> match img with | None -> () | Some v ->
         (match v.stage with | R.WriteInstall | R.ReadInstall | R.Extensions | R.Certificate | R.Sign | R.Verify | R.Finished -> ()))
    | _,_ -> ()

private let signed_advance (v:R.image{v.R.stage == R.Sign /\ v.R.ticks > 1}) (bytes:B.bytes{bytes == B.empty}) :
  Lemma (R.advance v bytes == Some ({v with R.stage=R.Verify;ticks=v.R.ticks-1})) = ()

private let install_advance (v:R.image{(R.WriteInstall? v.R.stage \/ R.ReadInstall? v.R.stage) /\ v.R.ticks > 1}) (bytes:B.bytes{bytes == B.empty}) :
  Lemma (Some? (R.advance v bytes)) = ()

private let signed (#n:nat) (input:Sig.input n) (src:Atlas.KeySchedule.ActiveAuthBranches.source)
  (ep:Ep.local{src.cfg == ep.conn.cs_model.model_config}) (v:R.image{v.stage == R.Sign /\ signing n ep v /\ verify_table n /\ src.cred.identity == v.chain /\ holds ep v})
  (av cap:nat) (nonce:option Atlas.KeySchedule.Signing.nonce) :
  Lemma (let q = Sig.sample input src ep v.ticks av cap nonce in next #N.Server #av #cap n (Some v) q) =
  let reply = Atlas.KeySchedule.ActiveSigningCall.observed src.signer (input (F.transcript ep)) nonce in
  let q = Sig.sample input src ep v.ticks av cap nonce in
  assert (Atlas.KeySchedule.ActiveBufferedSigner.resume ep (Sig.replay input ep.conn v.ticks av cap) reply == Some q);
  let Some update = Atlas.KeySchedule.ActiveServerSignStep.resume (F.transcript ep) reply in
  assert (q.local'.conn == Sig.commit input ep.conn update);
  (match update.cv with | None -> () | Some _ -> RK.kept ep.conn q.local'.conn v.alg);
  if q.outcome = N.Running then (
    match update.cv with | None -> assert False | Some _ ->
      Cert.boundary v.ticks q.local'.conn;
      assert (q.local'.pc == Ep.Server (Clock.boundary (v.ticks-1) q.local'.conn));
      assert (q.outcome == Clock.public_status (Clock.boundary (v.ticks-1) q.local'.conn));
      assert (v.ticks > 1 /\ q.local'.pc == Ep.Server (Clock.Tick (v.ticks-1)));
      assert (q.emitted == B.empty /\ q.local'.conn.cs_model.model_record.record_write.alg == v.alg);
      BS.actual ep v.ticks src v.chain av cap (Sig.replay input ep.conn v.ticks av cap) nonce;
      CV.after_signing input src ep v.ticks av cap nonce;
      assert (valid q.local' /\ credential q.local' v.chain);
      assert (CV.selected q.local');
      introduce exists (s:Auth.source). s.cred.identity == v.chain /\ s.cfg == q.local'.conn.cs_model.model_config with src and ();
      let u = {v with R.stage=R.Verify;ticks=v.ticks-1} in
      assert (q.local'.physical == ep.physical /\ q.local'.ahead == ep.ahead);
      assert (holds q.local' u);
      assert (q.consumed == 0);
      signed_advance v q.emitted;
      assert (R.advance v q.emitted == Some u);
      assert (address q.local' u);
      assert (result n u q))

private let signed_support (#n:nat) (sign:Sig.input n) (src:Atlas.KeySchedule.ActiveAuthBranches.source)
  (ep:Ep.local{src.cfg == ep.conn.cs_model.model_config}) (v:R.image{v.stage == R.Sign /\ signing n ep v /\ verify_table n /\ src.cred.identity == v.chain /\ holds ep v})
  (av cap:nat) (work:pos) (weight:D.weight) :
  Lemma (D.supported #(N.quantum Ep.local N.Server av cap) (Sig.issue sign src ep av cap work weight)
    (next #N.Server #av #cap n (Some v))) =
  WS.issue_map sign src ep v.ticks av cap work weight;
  [@@FStar.Attributes.inline_let_vc] let emit = Sig.run sign src ep v.ticks av cap in
  [@@FStar.Attributes.inline_let_vc] let draws = Atlas.KeySchedule.ActiveCredentialProgram.signing_draw Atlas.KeySchedule.ActivePrefix.signing_nonces weight in
  [@@FStar.Attributes.inline_let_vc] let ok = next #N.Server #av #cap n (Some v) in
  let each (nonce:option Atlas.KeySchedule.Signing.nonce) : Lemma (ok (emit nonce)) = signed sign src ep v av cap nonce in
  FStar.Classical.forall_intro each;
  D.supported_all draws (fun nonce -> ok (emit nonce));
  D.supported_map #(option Atlas.KeySchedule.Signing.nonce) #(N.quantum Ep.local N.Server av cap) draws emit ok

private let verified (n:nat{verify_table n}) (f:CV.functions) (ep:Ep.local)
  (v:R.image{v.stage == R.Verify /\ verifying ep v /\ holds ep v}) (av cap:nat) :
  Lemma (let q = CV.issue f ep av cap in next #N.Server #av #cap n (Some v) q) =
  let q = CV.issue f ep av cap in
  if q.outcome = N.Running then (
    let h = ep.conn.cs_model.model_handshake in let Some cv = h.hs_certificate_verify in
    let w = ep.conn.cs_model.model_record.record_write in let Some k = w.key in let Some iv = w.static_iv in
    let body,wire = f w.alg k iv cv.TLS13.Wire.Generated.CertificateVerify.signature in
    assert (q.local'.conn == CV.sent ep.conn cv body wire); RK.kept ep.conn q.local'.conn v.alg;
    Cert.boundary v.ticks q.local'.conn;
    assert (v.ticks > 1 /\ q.local'.pc == Ep.Server (Clock.Tick (v.ticks-1)));
    TLS13.Impl.Server.Send.lemma_serialize_handshake_certificate_verify_len cv;
    let h' = q.local'.conn.cs_model.model_handshake in
    assert (Ag.finished_room n q.local');
    eliminate exists (src:Auth.source). src.cred.identity == v.chain /\ src.cfg == ep.conn.cs_model.model_config with (
      CV.native f src ep av cap; P.after_verify n f src ep av cap;
      assert (valid q.local' /\ P.selected n q.local'));
    let u = {v with R.stage=R.Finished;ticks=v.ticks-1} in
    assert (holds q.local' u);
    assert (q.consumed == 0);
    assert (R.advance v q.emitted == Some u /\ producing n q.local' u))

private let installed (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (img:option R.image{reg_image (Reg.leaves (Alias.directory bs)) img}) (c:N.cell Ep.local{agrees n img (Some c)})
  (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (D.supported ((End.kernel keys bs f clock tail ()).drive c.side c.local hist input cap work) (next n img)) =
  let av = B.length input in let ep = c.local in let k = End.kernel keys bs f clock tail () in
  let law = k.drive c.side ep hist input cap work in
  match img with | None -> D.supported_all law (next n img) | Some v ->
  if n >= 16762 && (R.WriteInstall? v.stage || R.ReadInstall? v.stage) then (
    R.routed keys bs f clock tail () ep v hist input cap work;
    let q = Atlas.KeySchedule.ActiveInstallLaw.issue f.protected.installs ep av cap in
    R.install_quantum f.protected.installs ep v av cap;
    assert (c.side == N.Server);
    assert (law == D.Return #(N.quantum Ep.local N.Server av cap) q);
    if q.outcome = N.Running then (
      assert (N.Output q.emitted q.outcome == R.install_reply v.ticks);
      assert (v.ticks > 1 /\ q.emitted == B.empty);
      install_advance v q.emitted;
      let h = ep.conn.cs_model.model_handshake in let Some base = h.hs_keys.ks_handshake_secret in
      let dir = if R.WriteInstall? v.stage then CS.TrafficWrite else CS.TrafficRead in
      let mat = f.protected.installs CS.TrafficHandshake dir v.alg base h.hs_transcript in
      let ev = {CS.install_role=CS.ServerEndpoint;install_payload={CS.install_epoch=CS.TrafficHandshake;install_direction=dir;install_material=mat}} in
      Install.native f.protected.installs ep av cap;
      if R.ReadInstall? v.stage then (EE.after_reader f.protected.installs ep v.ticks av cap;
        Atlas.KeySchedule.ActiveServerInstallStep.generates ep.conn B.empty B.empty;
        assert (q.local'.conn == (Atlas.KeySchedule.ActiveServerInstallStep.local_step ep.conn).after);
        RK.installed ep.conn);
      assert (q.local'.conn == CM.installed_traffic_keys_for_role_state ep.conn ev);
      assert (Atlas.KeySchedule.ServerKeyInstallation.application_uninstalled q.local'.conn);
      assert (Ag.hello_fields q.local'.conn == Ag.hello_fields ep.conn);
      frame ep q.local';
      match R.advance v q.emitted with | None -> () | Some u ->
        assert (u.ticks == v.ticks-1 /\ u.stage == (if R.WriteInstall? v.stage then R.ReadInstall else R.Extensions));
        assert (writer q.local' v.alg);
        assert (prepared q.local' u);
        assert (holds q.local' u);
        assert (q.consumed == 0);
        assert (stage n q.local' u));
    assert (next n img q))
  else if n >= 16762 && R.Extensions? v.stage then (
    W.routed keys bs f clock tail () ep W.Extensions hist input cap work;
    let q = EE.issue f.protected.extensions ep av cap in
    assert (law == D.Return #(N.quantum Ep.local N.Server av cap) q);
    sent f.protected.extensions ep v av cap;
    assert (q.local'.ahead == ep.ahead /\ q.local'.physical == ep.physical /\ q.consumed == 0);
    (match R.advance v q.emitted with | None -> () | Some u ->
      assert (u.R.saved == v.R.saved);
      if q.outcome = N.Running then assert (holds q.local' u);
      staged n u q);
    assert (next n img q))
  else if n >= 16762 && R.Certificate? v.stage then (
    W.routed keys bs f clock tail () ep (W.Certificate v.chain) hist input cap work;
    let q = Cert.issue f.protected.certificate ep av cap in
    assert (law == D.Return #(N.quantum Ep.local N.Server av cap) q);
    certified n f.protected.certificate ep v av cap;
    assert (q.local'.ahead == ep.ahead /\ q.local'.physical == ep.physical /\ q.consumed == 0);
    (match R.advance v q.emitted with | None -> () | Some u ->
      assert (u.R.saved == v.R.saved);
      if q.outcome = N.Running then assert (holds q.local' u);
      staged n u q);
    assert (next n img q))
  else if verify_table n && R.Sign? v.stage then (
    Reg.registered (Alias.directory bs) v.chain;
    I.bound bs v.chain;
    let Some b = Server.by_leaf bs v.chain in let src = Server.source keys b ep.conn.cs_model.model_config in
    assert (src.cred.identity == v.chain /\ WS.sign_entry n src ep);
    assert (c.side == N.Server /\ Server.route bs ep == Some b);
    WS.routed keys bs f clock tail () ep b src hist input cap work;
    let sign = f.protected.signing in let weight = f.policy hist 32 in
    assert (law == Sig.issue sign src ep av cap work weight);
    signed_support sign src ep v av cap work weight)
  else if verify_table n && R.Verify? v.stage then (
    let Some cv = ep.conn.cs_model.model_handshake.hs_certificate_verify in
    let m = W.Verify cv.TLS13.Wire.Generated.CertificateVerify.signature in
    W.routed keys bs f clock tail () ep m hist input cap work;
    let q = CV.issue f.protected.verify ep av cap in
    assert (law == D.Return #(N.quantum Ep.local N.Server av cap) q);
    verified n f.protected.verify ep v av cap)
  else (
    let each (q:N.quantum Ep.local c.side av cap) : Lemma (next n img q) = previous n v q.emitted in
    FStar.Classical.forall_intro each; D.supported_all law (next n img))

// Native progress: a non-final writer image always advances on a running drive.
let advancing (#r:N.role) (#av #cap:nat) (n:nat) (img:option R.image) (q:N.quantum Ep.local r av cap) : prop =
  match img with | None -> True | Some v ->
    (verify_table n && not (R.Finished? v.R.stage) && q.outcome = N.Running) ==> Some? (R.advance v q.emitted)

let progress (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (u:unit{not TLS13.KEX.client_offers_hybrid}) (w:N.world Ep.local{tracks pub clock f.reader (Reg.leaves (Alias.directory bs)) n w})
  (i:N.sid) (c:N.cell Ep.local{w.at i == Some c}) (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (D.supported ((End.kernel keys bs f clock tail ()).drive c.side c.local hist input cap work)
      (advancing n (snd (R.replay pub clock f.reader (Reg.leaves (Alias.directory bs)) i w.public_log)))) =
  let xs = Reg.leaves (Alias.directory bs) in
  let img = snd (R.replay pub clock f.reader xs i w.public_log) in
  registered pub clock f.reader xs i w.public_log;
  installed keys bs f clock tail u img c hist input cap work;
  let law = (End.kernel keys bs f clock tail ()).drive c.side c.local hist input cap work in
  let each (q:N.quantum Ep.local c.side (B.length input) cap) : Lemma (next n img q ==> advancing n img q) =
    match img with | None -> () | Some v -> (match R.advance v q.emitted with | None | Some _ -> ()) in
  FStar.Classical.forall_intro each;
  D.supported_mono law (next n img) (advancing n img)

private let appended (n:nat) (img:option R.image) (c:N.cell Ep.local) (bytes:B.bytes) :
  Lemma (requires agrees n img (Some c))
    (ensures agrees n (match img with | Some v -> Some {v with R.queue=B.append v.R.queue bytes} | None -> None)
      (Some {c with N.pending=B.append c.N.pending bytes})) =
  match img with | None -> () | Some v ->
    let v' = {v with R.queue=B.append v.R.queue bytes} in
    assert (install_stage n v' == install_stage n v);
    assert (holds c.N.local v' <==> holds c.N.local v);
    if install_stage n v then (
      if R.Finished? v.R.stage then assert (producing n c.N.local v' <==> producing n c.N.local v)
      else if R.Verify? v.R.stage then assert (verifying c.N.local v' <==> verifying c.N.local v)
      else if R.Sign? v.R.stage then assert (signing n c.N.local v' <==> signing n c.N.local v)
      else if R.Certificate? v.R.stage then assert (certificate c.N.local v' <==> certificate c.N.local v)
      else assert (stage n c.N.local v' <==> stage n c.N.local v))

let round (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256}) (b:N.limits)
  (w:N.world Ep.local{I.tracks pub clock f.reader w /\ tracks pub clock f.reader (Reg.leaves (Alias.directory bs)) n w})
  (a:N.action) :
  Lemma (D.supported (N.step b (End.kernel keys bs f clock tail ()) w a)
    (tracks pub clock f.reader (Reg.leaves (Alias.directory bs)) n)) =
  let k = End.kernel keys bs f clock tail () in let xs = Reg.leaves (Alias.directory bs) in
  let old id = R.replay pub clock f.reader xs id w.public_log in let post = tracks pub clock f.reader xs n in
  match a with
  | N.Start r name -> (match r,N.lookup name k.credentials with
    | N.Client,None | N.Client,Some _ | N.Server,None | N.Server,Some _ -> ())
  | N.CorruptSigningKey name -> (match N.lookup name k.credentials with | None | Some _ -> ())
  | N.Disconnect id -> (match w.at id with | None | Some _ -> ())
  | N.Feed id bytes -> (match w.at id with | None -> () | Some c ->
    if c.live && B.length bytes <= w.input_left then (
      let u = N.put {w with N.input_left=w.input_left - B.length bytes} id {c with N.pending=B.append c.pending bytes} in
      let slot (j:N.sid) : Lemma (agrees n (R.update xs j (fst (old j)) (snd (old j)) a N.Ok) (u.N.at j)) =
        assert (agrees n (snd (old j)) (w.at j));
        if j = id then appended n (snd (old j)) c bytes in
      FStar.Classical.forall_intro slot) else ())
  | N.Drive i offered cap -> match w.at i with | None -> () | Some c ->
    if c.live && cap <= w.output_left && w.work_left > 0 then (
      let av = min offered (B.length c.pending) in let input = B.take av c.pending in let work = min b.per_drive w.work_left in
      let law = k.drive c.side c.local w.rng input cap work in let answer = N.drive_answer w i c av cap work a in
      let pre,img = old i in
      R.ingress_exact pub clock f.reader xs i w.public_log;
      assert (I.agrees pre (Some c));
      let ok (q:N.quantum Ep.local c.side av cap) =
        match pre with | None -> next n img q | Some v -> match R.begin_flight xs v with | None -> True | Some p ->
          result n p q in
      let samples () : Lemma (D.supported law ok) =
        match pre with | None ->
          assert (agrees n img (Some c));
          registered pub clock f.reader xs i w.public_log;
          installed keys bs f clock tail () img c w.rng input cap work;
          D.supported_mono law (next n img) ok
        | Some v -> match R.begin_flight xs v with
        | None -> D.supported_all law ok | Some p ->
          birth keys bs f clock tail () v p w.rng input cap work;
          D.supported_mono #(N.quantum Ep.local c.side av cap) law (result n p) ok in
      samples ();
      let each (q:N.quantum Ep.local c.side av cap) : Lemma (ok q ==> D.supported (answer q) post) =
        Atlas.KeySchedule.ActiveSessionChain.drive_table w i c av cap work q;
        let u = N.finish_drive w i c av cap work q in let reply = N.Output q.emitted q.outcome in
        let sigs = match c.side,c.intended with | N.Server,Some p -> FStar.List.Tot.append w.signatures (N.tag_attempts i p q.attempts)
          | _ -> w.signatures in
        Atlas.KeySchedule.ActiveAppQuiet.unchanged {w with signatures=sigs;work_left=w.work_left-work;output_left=w.output_left-cap;
          rng=FStar.List.Tot.append w.rng q.draws} i c.intended q.milestones;
        let slot (id:N.sid) : Lemma (ok q ==> agrees n (R.update xs id (fst (old id)) (snd (old id)) a reply) (u.at id)) =
          assert (agrees n (snd (old id)) (w.at id));
          if id = i && ok q && q.outcome = N.Running then (
            let Some after = u.at id in assert (after.live /\ after.local == q.local' /\ after.side == c.side);
            if q.consumed = 0 then FStar.Seq.lemma_eq_intro (B.drop q.consumed c.pending) c.pending;
            assert (after.pending == B.drop q.consumed c.pending);
            assert (fst (old id) == pre /\ snd (old id) == img);
            match pre,img with | None,Some p -> (match R.advance p q.emitted with | None | Some _ -> ())
            | Some v,_ -> (match R.begin_flight xs v with | None -> () | Some p ->
              assert (c.side == N.Server /\ p.stage == R.WriteInstall /\ result n p q);
              assert (R.update xs id pre img (N.Drive i offered cap) (N.Output q.emitted N.Running) == Some p) by
                (FStar.Tactics.norm [delta_only [`%R.update];iota;zeta]; FStar.Tactics.smt ());
              assert (agrees n (Some p) (Some after))) | _ -> ()) in
        FStar.Classical.forall_intro slot in
      FStar.Classical.forall_intro each;
      D.supported_mono law ok (fun q -> D.supported (answer q) post); D.supported_bind law answer post;
      N.scheduled_drive b k w i c offered cap)

module RD = Atlas.KeySchedule.ActiveAppReplayDomain
module T = Atlas.KeySchedule.ActiveChronology
module Cells = Atlas.KeySchedule.ActiveAppReachableCells

private let rec outside (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf)
  (h:N.history) (id:nat{id >= RD.limit h}) :
  Lemma (ensures R.replay pub clock rd xs id h == (None,None)) (decreases h) =
  match h with | [] -> () | (a,r)::prior ->
    (match a,r with | N.Start _ _,N.Started _ | _,_ -> assert (id >= RD.limit prior));
    outside pub clock rd xs prior id;
    match a,r with | N.Start _ _,N.Started i -> assert (i <> id)
    | N.Drive _ _ _,N.Output _ _ | N.Feed _ _,N.Ok | N.Disconnect _,N.Ok | _,_ -> ()

let transfer (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf) (n:nat)
  (x:T.state Ep.local{tracks pub clock rd xs n x.world}) (y:T.state Ep.local{Cells.matches x y}) :
  Lemma (tracks pub clock rd xs n y.world) =
  let h = x.world.public_log in
  let one (id:N.sid) : Lemma (agrees n (snd (R.replay pub clock rd xs id h)) (y.world.at id)) =
    if id >= RD.limit h then outside pub clock rd xs h id else Cells.at x y id in
  FStar.Classical.forall_intro one
