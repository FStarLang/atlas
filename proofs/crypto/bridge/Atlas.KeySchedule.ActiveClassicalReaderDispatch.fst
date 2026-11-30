module Atlas.KeySchedule.ActiveClassicalReaderDispatch

module J = Atlas.KeySchedule.ActivePairJointState
module A = Atlas.KeySchedule.ActivePairInstalledInduction
module Tools = Atlas.KeySchedule.ActivePairFlightTools
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module Origin = Atlas.KeySchedule.ActiveClientOrigin
module Client = Atlas.KeySchedule.ActiveClient
module N = Atlas.KeySchedule.ActiveHandshake
module RNG = Atlas.KeySchedule.RandomTrace
module Repr = TLS13.Impl.ConnectionState.Repr
module CS = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module X = TLS13.X509.Spec
module B = TLS13.Bytes
module SZ = FStar.SizeT

let provisioned (#g:J.issued) (#db:Type0) (x:A.context g db) (pub:N.public_setup) (time:SZ.t)
  (name:B.bytes) (m:Tools.material) (capacity:nat) (policy:RNG.failure_policy) :
  Lemma (requires Init.trusted time pub x.k.credentials /\ N.lookup name x.k.credentials == Some m.client /\
    g.profile.cfg == Repr.configured_connection_config name pub.trust_anchors time /\
    x.tools == Tools.provision g.alg g.profile.cfg capacity x.b.actions m policy)
    (ensures A.provisioned x m.client.verification_point capacity) =
  let cfg = g.profile.cfg in
  assert (Client.binds_name cfg m.client.identity);
  introduce forall peer. Origin.validated cfg peer ==>
    C.certificate_raw_public_key peer.X.leaf_public_key == Some (TLS13.Crypto.RawKey.RawP256 m.client.verification_point) with
    (if Origin.validated cfg peer then
      eliminate exists chain. X.validate_chain cfg.config_server_name cfg.config_validation_time cfg.config_trust_store chain == Some peer
        with (assert (C.certificate_raw_public_key peer.X.leaf_public_key == C.certificate_raw_public_key m.client.identity)))

module Names = Atlas.KeySchedule.ActiveSessionNames
module Plan = Atlas.KeySchedule.ActivePairRefreshSelect
module I = Atlas.KeySchedule.ActivePairInterleaving
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Flight = Atlas.KeySchedule.ServerFlight

let at_cut (#g:J.issued) (#db:Type0) (x:A.context g db) (pub:N.public_setup) (time:SZ.t)
  (plan:Plan.plan{plan.server == g.server}) (w:N.world E.local{Names.tracks x.k w})
  (cc:N.cell E.local{w.at g.client == Some cc /\ cc.side == N.Client /\ Some? cc.intended})
  (sc:N.cell E.local{w.at g.server == Some sc /\ sc.side == N.Server})
  (chain:Flight.chain{plan.certificate == Some chain}) (o c remaining capacity:nat) (policy:RNG.failure_policy) :
  Lemma (requires Init.trusted time pub x.k.credentials /\
    (match plan.cut with | I.DriveAt shadow id offered cap r -> shadow.public_log == w.public_log /\
      id == g.server /\ offered == o /\ cap == c /\ r == remaining | _ -> False) /\
    (match Names.name N.Client g.client w.public_log with | None -> False | Some name ->
      g.profile.cfg == Repr.configured_connection_config name pub.trust_anchors time))
    (ensures (match Tools.resolve g.client x.k plan with | None -> False | Some m ->
      Some #N.point m.client.verification_point == cc.intended /\
      (x.tools == Tools.provision g.alg g.profile.cfg capacity x.b.actions m policy ==>
        A.provisioned x m.client.verification_point capacity))) =
  Tools.resolved g.client x.k plan w o c remaining cc sc chain;
  let Some m = Tools.resolve g.client x.k plan in
  assert (Some #N.point m.client.verification_point == cc.intended);
  let Some name = Names.name N.Client g.client w.public_log in
  if x.tools == Tools.provision g.alg g.profile.cfg capacity x.b.actions m policy then
    provisioned x pub time name m capacity policy

module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Start = Atlas.KeySchedule.ActiveEndpointStartup
module Setup = Atlas.KeySchedule.ActiveClientSetupLaw
module Chain = Atlas.KeySchedule.ActiveClientValidationLaw
module Op = Atlas.KeySchedule.ActivePairReaderDispatch
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Limit = Atlas.KeySchedule.ActiveTranscriptBounds
module R = Atlas.KeySchedule.ActivePairReaderState
module CT = TLS13.Impl.Client.Types
module K = Atlas.KeySchedule.ActiveClientClock
module D = SSProve.Distribution
module Write = Atlas.KeySchedule.ActiveClientOfferLaw
module Peer = Atlas.KeySchedule.ActiveClientPeerLaw
module Derive = Atlas.KeySchedule.ActiveClientDerivationLaw
module Install = Atlas.KeySchedule.ActiveClientInstallLaw

let validate (#pub:N.public_setup) (#time:SZ.t) (#count:pos)
  (s:U.provisioning count) (bs:list (Alias.binding s)) (f:EP.parameters pub time Limit.limit)
  (fuel:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (g:J.issued) (rd:R.result) (ep:E.local{J.installed g rd ep})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (requires (let name = g.profile.cfg.config_server_name in B.length name <= f.names /\
    g.profile.cfg == Repr.configured_connection_config name pub.trust_anchors time) /\
    Op.select ep (Op.action g rd ep 0) == Some R.ValidateChain)
    (ensures Op.enabled ep 0 R.ValidateChain /\
      (EP.kernel s bs f fuel tail ()).drive N.Client ep h input cap work ==
      D.Return (Op.drive ep B.empty B.empty R.ValidateChain [] input cap g.profile.width g.profile.other f.room)) =
  let name = g.profile.cfg.config_server_name in let cfg = g.profile.cfg in let p = f.profiles name in
  let a = Op.action g rd ep 0 in
  (match ep.pc,a with | E.Client (K.Tick _),Some act ->
    assert (TLS13.Impl.Client.local_action_enabled ep.conn 0 0 CT.LocalValidateCertificate)
    | _ -> false_elim ());
  assert (Op.enabled ep 0 R.ValidateChain /\ Chain.selected cfg ep /\ not (Start.select ep));
  EP.client s bs f fuel tail () ep h input cap work;
  let ck = EP.checks f tail in
  assert (not (Write.quiet_drain ep) /\ not (Write.idle (SZ.v p.network) ep) /\
    not (Write.selected p.cfg (SZ.v p.network) ep) /\ not (Peer.selected ep));
  assert (not (Derive.selected ep) /\ None? (Install.selection Limit.limit ep));
  assert ((Setup.kernel p f.hello f.x f.protected.installs ck).drive N.Client ep h input cap work ==
    ck.drive N.Client ep h input cap work);
  let q = Chain.issue cfg f.room (f.chains name) ep (B.length input) cap in
  assert (ck.drive N.Client ep h input cap work == D.Return #(N.quantum E.local N.Client (B.length input) cap) q);
  Chain.native cfg f.room (f.chains name) ep [] B.empty (B.length input) cap

module PeerBound = Atlas.KeySchedule.ActiveClientPeerBound
module Sig = Atlas.KeySchedule.ActiveClientSignatureLaw
module Cert = Atlas.KeySchedule.ClientCertificate

let verify_cv (#pub:N.public_setup) (#time:SZ.t) (#count:pos)
  (s:U.provisioning count) (bs:list (Alias.binding s)) (f:EP.parameters pub time Limit.limit{Cert.wire_bound <= f.leaf_bound})
  (fuel:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (g:J.issued) (rd:R.result) (ep:E.local{J.installed g rd ep})
  (point:N.point) (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (requires (forall peer. Origin.validated g.profile.cfg peer ==>
      C.certificate_raw_public_key peer.X.leaf_public_key == Some (TLS13.Crypto.RawKey.RawP256 point)) /\
    Op.select ep (Op.action g rd ep 0) == Some R.VerifyCV)
    (ensures Op.enabled ep 0 R.VerifyCV /\
      (EP.kernel s bs f fuel tail ()).drive N.Client ep h input cap work ==
      D.Return (Op.drive ep B.empty B.empty R.VerifyCV [] input cap g.profile.width g.profile.other f.room)) =
  let name = g.profile.cfg.config_server_name in let p = f.profiles name in let a = Op.action g rd ep 0 in
  (match ep.pc,a with | E.Client (K.Tick _),Some act ->
    assert (TLS13.Impl.Client.local_action_enabled ep.conn 0 0 CT.LocalVerifyCertificateSignature)
    | _ -> false_elim ());
  let hs = ep.conn.cs_model.model_handshake in let Some peer = hs.hs_validated_peer in
  Origin.reachable ep.conn; PeerBound.reachable ep.conn;
  C.lemma_credential_signature_scheme_def peer.X.leaf_public_key;
  assert (Origin.validated g.profile.cfg peer);
  let Some msg = hs.hs_buffers.hb_certificate_verify_input in
  assert (B.length msg == 130);
  assert (Op.enabled ep 0 R.VerifyCV /\ Sig.selected f.signature ep /\ not (Start.select ep));
  EP.client s bs f fuel tail () ep h input cap work;
  let ck = EP.checks f tail in
  assert (not (Write.quiet_drain ep) /\ not (Write.idle (SZ.v p.network) ep) /\
    not (Write.selected p.cfg (SZ.v p.network) ep) /\ not (Peer.selected ep));
  assert (not (Derive.selected ep) /\ None? (Install.selection Limit.limit ep));
  assert ((Setup.kernel p f.hello f.x f.protected.installs ck).drive N.Client ep h input cap work ==
    ck.drive N.Client ep h input cap work);
  if B.length name <= f.names then assert (not (Chain.selected (Repr.configured_connection_config name pub.trust_anchors time) ep));
  let q = Sig.issue f.signature ep (B.length input) cap in
  assert (ck.drive N.Client ep h input cap work == D.Return #(N.quantum E.local N.Client (B.length input) cap) q);
  Sig.native f.signature ep [] B.empty (B.length input) cap

module Gate = Atlas.KeySchedule.ActiveInstalledReaderBounds
module Drain = Atlas.KeySchedule.ActiveClientProtectedDrain
module Direct = Atlas.KeySchedule.ActiveProtectedRecordStep
module Open = Atlas.KeySchedule.ActiveProtectedOpening
module Sibling = Atlas.KeySchedule.ActiveSiblingRecords
module Accept = Atlas.KeySchedule.ActiveClientAcceptanceLaw

let budget (ticks:K.cursor) (b:option SZ.t) =
  match ticks with | K.Read t | K.Tick t -> Direct.within b t | _ -> true

private let waiting (g:J.reading) (rd:R.result) (ep:E.local{J.installed_at g rd ep})
  (b:option SZ.t{budget rd.pc b}) (net:nat) :
  Lemma (requires Op.select ep (Op.action_at g rd ep 0) == Some R.ProbeRead /\ not (Write.idle net ep))
    (ensures Direct.waiting b ep) =
  match rd.pc with | K.Tick ticks ->
    let Some act = Op.action_at g rd ep 0 in
    assert (not act.CT.next_local_ready /\ Direct.within b ticks);
    (match ep.conn.cs_model.model_control with
     | CS.ControlHandshaking CS.HsCertificateReceived | CS.ControlHandshaking CS.HsCertificateVerifyReceived ->
       J.enabled_at g rd ep 0 0; false_elim ()
     | CS.ControlHandshaking CS.HsEncryptedExtensionsReceived | CS.ControlHandshaking CS.HsCertificateValidated
     | CS.ControlHandshaking CS.HsCertificateVerifyVerified -> ()
     | CS.ControlHandshaking CS.HsServerHelloReceived -> assert (Write.idle net ep); false_elim ()
     | _ -> false_elim ())

  | _ -> false_elim ()

let io_at (#pub:N.public_setup) (#time:SZ.t) (#count:pos)
  (s:U.provisioning count) (bs:list (Alias.binding s)) (f:EP.parameters pub time Limit.limit{Cert.wire_bound <= f.leaf_bound})
  (fuel:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (g:J.reading) (rd:R.result) (ep:E.local{J.installed_at g rd ep})
  (op:R.operation{op == R.NetworkRead \/ op == R.LocalDrain \/ op == R.ProbeRead})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (requires Op.select ep (Op.action_at g rd ep 0) == Some op /\ Op.enabled ep 0 op /\
    budget rd.pc f.read_budget /\
    EP.widths f ep == g.profile.width)
    (ensures (EP.kernel s bs f fuel tail ()).drive N.Client ep h input cap work ==
      D.Return (Op.drive ep B.empty B.empty op [] input cap g.profile.width g.profile.other f.room) /\
      (op == R.LocalDrain ==> (Write.quiet_drain ep /\ (Write.drained ep (B.length input) cap).N.milestones == []) \/
        (Drain.enabled Limit.limit f.leaf_bound ep /\
         E.client_drain ep [] (B.length input) cap == Drain.issue (EP.drain_tools f) ep (B.length input) cap)) /\
      (op == R.NetworkRead ==> Direct.select Limit.limit f.leaf_bound f.read_budget ep /\
        Direct.issue (EP.drain_tools f) f.open_record (EP.widths f ep) ep input cap ==
          Some (Op.drive ep B.empty B.empty op [] input cap g.profile.width g.profile.other f.room))) =
  Gate.selected_at g rd ep f.leaf_bound;
  let name = ep.conn.cs_model.model_config.config_server_name in let p = f.profiles name in
  let k = EP.kernel s bs f fuel tail () in let n = B.length input in let ck = EP.checks f tail in
  let tools = EP.drain_tools f in let d = EP.protected_io f tail in
  assert (not (Start.select ep)); EP.client s bs f fuel tail () ep h input cap work;
  if Write.quiet_drain ep then (
    assert (op == R.LocalDrain); Write.drain_exact ep [] n cap;
    assert (k.drive N.Client ep h input cap work == D.Return #(N.quantum E.local N.Client n cap) (Write.drained ep n cap)))
  else if Write.idle (SZ.v p.network) ep then (
    assert (op == R.ProbeRead /\ Write.idle 0 ep); Write.probe_exact 0 ep [] n cap;
    assert (k.drive N.Client ep h input cap work == D.Return #(N.quantum E.local N.Client n cap) (Write.probed ep n cap)))
  else (
    assert (not (Write.selected p.cfg (SZ.v p.network) ep) /\ not (Peer.selected ep));
    assert (not (Derive.selected ep) /\ None? (Install.selection Limit.limit ep));
    assert ((Setup.kernel p f.hello f.x f.protected.installs ck).drive N.Client ep h input cap work == ck.drive N.Client ep h input cap work);
    if R.ProbeRead? op then waiting g rd ep f.read_budget (SZ.v p.network);
    if B.length name <= f.names then assert (not (Chain.selected (Repr.configured_connection_config name pub.trust_anchors time) ep));
    assert (not (Sig.selected f.signature ep) /\ not (Accept.selected Limit.limit f.leaf_bound ep));
    assert (ck.drive N.Client ep h input cap work == d.drive N.Client ep h input cap work);
    match op with
    | R.LocalDrain ->
      assert (Drain.enabled Limit.limit f.leaf_bound ep);
      Drain.native tools ep [] n cap
    | R.ProbeRead ->
      assert (Direct.waiting f.read_budget ep);
      Direct.probe #f.read_budget ep [] 0 n cap;
      assert (d.drive N.Client ep h input cap work == D.Return #(N.quantum E.local N.Client n cap) (Write.probed ep n cap))
    | R.NetworkRead ->
      Sibling.client_reader ep.conn;
      assert (Open.bounded ep.conn.cs_model.model_record.record_read);
      assert (Direct.select Limit.limit f.leaf_bound f.read_budget ep);
      Atlas.KeySchedule.ActiveProtectedReadCoverage.all_inputs tools f.open_record (EP.widths f ep) ep input cap;
      let Some q = Direct.issue tools f.open_record (EP.widths f ep) ep input cap in
      assert (q == E.read ep [] input cap g.profile.width g.profile.other B.empty B.empty);
      assert (d.drive N.Client ep h input cap work == D.Return q)
    | _ -> false_elim ())

let io (#pub:N.public_setup) (#time:SZ.t) (#count:pos)
  (s:U.provisioning count) (bs:list (Alias.binding s)) (f:EP.parameters pub time Limit.limit{Cert.wire_bound <= f.leaf_bound})
  (fuel:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (g:J.issued) (rd:R.result) (ep:E.local{J.installed g rd ep})
  (op:R.operation{op == R.NetworkRead \/ op == R.LocalDrain \/ op == R.ProbeRead})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (requires Op.select ep (Op.action g rd ep 0) == Some op /\ Op.enabled ep 0 op /\
    budget rd.pc f.read_budget /\
    EP.widths f ep == g.profile.width)
    (ensures (EP.kernel s bs f fuel tail ()).drive N.Client ep h input cap work ==
      D.Return (Op.drive ep B.empty B.empty op [] input cap g.profile.width g.profile.other f.room)) =
  io_at s bs f fuel tail () (J.reader g) rd ep op h input cap work

module Writer = Atlas.KeySchedule.ActivePairWriterState
module T = Atlas.KeySchedule.ActiveChronology
module Mac = Atlas.KeySchedule.ActiveFinished

let installed (#pub:N.public_setup) (#time:SZ.t) (#count:pos)
  (s:U.provisioning count) (bs:list (Alias.binding s)) (f:EP.parameters pub time Limit.limit{Cert.wire_bound <= f.leaf_bound})
  (fuel:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (#g:J.issued) (#db:Type0) (x:A.context g db{x.k == EP.kernel s bs f fuel tail ()})
  (point:N.point{A.provisioned x point f.room}) (r:nat) (rd:R.result) (w:Writer.progress) (seen:list Mac.word)
  (st:T.state E.local) (o c:nat{A.case_at x r rd w seen st g.client o c}) :
  Lemma (requires budget rd.pc f.read_budget /\
    (let name = g.profile.cfg.config_server_name in B.length name <= f.names /\
      g.profile == f.profiles name /\ g.profile.cfg == Repr.configured_connection_config name pub.trust_anchors time))
    (ensures (exists v. A.dispatches x st o c v)) =
  let Some cell = st.world.at g.client in let ep = cell.local in
  J.client_selected g None rd st cell;
  let name = g.profile.cfg.config_server_name in
  assert (ep.conn.cs_model.model_config == g.profile.cfg /\ f.profiles name == g.profile);
  assert (EP.widths f ep == g.profile.width) by
    (FStar.Tactics.norm [delta_only [`%EP.widths]; iota; zeta]; FStar.Tactics.smt ());
  let a = Op.action g rd ep 0 in
  let v:A.reader_inputs = {history=[];network=B.empty;application=B.empty;capacity=f.room;point;action=a} in
  let input = B.take (min o (B.length cell.pending)) cell.pending in let work = min x.b.per_drive st.world.work_left in
  let one (op:R.operation) : Lemma (Op.select ep a == Some op /\ Op.enabled ep 0 op ==>
    x.k.drive N.Client ep st.world.rng input c work ==
      D.Return (Op.drive ep B.empty B.empty op [] input c g.profile.width g.profile.other f.room)) =
    if Op.select ep a == Some op /\ Op.enabled ep 0 op then match op with
    | R.ValidateChain -> validate s bs f fuel tail () g rd ep st.world.rng input c work
    | R.VerifyCV -> verify_cv s bs f fuel tail () g rd ep point st.world.rng input c work
    | R.NetworkRead | R.ProbeRead | R.LocalDrain ->
      io s bs f fuel tail () g rd ep op st.world.rng input c work in
  FStar.Classical.forall_intro one;
  introduce exists v'. A.dispatches x st o c v' with v and ()
