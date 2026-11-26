module Atlas.KeySchedule.ActiveClassicalPendingDispatch

module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module A = Atlas.KeySchedule.ActivePairInstalledInduction
module P = Atlas.KeySchedule.ActivePairPendingKeys
module J = Atlas.KeySchedule.ActivePairJointState
module Setup = Atlas.KeySchedule.ActiveClientSetupLaw
module Key = Atlas.KeySchedule.ActiveClientKeyDispatch
module Start = Atlas.KeySchedule.ActiveEndpointStartup
module Exact = Atlas.KeySchedule.ActivePairSetupInstall
module Ph = Atlas.KeySchedule.ActivePairClientSetup
module Prefix = Atlas.KeySchedule.ClientInstallationPrefix
module Room = Atlas.KeySchedule.ActivePairReaderRoom
module Bound = Atlas.KeySchedule.ActiveTranscriptBounds
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module X = Atlas.KeySchedule.X25519
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module W = Atlas.KeySchedule.ActivePairOfferWait
module R = Atlas.KeySchedule.ActivePairReaderState
module Writer = Atlas.KeySchedule.ActivePairWriterState
module Alias = Atlas.KeySchedule.ActiveAliases
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module T = Atlas.KeySchedule.ActiveChronology
module SZ = FStar.SizeT
module D = SSProve.Distribution

private let aligned (g:J.issued) (origin:CS.connection_state{J.origin g origin})
  (phase:Ph.phase) (ticks:pos) (physical:B.bytes) (ahead:R.pending)
  (ep:E.local{Exact.aligned origin phase ticks physical ahead ep}) :
  Lemma (ep.conn.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloReceived /\
    not (Start.select ep) /\ B.length origin.cs_model.model_handshake.hs_transcript <= Bound.limit) =
  let i = match phase with | Ph.DrainKeys i | Ph.Install i -> i | Ph.Probe -> 2 | Ph.Derive -> false_elim () in
  Prefix.state_frame origin i; Prefix.phase_control origin i; Room.room ep.conn

let client (#pub:N.public_setup) (#time:SZ.t) (#count:pos)
  (s:Atlas.KeySchedule.ActiveCredentialUnion.provisioning count) (bs:list (Alias.binding s))
  (f:EP.parameters pub time Bound.limit{X.realizes f.x}) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (#g:J.issued) (#db:Type0)
  (x:A.context g db{x.k == EP.kernel s bs f fuel tail ()})
  (r:nat) (phase:Ph.phase) (ticks:pos) (physical:B.bytes) (ahead:R.pending)
  (rd:R.result) (w:Writer.progress) (seen:list Atlas.KeySchedule.ActiveFinished.word) (st:T.state E.local)
  (o c:nat{P.case_at x r (Ph.Keys phase ticks physical ahead) rd w seen st g.client o c}) :
  Lemma (P.dispatch x f.x st o c [] B.empty) =
  let pc = Ph.Keys phase ticks physical ahead in let Some cell = st.world.at g.client in let ep = cell.local in
  J.client_selected g (Some pc) rd st cell;
  let n = min o (B.length cell.pending) in let input = B.take n cell.pending in
  FStar.Seq.lemma_len_slice cell.pending 0 n;
  let work = min x.b.per_drive st.world.work_left in
  let p = f.profiles ep.conn.cs_model.model_config.config_server_name in
  let one (op:Key.op) : Lemma (Key.select ep == Some op /\ Key.enabled ep B.empty op ==>
    x.k.drive N.Client ep st.world.rng input c work == D.Return (Key.drive f.x ep B.empty op [] n c)) =
    if Key.select ep == Some op /\ Key.enabled ep B.empty op then match phase with
    | Ph.Derive ->
      eliminate exists (v:W.local). W.Received? v.progress /\ U.aligned g.profile v ep /\ Ph.resume g.raw v == Some pc with (
        let W.Received sh raw t _ = v.progress in
        assert ((W.prior g.profile.cfg v).projection == Some (Atlas.KeySchedule.ActivePairReceiveState.view ep.conn));
        assert (op == Key.Derive);
        EP.client s bs f fuel tail () ep st.world.rng input c work;
        Setup.derive p f.hello f.x f.protected.installs (EP.checks f tail) ep st.world.rng input c work [] B.empty)
    | _ ->
      eliminate exists (origin:CS.connection_state). J.origin g origin /\ Exact.aligned origin phase ticks physical ahead ep with (
        aligned g origin phase ticks physical ahead ep;
        EP.client s bs f fuel tail () ep st.world.rng input c work;
        Key.installed f.x g.profile.cfg g.raw origin phase ticks ep B.empty [] n c;
        Setup.installed p f.hello f.x f.protected.installs (EP.checks f tail) g.profile.cfg g.raw origin phase ticks ep
          st.world.rng input c work [] B.empty) in
  FStar.Classical.forall_intro one

let pending (#pub:N.public_setup) (#time:SZ.t) (#count:pos)
  (s:Atlas.KeySchedule.ActiveCredentialUnion.provisioning count) (bs:list (Alias.binding s))
  (f:EP.parameters pub time Bound.limit{X.realizes f.x}) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (#g:J.issued) (#db:Type0)
  (x:A.context g db{x.k == EP.kernel s bs f fuel tail ()}) :
  Lemma (forall r pc rd w seen st o c. Ph.Keys? pc /\ P.case_at x r pc rd w seen st g.client o c ==>
    (exists hist net. P.dispatch x f.x st o c hist net)) =
  introduce forall r pc rd w seen st o c. Ph.Keys? pc /\ P.case_at x r pc rd w seen st g.client o c ==>
    (exists hist net. P.dispatch x f.x st o c hist net) with
    (if Ph.Keys? pc /\ P.case_at x r pc rd w seen st g.client o c then (
      let Ph.Keys phase ticks physical ahead = pc in
      client s bs f fuel tail () x r phase ticks physical ahead rd w seen st o c;
      introduce exists hist net. P.dispatch x f.x st o c hist net with [] B.empty and ()))
