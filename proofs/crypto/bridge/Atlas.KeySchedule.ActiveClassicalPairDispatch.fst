module Atlas.KeySchedule.ActiveClassicalPairDispatch

module N = Atlas.KeySchedule.ActiveHandshake
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module Read = Atlas.KeySchedule.ActiveServerFinishedIngress
module J = Atlas.KeySchedule.ActivePairJointState
module A = Atlas.KeySchedule.ActivePairInstalledInduction
module K = Atlas.KeySchedule.ActivePairInstalledKernel
module P = Atlas.KeySchedule.ActivePairPendingKeys
module Tools = Atlas.KeySchedule.ActivePairFlightTools
module Compare = Atlas.KeySchedule.ActivePairIssuedComparison
module Reader = Atlas.KeySchedule.ActiveClassicalReaderDispatch
module Server = Atlas.KeySchedule.ActiveClassicalServerDispatch
module Pending = Atlas.KeySchedule.ActiveClassicalPendingDispatch
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module Cert = Atlas.KeySchedule.ClientCertificate
module B = TLS13.Bytes
module R = Atlas.KeySchedule.ActivePairReaderState
module CS = TLS13.Spec.StateMachine
module SZ = FStar.SizeT
module Name = Atlas.KeySchedule.ActiveSessionNames
module Plan = Atlas.KeySchedule.ActivePairRefreshSelect
module Cut = Atlas.KeySchedule.ActivePairInterleaving
module Cfg = Atlas.KeySchedule.ActiveNamedConfiguration
module Startup = Atlas.KeySchedule.ActiveEndpointStartup
module TBld = Atlas.KeySchedule.ActivePairServerTail
module Hello = Atlas.KeySchedule.ActivePairHelloGame
module Material = Atlas.KeySchedule.ActivePairRefreshMaterial
module F = TLS.OutputFunctionality

// The post-Finished reader's parameters belong to the endpoint, not the guess.
let dispatch (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (s:U.provisioning count) (bs:list (Alias.binding s))
  (f:EP.parameters pub time TB.limit{Cert.wire_bound <= f.leaf_bound /\ Atlas.KeySchedule.X25519.realizes f.x})
  (fuel:SZ.t) (rest:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (d:Read.decoder) (width:nat -> nat) (other:SZ.t{SZ.v other > 0})
  (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g) (remaining:nat)
  (m:Tools.material{g.src.cred == m.server}) (sn cn:B.bytes) :
  Lemma (requires
    x.k == EP.kernel s bs f fuel (Read.kernel f.protected.installs d f.mac width other rest) () /\
    g.profile.width == width /\ g.profile.other == other /\ g.profile == f.profiles cn /\
    cn == g.profile.cfg.config_server_name /\ B.length cn <= f.names /\
    Init.trusted time pub x.k.credentials /\ N.lookup cn x.k.credentials == Some m.client /\
    N.lookup sn (Alias.directory bs) == Some m.server /\
    (match g.src.cfg.config_server with | Some cfg -> cfg.CS.server_credential_identity == m.server.identity | _ -> False) /\
    K.agrees x y.tools /\ x.tools == Tools.provision g.alg g.profile.cfg f.room x.b.actions m f.policy /\
    (forall r (rd:R.result) w seen st o c. r < remaining /\ A.case_at x r rd w seen st g.client o c ==> Reader.budget rd.pc f.read_budget))
    (ensures Compare.dispatches x y f.x remaining) =
  let tail = Read.kernel f.protected.installs d f.mac width other rest in
  EP.dispatch s bs f fuel tail () cn;
  Reader.provisioned x pub time cn m f.room f.policy;
  Pending.pending s bs f fuel tail () x;
  introduce forall r rd w seen st o c. r < remaining /\ A.case_at x r rd w seen st g.client o c ==>
    (exists v. A.dispatches x st o c v)
    with introduce _ ==> _ with (Reader.installed s bs f fuel tail () x m.client.verification_point r rd w seen st o c);
  introduce forall r rd w seen st o c. r < remaining /\ A.case_at x r rd w seen st g.server o c ==>
    (exists i. K.dispatches x y.tools st o c i)
    with introduce _ ==> _ with (Server.selected s bs f fuel rest () d g x y.tools m f.room sn w rd r None seen st o c);
  introduce forall r (pc:Atlas.KeySchedule.ActivePairPendingScore.pending) rd w seen st o c.
    r < remaining /\ P.case_at x r pc rd w seen st g.server o c ==> (exists i. K.dispatches x y.tools st o c i)
    with introduce _ ==> _ with (Server.selected s bs f fuel rest () d g x y.tools m f.room sn w rd r (Some pc) seen st o c)

private let server_name (client:N.sid) (k:N.kernel E.local) (plan:Plan.plan) (m:Tools.material{Tools.resolve client k plan == Some m}) :
  Ghost B.bytes (requires True) (ensures fun sn -> N.lookup sn k.credentials == Some m.server) =
  let Cut.DriveAt w _ _ _ _ = plan.cut in
  let Some cn = Name.name N.Client client w.public_log in let Some sn = Name.name N.Server plan.server w.public_log in
  (match N.lookup cn k.credentials,N.lookup sn k.credentials,plan.certificate with | Some _,Some _,Some _ -> () | _ -> false_elim ());
  sn

let provisioned (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (s:U.provisioning count) (bs:list (Alias.binding s))
  (f:EP.parameters pub time TB.limit{Cert.wire_bound <= f.leaf_bound /\ Atlas.KeySchedule.X25519.realizes f.x})
  (fuel:SZ.t{SZ.v fuel > 0}) (rest:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (d:Read.decoder) (width:nat -> nat) (other:SZ.t{SZ.v other > 0})
  (cn:B.bytes) (client:N.sid) (blank:E.local) (b:N.limits) (a:N.strategy) (i j:nat) (start:CS.handshake_start) :
  Lemma (requires (f.profiles cn).width == width /\ (f.profiles cn).other == other /\
    Init.trusted time pub (Alias.directory bs) /\
    (forall name cred. N.lookup name (Alias.directory bs) == Some cred ==> B.length name <= f.names) /\
    None? f.read_budget)
    (ensures (let tail = Read.kernel f.protected.installs d f.mac width other rest in
      Compare.provisioned client blank (f.profiles cn) b (EP.kernel s bs f fuel tail ()) a i j start f.x f.room f.policy)) =
  let tail = Read.kernel f.protected.installs d f.mac width other rest in let k = EP.kernel s bs f fuel tail () in let p = f.profiles cn in
  Startup.initial pub (Alias.directory bs) fuel time (EP.rest s bs f tail) f.policy f.x f.p256 ();
  let directory (name:B.bytes) (cred:N.credential) : Lemma (N.lookup name k.credentials == Some cred ==>
    Cfg.identity (k.init_server name cred).conn.cs_model.model_config cred) = () in
  FStar.Classical.forall_intro_2 directory;
  assert (Cfg.directory k);
  let one server prefix r (plan:Plan.plan) (m:Tools.material) (cell:N.cell E.local) (out:Hello.receipt{Some? out.issued})
    (g:J.issued) (x:A.context g F.state) (y:P.online g) :
    Lemma (let src = Material.credential_source m.server cell.local.conn.cs_model.model_config in
      let decoder = TBld.record_decoder (CS.aead_alg_of_cipher_suite plan.header.suite) in
      r <= b.actions /\ Tools.resolve client k plan == Some m /\ N.lookup p.cfg.config_server_name k.credentials == Some m.client /\
      Cfg.identity src.cfg m.server /\
      Compare.configured x y client server p src out k b i j a start blank plan prefix m decoder (TBld.finished_builder ()) f.room f.policy ==>
      Compare.dispatches x y f.x r) =
    let src = Material.credential_source m.server cell.local.conn.cs_model.model_config in
    let decoder = TBld.record_decoder (CS.aead_alg_of_cipher_suite plan.header.suite) in
    if r <= b.actions /\ Tools.resolve client k plan == Some m /\ N.lookup p.cfg.config_server_name k.credentials == Some m.client /\
      Cfg.identity src.cfg m.server /\
      Compare.configured x y client server p src out k b i j a start blank plan prefix m decoder (TBld.finished_builder ()) f.room f.policy then (
      let sn = server_name client k plan m in
      introduce forall n (rd:R.result) w seen st o c. n < r /\ A.case_at x n rd w seen st g.client o c ==> Reader.budget rd.pc f.read_budget
        with (match rd.pc with | Atlas.KeySchedule.ActiveClientClock.Read _ | Atlas.KeySchedule.ActiveClientClock.Tick _ | _ -> ());
      dispatch s bs f fuel rest () d width other x y r m sn cn) in
  FStar.Classical.forall_intro (fun server -> FStar.Classical.forall_intro (fun prefix -> FStar.Classical.forall_intro (fun r ->
    FStar.Classical.forall_intro (fun plan -> FStar.Classical.forall_intro (fun m -> FStar.Classical.forall_intro (fun cell ->
      FStar.Classical.forall_intro (fun out -> FStar.Classical.forall_intro (fun g -> FStar.Classical.forall_intro_2 (one server prefix r plan m cell out g)))))))));
  assert (Compare.provisioned client blank p b k a i j start f.x f.room f.policy) by
    (FStar.Tactics.norm [delta_only [`%Compare.provisioned];iota;zeta]; FStar.Tactics.split (); FStar.Tactics.assumption (); FStar.Tactics.assumption ())
