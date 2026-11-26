module Atlas.KeySchedule.ActiveServerWriteProjection

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module W = Atlas.KeySchedule.ActiveServerFlightLaw
module CV = Atlas.KeySchedule.ActiveCertificateVerifyLaw
module Cert = Atlas.KeySchedule.ActiveCertificateLaw
module EE = Atlas.KeySchedule.ActiveExtensionsLaw
module Install = Atlas.KeySchedule.ActiveInstallLaw
module Step = Atlas.KeySchedule.ActiveServerInstallStep
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module P = Atlas.KeySchedule.ActiveTraceProjection
module Src = Atlas.KeySchedule.ActiveSigningSource
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module CS = TLS13.Spec.StateMachine
module ST = TLS13.Impl.Server.Types
module D = SSProve.Distribution
module B = TLS13.Bytes

let domain (r:N.role) (ep:E.local) = match r with
  | N.Server -> E.synchronized ep /\ ST.server_end_to_end_invariant ep.conn
  | N.Client -> True

let write (#n:nat) (f:W.tools n) (ep:E.local{domain N.Server ep})
  (src:Auth.source{src.cfg == ep.conn.cs_model.model_config}) (av cap:nat) :
  Lemma (requires CV.selected ep \/ Cert.selected ep \/ EE.selected ep)
    (ensures (let q:N.quantum E.local N.Server av cap = if CV.selected ep then CV.issue f.verify ep av cap
      else if Cert.selected ep then Cert.issue f.certificate ep av cap else EE.issue f.extensions ep av cap in
      domain N.Server q.local' /\ q.outcome == E.status q.local'.pc /\ Src.acts src ep.conn (P.quantum E.project q))) =
  if CV.selected ep then (
    CV.native f.verify src ep av cap; let _ = E.server_flight_write src 3 ep av cap in ())
  else if Cert.selected ep then (
    Cert.native f.certificate src ep av cap; let _ = E.server_flight_write src 1 ep av cap in ())
  else (EE.native f.extensions src ep av cap; let _ = E.server_flight_write src 0 ep av cap in ())

let writes (#n:nat) (f:W.tools n) (seed:Auth.source) (v:N.kernel CS.connection_state)
  (tail:N.kernel E.local{Guard.implements domain tail E.project (Src.contract v)}) :
  Lemma (Guard.implements domain (W.writes f tail) E.project (Src.contract v)) =
  let k = W.writes f tail in
  introduce forall (r:N.role) (ep:E.local) (h:N.rng_history) (input:B.bytes) (cap w:nat). domain r ep ==>
    D.supported (k.drive r ep h input cap w) (fun q -> domain r q.local' /\
      Src.contract v r (E.project ep) h input cap w (P.quantum E.project q))
  with (if domain r ep then (
    Guard.at domain E.project (Src.contract v) tail r ep h input cap w;
    match r with | N.Client -> () | N.Server ->
    let av = B.length input in let d = k.drive N.Server ep h input cap w in
    if w = 0 then assert (d == tail.drive N.Server ep h input cap w)
    else if CV.selected ep || Cert.selected ep || EE.selected ep then (
      let q:N.quantum E.local N.Server av cap = if CV.selected ep then CV.issue f.verify ep av cap
        else if Cert.selected ep then Cert.issue f.certificate ep av cap else EE.issue f.extensions ep av cap in
      write f ep {seed with cfg=ep.conn.cs_model.model_config} av cap;
      introduce forall (src:Auth.source). Src.installed v src /\ ep.conn.cs_model.model_config == src.cfg ==>
        Src.acts src ep.conn (P.quantum E.project q) with introduce _ ==> _ with (write f ep src av cap);
      assert (d == D.Return #(N.quantum E.local N.Server av cap) q))
    else if Install.selected n ep then (
      assert (Step.enabled ep.conn); Install.native f.installs ep av cap;
      let q = E.server_install ep av cap in assert (d == D.Return #(N.quantum E.local N.Server av cap) q))
    else assert (d == tail.drive N.Server ep h input cap w)))

module Sig = Atlas.KeySchedule.ActiveSigningLaw
module BS = Atlas.KeySchedule.ActiveBufferedSigner
module Call = Atlas.KeySchedule.ActiveSigningCall
module Sign = Atlas.KeySchedule.Signing
module Program = Atlas.KeySchedule.ActiveCredentialProgram
module Prefix = Atlas.KeySchedule.ActivePrefix
module G = Atlas.KeySchedule.ActiveSignGeneration
module SStep = Atlas.KeySchedule.ActiveServerSignStep
module LT = TLS13.Impl.Server.LocalTrace
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module HT = TLS13.Impl.Server.HandshakeTrace
module Clock = Atlas.KeySchedule.ActiveServerClock
module Types = TLS13.Types

private let rec offered (xs:list Types.signature_scheme) (alg:Types.signature_scheme) :
  Lemma (FStar.List.Tot.mem alg xs ==> CS.signature_scheme_offered xs alg) (decreases xs) =
  match xs with | [] -> () | _::tl -> offered tl alg

private let witness (#n:nat) (f:Sig.input n) (src:Auth.source)
  (ep:BS.endpoint{domain N.Server ep /\ Sig.selected n src ep /\ src.cfg == ep.conn.cs_model.model_config})
  (fuel:pos{ep.pc == E.Server (Clock.Tick fuel)}) (av cap:nat) (v:option Sign.nonce) :
  Lemma (let t = ep.conn.cs_model.model_handshake.hs_transcript in
    match BS.resume ep (Sig.replay f ep.conn fuel av cap) (Call.observed src.signer (f t) v) with
    | None -> False | Some q -> BS.witnessed ep src q) =
  let st = ep.conn in let t = st.cs_model.model_handshake.hs_transcript in
  let reply = Call.observed src.signer (f t) v in
  TLS13.Crypto.Spec.lemma_credential_signature_scheme_def src.cred.identity;
  offered st.cs_model.model_config.config_signature_schemes Types.Ecdsa_secp256r1_sha256;
  FStar.Seq.lemma_eq_intro B.empty B.empty;
  G.valid_local src.cred src.signer st B.empty v; G.generates src.cred src.signer st v;
  let Some u = SStep.resume t reply in let ds = G.draws v in let l = G.local st u ds in
  let s = G.step st u ds in let status = BL.write_status l.response l.written in
  (match u.cv with | None | Some _ -> ());
  assert (LT.follows src.cred.identity src.cred.scalar st l.after [l] /\ LT.draws [l] == ds);
  assert (BL.execution st l.after src.cred.identity src.cred.scalar 1 status [l]);
  assert (HT.valid src.cred.identity src.cred.scalar s);
  SStep.native src.cred src.signer l;
  let Some (pc,q) = Sig.replay f st fuel av cap reply in let rich = E.retain_server ep (pc,q) in
  FStar.Seq.lemma_eq_elim B.empty FStar.Seq.empty;
  FStar.Seq.append_empty_r st.cs_wire_log.raw_received;
  assert (q.local' == s.after /\ E.synchronized rich.local');
  introduce exists (a:HT.step). HT.valid src.cred.identity src.cred.scalar a /\ a.before == st /\ a.after == q.local' /\
    Atlas.KeySchedule.ActiveServerJournal.signing_attempts (Atlas.KeySchedule.ActiveServerJournal.quantum src.cred src.signer a) == q.attempts /\
    Atlas.KeySchedule.ActiveServerMilestone.milestones src.cred src.signer a == q.milestones /\
    (q.outcome == N.Running ==> HT.continuing a.action /\ HT.write_complete a.action /\ a.after.cs_model.model_config == src.cfg)
    with s and ()

// Installed sources may use different realizations of the same signing key.
let signing (#n:nat) (f:Sig.input n) (route:Auth.source) (src:Auth.source{src.cred == route.cred})
  (ep:BS.endpoint{domain N.Server ep /\ Sig.selected n route ep /\ src.cfg == ep.conn.cs_model.model_config})
  (fuel:pos{ep.pc == E.Server (Clock.Tick fuel)})
  (av cap:nat) (fail:D.weight) :
  Lemma (D.supported (Sig.law f route ep fuel av cap fail) (BS.witnessed ep src)) =
  let action = Sig.run f route ep fuel av cap in let t = ep.conn.cs_model.model_handshake.hs_transcript in
  let draws = Program.signing_draw Prefix.signing_nonces fail in
  let one (v:option Sign.nonce) : Lemma (BS.witnessed ep src (action v)) =
    (match v with | None -> () | Some nonce ->
      assert (route.signer.sign (f t) nonce == src.signer.sign (f t) nonce));
    assert (Call.observed route.signer (f t) v == Call.observed src.signer (f t) v);
    let q = Sig.sample f route ep fuel av cap v in
    witness f src ep fuel av cap v;
    assert (q == action v) in
  FStar.Classical.forall_intro one;
  let law = Sig.law f route ep fuel av cap fail in
  D.bind_ext draws (fun v -> D.Return (Sig.run f route ep fuel av cap v)) (fun v -> D.Return (action v));
  assert (law == D.map action draws);
  D.supported_all draws (fun v -> BS.witnessed ep src (action v));
  D.supported_map draws action (BS.witnessed ep src)

module Alias = Atlas.KeySchedule.ActiveAliases
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Init = Atlas.KeySchedule.ActiveEndpointInitialization

let configured (v:N.kernel CS.connection_state) =
  forall nm (cred:N.credential). N.lookup nm v.credentials == Some cred ==>
    v.init_server nm cred == CS.initial (Init.server_cfg cred.identity)

let installed_route (#count:pos) (s:U.provisioning count) (bs:list (Alias.binding s))
  (v:N.kernel CS.connection_state{v.credentials == Alias.directory bs /\ configured v})
  (ep:E.local) (src:Auth.source{Src.installed v src /\ src.cfg == ep.conn.cs_model.model_config}) :
  Lemma (match W.route bs ep with | None -> False | Some b -> Alias.credential b == src.cred) =
  eliminate exists nm. N.lookup nm v.credentials == Some src.cred /\
    v.init_server nm src.cred == CS.initial src.cfg with (
    let b = Alias.registered s bs nm src.cred in
    assert (src.cfg == Init.server_cfg src.cred.identity);
    W.bound_route s bs b ep)

module Prod = Atlas.KeySchedule.ActiveProductionLaw

let finished (#n:nat) (f:W.tools n) (route:Auth.source)
  (ep:E.local{domain N.Server ep /\ Prod.selected n ep /\ ep.conn.cs_model.model_config == route.cfg})
  (src:Auth.source{src.cred == route.cred /\ src.cfg == route.cfg}) (av cap:nat) :
  Lemma (let q = Prod.issue f.installs f.finished route.cred.verification_point ep av cap in
    domain N.Server q.local' /\ q.outcome == E.status q.local'.pc /\ Src.acts src ep.conn (P.quantum E.project q)) =
  Prod.native f.installs f.finished src ep av cap;
  let _ = E.server_finished_write src ep av cap in ()

let selected_signing (#n:nat) (f:Sig.input n) (route:Auth.source) (src:Auth.source{src.cred == route.cred})
  (ep:E.local{domain N.Server ep /\ Sig.selected n route ep /\
    ep.conn.cs_model.model_config == src.cfg}) (av cap:nat) (work:pos) (fail:D.weight) :
  Lemma (D.supported (Sig.issue f route ep av cap work fail) (BS.witnessed ep src)) =
  let E.Server (Clock.Tick fuel) = ep.pc in
  signing f route src ep fuel av cap fail;
  let _ = Sig.issue f route ep av cap work fail in ()

let rec all_sources (#a:Type0) (d:D.dist a) (p:Auth.source -> a -> prop) :
  Lemma (requires forall src. D.supported d (p src))
    (ensures D.supported d (fun q -> forall src. p src q)) (decreases d) =
  match d with | D.Return _ | D.Abort -> () | D.Choice l r | D.Weighted _ l r ->
    all_sources l p; all_sources r p

module RNG = Atlas.KeySchedule.RandomTrace

let flight (#n:nat) (#count:pos) (s:U.provisioning count) (bs:list (Alias.binding s))
  (v:N.kernel CS.connection_state{v.credentials == Alias.directory bs /\ configured v})
  (f:W.tools n) (policy:RNG.failure_policy)
  (tail:N.kernel E.local{Guard.implements domain tail E.project (Src.contract v)})
  (ep:E.local{domain N.Server ep}) (h:N.rng_history) (input:B.bytes) (cap work:nat) :
  Lemma (let k = W.kernel s bs f policy tail in
      D.supported (k.drive N.Server ep h input cap work) (fun q -> domain N.Server q.local' /\
        Src.contract v N.Server (E.project ep) h input cap work (P.quantum E.project q))) =
  let av = B.length input in let k = W.kernel s bs f policy tail in
  let d = k.drive N.Server ep h input cap work in let rest = W.writes f tail in
  TLS13.Crypto.Spec.lemma_credential_signature_scheme_def (s.cred 0).identity;
  let seed:Auth.source = {cred=s.cred 0;signer=s.signer 0;cfg=ep.conn.cs_model.model_config} in
  writes f seed v tail; Guard.at domain E.project (Src.contract v) rest N.Server ep h input cap work;
  match W.route bs ep with | None -> () | Some b ->
    let route = W.source s b ep.conn.cs_model.model_config in
    if work = 0 then assert (d == rest.drive N.Server ep h input cap work)
    else if Prod.selected n ep then (
      let q = Prod.issue f.installs f.finished route.cred.verification_point ep av cap in
      finished f route ep route av cap;
      introduce forall (src:Auth.source). Src.installed v src /\ ep.conn.cs_model.model_config == src.cfg ==>
        Src.acts src ep.conn (P.quantum E.project q) with introduce _ ==> _ with (
          installed_route s bs v ep src; finished f route ep src av cap);
      assert (d == D.Return #(N.quantum E.local N.Server av cap) q))
    else if Sig.selected n route ep then (
      let draw = Sig.issue f.signing route ep av cap work (policy h 32) in
      assert (d == draw);
      selected_signing f.signing route route ep av cap work (policy h 32);
      let p (src:Auth.source) (q:N.quantum E.local N.Server av cap) = Src.installed v src /\
        ep.conn.cs_model.model_config == src.cfg ==> Src.acts src ep.conn (P.quantum E.project q) in
      let one (src:Auth.source) : Lemma (D.supported d (p src)) =
        if Src.installed v src /\ ep.conn.cs_model.model_config == src.cfg then (
          installed_route s bs v ep src;
          selected_signing f.signing route src ep av cap work (policy h 32);
          D.supported_mono d (BS.witnessed ep src) (p src))
        else D.supported_all d (p src) in
      FStar.Classical.forall_intro one; all_sources d p;
      D.supported_conj d (BS.witnessed ep route) (fun q -> forall src. p src q);
      D.supported_mono d (fun q -> BS.witnessed ep route q /\ (forall src. p src q))
        (fun q -> domain N.Server q.local' /\ Src.contract v N.Server (E.project ep) h input cap work (P.quantum E.project q)))
    else assert (d == rest.drive N.Server ep h input cap work)

let projection (#n:nat) (#count:pos) (s:U.provisioning count) (bs:list (Alias.binding s))
  (v:N.kernel CS.connection_state{v.credentials == Alias.directory bs /\ configured v})
  (f:W.tools n) (policy:RNG.failure_policy)
  (tail:N.kernel E.local{Guard.implements domain tail E.project (Src.contract v)}) :
  Lemma (Guard.implements domain (W.kernel s bs f policy tail) E.project (Src.contract v)) =
  let k = W.kernel s bs f policy tail in
  let post (r:N.role) (ep:E.local) (h:N.rng_history) (input:B.bytes) (cap work:nat) (q:N.quantum E.local r (B.length input) cap) =
    domain r q.local' /\ Src.contract v r (E.project ep) h input cap work (P.quantum E.project q) in
  let all = introduce forall (r:N.role) (ep:E.local) (h:N.rng_history) (input:B.bytes) (cap work:nat). domain r ep ==>
    D.supported (k.drive r ep h input cap work) (fun q -> domain r q.local' /\
      Src.contract v r (E.project ep) h input cap work (P.quantum E.project q))
  with introduce _ ==> _ with (
    (match r as side returns squash (domain side ep ==> D.supported (k.drive side ep h input cap work) (post side ep h input cap work)) with
    | N.Client -> D.supported_all (k.drive N.Client ep h input cap work) (post N.Client ep h input cap work)
    | N.Server -> if domain N.Server ep then (
        flight s bs v f policy tail ep h input cap work;
        D.supported_mono (k.drive N.Server ep h input cap work)
          (fun q -> domain N.Server q.local' /\ Src.contract v N.Server (E.project ep) h input cap work (P.quantum E.project q))
          (post N.Server ep h input cap work)));
    D.supported_mono (k.drive r ep h input cap work) (post r ep h input cap work)
      (fun q -> domain r q.local' /\ Src.contract v r (E.project ep) h input cap work (P.quantum E.project q))) in
  assert (Guard.implements domain k E.project (Src.contract v)) by
    (FStar.Tactics.norm [delta_only [`%Guard.implements]]; FStar.Tactics.exact (quote all))

module SZ = FStar.SizeT
module Start = Atlas.KeySchedule.ActiveSessionStart
module Scheduler = Atlas.KeySchedule.ActiveCredentialScheduler
module Bounds = TLS13.Impl.ConnectionState.Bounds

let setup (fuel time:SZ.t) (pub:N.public_setup)
  (k:N.kernel E.local{Scheduler.initializes k (Init.init fuel time pub) /\
    (forall nm (c:N.credential). N.lookup nm k.credentials == Some c ==> B.length c.identity <= Bounds.max_server_certificate_chain_len)})
  (v:N.kernel CS.connection_state{P.setup E.project k v}) :
  Lemma (Guard.initializes domain k /\ configured v) =
  let one nm (cred:N.credential) : Lemma (N.lookup nm k.credentials == Some cred ==>
    domain N.Server (k.init_server nm cred) /\ v.init_server nm cred == CS.initial (Init.server_cfg cred.identity)) =
    if N.lookup nm k.credentials == Some cred then (
      Init.allocation fuel cred;
      let _ = E.initial_server (Init.server_cfg cred.identity) fuel in
      assert ((Init.init fuel time pub).server nm cred.identity cred.verification_point == k.init_server nm cred);
      assert (E.project (k.init_server nm cred) == v.init_server nm cred)) in
  FStar.Classical.forall_intro_2 one;
  introduce forall (c:N.cell E.local) nm. Start.from k c nm ==> domain c.side c.local with (
    match c.side,N.lookup nm k.credentials with | N.Client,_ | N.Server,None -> () | N.Server,Some cred -> one nm cred)
