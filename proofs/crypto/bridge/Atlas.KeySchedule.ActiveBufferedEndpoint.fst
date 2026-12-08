module Atlas.KeySchedule.ActiveBufferedEndpoint

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module N = Atlas.KeySchedule.ActiveHandshake
module P = Atlas.KeySchedule.ActiveTraceProjection
module CK = Atlas.KeySchedule.ActiveClientClock
module SK = Atlas.KeySchedule.ActiveServerClock
module CR = Atlas.KeySchedule.ActiveClientReadStep
module SR = Atlas.KeySchedule.ActiveReadSchedule
module Source = Atlas.KeySchedule.ActiveSigningSource
module Client = Atlas.KeySchedule.ActiveClientSession
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module CDS = TLS13.Impl.Client.Driver.State
module SDS = TLS13.Impl.Server.Driver.State
module CT = TLS13.Impl.Client.Types
module ST = TLS13.Impl.Server.Types
module Side = TLS13.Impl.Client.HandshakeSideInput
module Sch = TLS13.Impl.Server.Schedule
module SH = TLS13.Impl.Server.HandshakeTrace
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module J = Atlas.KeySchedule.ActiveServerJournal
module M = Atlas.KeySchedule.ActiveServerMilestone
module RT = TLS13.Crypto.RandomTrace
module SZ = FStar.SizeT
module CW = TLS13.Impl.Client.HandshakeTrace.Workflow
module Reach = TLS13.Spec.StateMachine.Reachability
module Epoch = TLS13.Record.Spec
module Probe = Atlas.KeySchedule.ActiveClientProbe
module Drain = Atlas.KeySchedule.ActiveClientDrain
module CH = TLS13.Impl.Client.HandshakeTrace
module CJ = Atlas.KeySchedule.ActiveClientJournal
module CQ = Atlas.KeySchedule.ActiveClientQuantum
module Start = Atlas.KeySchedule.ActiveClientStart
module Startup = Atlas.KeySchedule.ActiveClientStartStep
module X = Atlas.KeySchedule.X25519
module Hello = Atlas.KeySchedule.ClientHelloSampling
module Queries = TLS13.Impl.ConnectionState.Queries
module RNG = Atlas.KeySchedule.RandomTrace
module D = SSProve.Distribution
module L = FStar.List.Tot
module Write = Atlas.KeySchedule.ActiveClientHelloWrite
module FinWrite = Atlas.KeySchedule.ActiveClientFinishedWrite
module HelloStep = Atlas.KeySchedule.ActiveClientHelloStep
module FinishedStep = Atlas.KeySchedule.ActiveClientFinishedStep
module Reject = Atlas.KeySchedule.ActiveClientAuthReject
module CV = Atlas.KeySchedule.ActiveClientCVStep
module Chain = Atlas.KeySchedule.ActiveClientChainStep
module Install = Atlas.KeySchedule.ActiveClientInstallStep
module DH = Atlas.KeySchedule.ActiveClientDHStep
module ServerStart = Atlas.KeySchedule.ActiveServerStart
module ServerInstall = Atlas.KeySchedule.ActiveServerInstallStep
module SF = Atlas.KeySchedule.ActiveServerFinishedWrite
module FlightStep = Atlas.KeySchedule.ActiveServerFlightStep
module RefreshStop = Atlas.KeySchedule.ActiveServerRefreshStop
module Selection = Atlas.KeySchedule.ActiveServerSelection
module CM = TLS13.Impl.ConnectionState.Model
module CSL = TLS13.ConnectionState.Lemmas

type cursor = | Client : CK.cursor -> cursor | Server : SK.cursor -> cursor
let role (pc:cursor) = match pc with | Client _ -> N.Client | Server _ -> N.Server
let capacity (r:N.role) = SZ.v (match r with | N.Client -> CDS.driver_rx_capacity | N.Server -> SDS.driver_rx_capacity)
let status (pc:cursor) : N.status =
  match pc with | Client c -> CK.public_status c | Server c -> SK.public_status c

noeq type local = {
  conn:CS.connection_state;
  pc:cursor;
  ahead:b:B.bytes{B.length b <= capacity (role pc)};
  physical:B.bytes
}

let synchronized (x:local) = x.physical == B.append x.conn.cs_wire_log.raw_received x.ahead
let project (x:local) = x.conn

let initial_client (cfg:CS.connection_config{cfg.config_role == CS.ClientEndpoint}) (fuel:SZ.t)
  : x:local{x.conn == CS.initial cfg /\ x.pc == Client (CK.boundary (SZ.v fuel) x.conn) /\
    (SZ.v fuel > 0 ==> x.pc == Client (CK.Tick (SZ.v fuel))) /\
    x.ahead == B.empty /\ x.physical == B.empty /\ synchronized x /\
    Reach.connection_state_consistent x.conn /\ Queries.client_start_ready x.conn /\
    Atlas.KeySchedule.ActiveNativeOffer.invariant x.conn} =
  let st = CS.initial cfg in
  FStar.Seq.lemma_eq_elim B.empty FStar.Seq.empty;
  FStar.Seq.append_empty_r B.empty;
  {conn=st; pc=Client (CK.boundary (SZ.v fuel) st); ahead=B.empty; physical=B.empty}

let initial_server (cfg:CS.connection_config{cfg.config_role == CS.ServerEndpoint /\
    (match cfg.config_server with | None -> False | Some c ->
      B.length c.server_certificate_chain <= TLS13.Impl.ConnectionState.Bounds.max_server_certificate_chain_len)})
  (fuel:SZ.t)
  : x:local{x.conn == CS.initial cfg /\ x.pc == Server (SK.boundary (SZ.v fuel) x.conn) /\
    (SZ.v fuel > 0 ==> x.pc == Server (SK.Tick (SZ.v fuel))) /\
    x.ahead == B.empty /\ x.physical == B.empty /\ synchronized x /\
    ST.server_end_to_end_invariant x.conn /\ CM.can_start_server x.conn /\
    x.conn.cs_model.model_record.record_read == Epoch.initial_direction_state} =
  let st = CS.initial cfg in
  ST.lemma_initial_server_end_to_end_invariant cfg;
  Atlas.KeySchedule.ServerInitialPrefix.initial cfg;
  FStar.Seq.lemma_eq_elim B.empty FStar.Seq.empty;
  FStar.Seq.append_empty_r B.empty;
  {conn=st; pc=Server (SK.boundary (SZ.v fuel) st); ahead=B.empty; physical=B.empty}

private let pack (#r:N.role) (#n #cap:nat) (q:N.quantum CS.connection_state r n cap)
  (pc:cursor{role pc == r}) (ahead:B.bytes{B.length ahead <= capacity r}) (physical:B.bytes)
  : v:N.quantum local r n cap{P.quantum project v == q /\ role v.local'.pc == r /\
    v.local'.pc == pc /\ v.local'.ahead == ahead /\ v.local'.physical == physical} =
  {local'={conn=q.local';pc=pc;ahead=ahead;physical=physical};consumed=q.consumed;emitted=q.emitted;
    attempts=q.attempts;draws=q.draws;milestones=q.milestones;outcome=q.outcome}

let reads (x:local) = synchronized x /\ (match x.pc with
  | Client (CK.Read n) -> CW.handshake_read_allowed x.conn /\ Reach.connection_state_consistent x.conn /\ SZ.fits n
  | Server (SK.Read _) -> SR.read_phase x.conn /\ not (Sch.local_available x.conn) /\ ST.server_end_to_end_invariant x.conn
  | _ -> False)

let read_epoch (x:local{reads x}) : Lemma (let read = x.conn.cs_model.model_record.record_read in
  Some? read.Epoch.key ==> read.epoch =!= Epoch.Application) =
  match x.pc with
  | Client (CK.Read _) -> Atlas.KeySchedule.ActiveReadEpoch.allowed x.conn
  | Server (SK.Read _) ->
    if x.conn.cs_model.model_control = CS.ControlHandshaking CS.HsServerFinishedSent &&
       Some? x.conn.cs_model.model_record.record_read.key then
      TLS13.ConnectionState.Lemmas.lemma_server_finished_sent_read_epoch_handshake x.conn
  | _ -> false_elim ()

let read (x:local{reads x}) (h:RT.trace) (offered:B.bytes) (cap:nat) (width:nat -> nat)
  (server_fuel:SZ.t{SZ.v server_fuel > 0}) (net app:B.bytes)
  : GTot (q:N.quantum local (role x.pc) (B.length offered) cap{
    role q.local'.pc == role x.pc /\ q.outcome == status q.local'.pc /\
    q.local'.physical == B.append x.physical (B.take q.consumed offered) /\
    q.draws == [] /\ q.emitted == B.empty /\ q.attempts == [] /\
    (match role x.pc with
     | N.Client -> Client.action x.conn (P.quantum project q) /\
       TLS13.Spec.StateMachine.Reachability.connection_state_consistent q.local'.conn /\
       (CT.connection_control_not_failed q.local'.conn ==> synchronized q.local')
     | N.Server -> ST.server_end_to_end_invariant q.local'.conn /\ synchronized q.local' /\
       (forall (src:Auth.source). x.conn.cs_model.model_config == src.cfg ==> Source.acts src x.conn (P.quantum project q)))}) =
  match x.pc with
  | Client (CK.Read n) ->
    (match x.conn.cs_model.model_control with | CS.ControlNew | CS.ControlHandshaking _ -> () | _ -> false_elim ());
    let pc,left,q = CR.client_quantum x.conn h offered x.ahead width (SZ.uint_to_t n) net app cap in
    pack q (Client pc) left (B.append x.physical (B.take q.consumed offered))
  | Server (SK.Read n) ->
    let pc,left,q = SR.server_quantum x.conn offered x.ahead width server_fuel n net app cap in
    pack q (Server pc) left (B.append x.physical (B.take q.consumed offered))
  | _ -> false_elim ()

let server_probe (x:local{synchronized x /\ SR.read_phase x.conn /\
  not (Sch.local_available x.conn) /\ (match x.pc with | Server (SK.Tick n) -> n > 0 | _ -> False)})
  (available cap:nat)
  : GTot (q:N.quantum local N.Server available cap{q.local'.conn == x.conn /\
    (match x.pc with | Server (SK.Tick n) -> n > 0 /\ q.local'.pc == Server (SK.Read n) | _ -> False) /\
    q.local'.ahead == x.ahead /\ q.local'.physical == x.physical /\
    q.outcome == N.Running /\ q.consumed == 0 /\ q.emitted == B.empty /\ q.draws == [] /\ q.attempts == [] /\ q.milestones == [] /\
    (forall (src:Auth.source). x.conn.cs_model.model_config == src.cfg ==> Source.acts src x.conn (P.quantum project q))}) =
  let Server (SK.Tick n) = x.pc in
  let s:SH.step = {before=x.conn;after=x.conn;action=SH.Local BL.LocalNotReady []} in
  let q:N.quantum CS.connection_state N.Server available cap = {local'=x.conn;outcome=N.Running;consumed=0;
    emitted=B.empty;draws=[];attempts=[];milestones=[]} in
  assert (SK.advance (SK.Tick n) s == Some (SK.Read n));
  introduce forall (src:Auth.source). x.conn.cs_model.model_config == src.cfg ==> Source.acts src x.conn q
  with introduce _ ==> _ with (
    assert (SH.valid src.cred.identity src.cred.scalar s);
    introduce exists (a:SH.step). SH.valid src.cred.identity src.cred.scalar a /\ a.before == x.conn /\ a.after == q.local' /\
      J.signing_attempts (J.quantum src.cred src.signer a) == q.attempts /\ M.milestones src.cred src.signer a == q.milestones /\
      (q.outcome == N.Running ==> SH.continuing a.action /\ SH.write_complete a.action /\ a.after.cs_model.model_config == src.cfg)
      with s and ());
  pack q (Server (SK.Read n)) x.ahead x.physical

let client_probe (x:local{synchronized x /\ Reach.connection_state_consistent x.conn /\
    (match x.pc with | Client (CK.Tick n) -> SZ.fits n | _ -> False)})
  (h:RT.trace) (network:nat{Probe.idle x.conn network}) (available cap:nat)
  : GTot (q:N.quantum local N.Client available cap{Client.action x.conn (P.quantum project q) /\
    q.local'.conn == x.conn /\ q.local'.physical == x.physical /\ q.local'.ahead == x.ahead /\
    (q.outcome == N.Running ==> reads q.local') /\ q.outcome == status q.local'.pc /\
    q.draws == [] /\ q.attempts == [] /\ q.milestones == [] /\ q.consumed == 0 /\ q.emitted == B.empty /\
    (match x.pc with | Client (CK.Tick n) ->
      let next = if CW.handshake_read_allowed x.conn then CK.Read n else CK.Stop CDS.DriverWorkflowStepFailed in
      q.local'.pc == Client next /\ CK.advance (CK.Tick n) (Probe.step x.conn h network) == Some next | _ -> False)}) =
  let Client (CK.Tick n) = x.pc in
  Probe.generates x.conn h network; CJ.reachable x.conn;
  Probe.actual (Probe.step x.conn h network) network n available cap;
  let pc,q = Probe.issue x.conn n available cap in
  pack q (Client pc) x.ahead x.physical

private let map (#a #b:Type0) (f:a -> b) (d:N.law a) : e:N.law b{e == D.map f d} =
  D.expect_map_as d f (fun (_:b) -> 1.0R) (fun (_:a) -> 1.0R);
  D.map f d

let retain (x:local{Client? x.pc}) (#n #cap:nat)
  (out:CK.cursor & N.quantum CS.connection_state N.Client n cap)
  : q:N.quantum local N.Client n cap{P.quantum project q == snd out /\ q.local'.pc == Client (fst out) /\
    q.local'.ahead == x.ahead /\ q.local'.physical == x.physical} =
  let pc,q = out in pack q (Client pc) x.ahead x.physical

let client_start (x:local{(match x.pc with | Client (CK.Tick _) -> True | _ -> False) /\ synchronized x /\
    Reach.connection_state_consistent x.conn /\ Queries.client_start_ready x.conn /\ not TLS13.KEX.client_offers_hybrid})
  (policy:RNG.failure_policy) (pub:N.rng_history) (f:X.functions) (p:Hello.p256_public_function) (available cap:nat)
  : d:N.law (N.quantum local N.Client available cap){match x.pc with
      | Client (CK.Tick fuel) -> d == D.map #(CK.cursor & N.quantum CS.connection_state N.Client available cap)
          #(N.quantum local N.Client available cap) (retain x #available #cap) (Start.run policy pub f p x.conn fuel available cap)
      | _ -> False} =
  let Client (CK.Tick fuel) = x.pc in
  let d = Start.run policy pub f p x.conn fuel available cap in
  map (retain x) d

let startup_action (x:local) (h:RT.trace) (#n #cap:nat) (q:N.quantum local N.Client n cap) =
  Client.action x.conn (P.quantum project q) /\ synchronized q.local' /\ q.local'.ahead == x.ahead /\
  q.local'.physical == x.physical /\ Reach.connection_state_consistent q.local'.conn /\
  q.outcome == status q.local'.pc /\ q.consumed == 0 /\ q.attempts == [] /\ q.emitted == B.empty /\
  (match x.pc,q.local'.pc with
   | Client (CK.Tick fuel),Client pc -> exists (a:CH.step) ds.
     CH.valid a /\ a.before == x.conn /\ a.after == q.local'.conn /\ a.history == h /\
     a.final_history == L.append h ds /\ q.draws == RT.public_history ds /\ CK.advance (CK.Tick fuel) a == Some pc
   | _,_ -> False)

let retain_start (fuel:pos) (x:local{x.pc == Client (CK.Tick fuel) /\ synchronized x})
  (h:RT.trace) (#available #cap:nat) (out:CK.cursor & N.quantum CS.connection_state N.Client available cap) : Lemma
    (Startup.witnessed x.conn h fuel out ==> startup_action x h (retain x out)) =
    let pc,q = out in
    if Startup.witnessed x.conn h fuel out then
      eliminate exists (s:CH.step) ds. CH.valid s /\ CH.write_complete s.action /\ s.before == x.conn /\ s.history == h /\
        s.after == q.local' /\ CK.advance (CK.Tick fuel) s == Some pc /\ s.final_history == L.append h ds /\
        q.draws == RT.public_history ds /\ Reach.connection_state_consistent s.after /\
        s.after.cs_wire_log.raw_received == x.conn.cs_wire_log.raw_received /\ q.outcome == CK.public_status pc /\ q.attempts == [] /\
        CJ.exact x.conn /\ CJ.exact s.after /\ CQ.new_milestones s == q.milestones /\ q.consumed == 0 /\ q.emitted == B.empty
      with (
        introduce exists (a:CH.step). CH.valid a /\ CJ.exact a.before /\ CJ.exact a.after /\ a.before == x.conn /\
          a.after == q.local' /\ CQ.new_milestones a == q.milestones with s and ();
        introduce exists (a:CH.step) t. CH.valid a /\ a.before == x.conn /\ a.after == q.local' /\ a.history == h /\
          a.final_history == L.append h t /\ q.draws == RT.public_history t /\ CK.advance (CK.Tick fuel) a == Some pc
          with s ds and ())

let start_law (x:local{(match x.pc with | Client (CK.Tick _) -> True | _ -> False) /\ synchronized x /\
    Reach.connection_state_consistent x.conn /\ Queries.client_start_ready x.conn /\ not TLS13.KEX.client_offers_hybrid})
  (policy:RNG.failure_policy) (h:RT.trace) (f:X.functions{X.realizes f}) (p:Hello.p256_public_function{Hello.realizes_p256 p})
  (network:B.bytes) (available cap:nat)
  : Lemma (D.supported (client_start x policy (RT.public_history h) f p available cap) (startup_action x h)) =
  let Client (CK.Tick fuel) = x.pc in
  let d = Start.run policy (RT.public_history h) f p x.conn fuel available cap in
  assert (client_start x policy (RT.public_history h) f p available cap == D.map (retain x) d);
  Startup.sampled policy f p x.conn h network fuel available cap;
  let one = retain_start fuel x h #available #cap in
  FStar.Classical.forall_intro one;
  D.supported_mono d (Startup.witnessed x.conn h fuel) (fun out -> startup_action x h (retain x out));
  D.supported_map d (retain x) (startup_action x h)

let client_drain (x:local{synchronized x /\ Reach.connection_state_consistent x.conn /\
    (match x.pc with | Client (CK.Drain _) -> True | _ -> False)})
  (h:RT.trace) (available cap:nat)
  : GTot (q:N.quantum local N.Client available cap{Client.action x.conn (P.quantum project q) /\
    q.local'.conn == Drain.next x.conn /\ Reach.connection_state_consistent q.local'.conn /\
    synchronized q.local' /\ q.local'.physical == x.physical /\ q.local'.ahead == x.ahead /\
    (Drain.next x.conn == x.conn ==> q.milestones == []) /\
    q.draws == [] /\ q.attempts == [] /\ q.consumed == 0 /\ q.emitted == B.empty /\ q.outcome == status q.local'.pc /\
    (match x.pc with | Client (CK.Drain n) -> q.local'.pc == Client (CK.boundary (n-1) q.local'.conn) | _ -> False)}) =
  let Client (CK.Drain n) = x.pc in let s = Drain.step x.conn h in
  Drain.generates x.conn h n; Drain.actual s n available cap;
  TLS13.Impl.Client.Drain.lemma_drained_facts x.conn s.after;
  FStar.Seq.lemma_eq_elim s.after.cs_wire_log.raw_received x.conn.cs_wire_log.raw_received;
  let pc,q = Drain.issue x.conn n available cap in
  (if Drain.next x.conn = x.conn then (
    CJ.reachable x.conn;
    match CJ.journal x.conn with | Some (_,None) | Some (_,Some _) -> () | None -> false_elim ()));
  introduce exists (a:CH.step). CH.valid a /\ CJ.exact a.before /\ CJ.exact a.after /\
    a.before == x.conn /\ a.after == q.local' /\ CQ.new_milestones a == q.milestones with s and ();
  pack q (Client pc) x.ahead x.physical

let client_auth_reject (c:Reject.check) (x:local{synchronized x /\ Reach.connection_state_consistent x.conn /\
    (match x.pc with | Client (CK.Tick _) -> True | _ -> False)})
  (h:RT.trace) (network:B.bytes{TLS13.Impl.Client.local_action_enabled x.conn (B.length network) 0 (Reject.kind c)})
  (capacity:nat{Reject.rejected c x.conn capacity}) (available cap:nat)
  : GTot (q:N.quantum local N.Client available cap{Client.action x.conn (P.quantum project q) /\
    q.local'.conn == x.conn /\ q.local'.ahead == x.ahead /\ q.local'.physical == x.physical /\
    q.local'.pc == Client (CK.Stop CDS.DriverWorkflowStepFailed) /\ q.outcome == N.Failure /\
    q.consumed == 0 /\ q.emitted == B.empty /\ q.draws == [] /\ q.attempts == [] /\ q.milestones == []}) =
  let Client (CK.Tick fuel) = x.pc in
  let s = Reject.step c x.conn h network in
  Reject.generates c x.conn h network capacity fuel;
  CJ.reachable x.conn;
  Reject.actual c s capacity fuel;
  let q:N.quantum CS.connection_state N.Client available cap = {
    local'=x.conn;consumed=0;emitted=B.empty;draws=[];attempts=[];milestones=[];outcome=N.Failure} in
  introduce exists (a:CH.step). CH.valid a /\ CJ.exact a.before /\ CJ.exact a.after /\
    a.before == x.conn /\ a.after == q.local' /\ CQ.new_milestones a == q.milestones with s and ();
  pack q (Client (CK.Stop CDS.DriverWorkflowStepFailed)) x.ahead x.physical

let client_chain (x:local{synchronized x /\ Reach.connection_state_consistent x.conn /\
    (match x.pc with | Client (CK.Tick _) -> True | _ -> False)})
  (h:RT.trace) (network:B.bytes{TLS13.Impl.Client.local_action_enabled x.conn (B.length network) 0 CT.LocalValidateCertificate})
  (capacity:nat{capacity <= TLS13.Impl.ConnectionState.Bounds.max_public_key_len}) (available cap:nat)
  : GTot (q:N.quantum local N.Client available cap{Client.action x.conn (P.quantum project q) /\
    synchronized q.local' /\ Reach.connection_state_consistent q.local'.conn /\
    q.local'.ahead == x.ahead /\ q.local'.physical == x.physical /\ q.consumed == 0 /\ q.emitted == B.empty /\
    q.draws == [] /\ q.attempts == [] /\ q.milestones == [] /\ q.outcome == status q.local'.pc /\
    (match x.pc with | Client (CK.Tick ticks) -> q.local'.pc == Client
      (if q.outcome = N.Running then CK.Drain ticks else CK.Stop CDS.DriverWorkflowStepFailed) | _ -> False) /\
    (if Chain.checked x.conn capacity then TLS13.Impl.Handle.Local.validation_ready x.conn /\ q.outcome == N.Running /\
       q.local'.conn == CM.validated_certificate_state x.conn (Some?.v (TLS13.Impl.Handle.Local.validation_peer x.conn))
     else q.outcome == N.Failure /\ q.local'.conn == x.conn)}) =
  let Client (CK.Tick fuel) = x.pc in
  if Chain.checked x.conn capacity then (
    Chain.ready x.conn capacity (B.length network);
    let s = Chain.step x.conn h network in Chain.generates x.conn h network capacity fuel;
    let q:N.quantum CS.connection_state N.Client available cap = {
      local'=s.after;consumed=0;emitted=B.empty;draws=[];attempts=[];milestones=[];outcome=N.Running} in
    introduce exists (a:CH.step). CH.valid a /\ CJ.exact a.before /\ CJ.exact a.after /\
      a.before == x.conn /\ a.after == q.local' /\ CQ.new_milestones a == q.milestones with s and ();
    pack q (Client (CK.Drain fuel)) x.ahead x.physical)
  else client_auth_reject Reject.Chain x h network capacity available cap

let client_p256_cv (x:local{synchronized x /\ Reach.connection_state_consistent x.conn /\
    (match x.pc with | Client (CK.Tick _) -> True | _ -> False)})
  (h:RT.trace) (network:B.bytes{TLS13.Impl.Client.local_action_enabled x.conn (B.length network) 0 CT.LocalVerifyCertificateSignature /\
    (let hs = x.conn.cs_model.model_handshake in
     TLS13.Crypto.Spec.credential_signature_scheme (Some?.v hs.hs_validated_peer).TLS13.X509.Spec.leaf_public_key ==
       TLS13.Types.Ecdsa_secp256r1_sha256)})
  (available cap:nat)
  : GTot (q:N.quantum local N.Client available cap{Client.action x.conn (P.quantum project q) /\
    synchronized q.local' /\ Reach.connection_state_consistent q.local'.conn /\
    q.local'.ahead == x.ahead /\ q.local'.physical == x.physical /\ q.consumed == 0 /\ q.emitted == B.empty /\
    q.draws == [] /\ q.attempts == [] /\ q.milestones == [] /\ q.outcome == status q.local'.pc /\
    (match x.pc with | Client (CK.Tick ticks) -> q.local'.pc == Client
      (if q.outcome = N.Running then CK.Drain ticks else CK.Stop CDS.DriverWorkflowStepFailed) | _ -> False) /\
    (if CV.passes x.conn then q.outcome == N.Running /\
       q.local'.conn == CM.verified_certificate_signature_state x.conn (Some?.v x.conn.cs_model.model_handshake.hs_certificate_verify)
     else q.outcome == N.Failure /\ q.local'.conn == x.conn)}) =
  let Client (CK.Tick fuel) = x.pc in
  if CV.passes x.conn then (
    let s = CV.step x.conn h network in CV.generates x.conn h network fuel;
    let q:N.quantum CS.connection_state N.Client available cap = {
      local'=s.after;consumed=0;emitted=B.empty;draws=[];attempts=[];milestones=[];outcome=N.Running} in
    introduce exists (a:CH.step). CH.valid a /\ CJ.exact a.before /\ CJ.exact a.after /\
      a.before == x.conn /\ a.after == q.local' /\ CQ.new_milestones a == q.milestones with s and ();
    pack q (Client (CK.Drain fuel)) x.ahead x.physical)
  else (
    let hs = x.conn.cs_model.model_handshake in let cv = Some?.v hs.hs_certificate_verify in
    let scheme = TLS13.Wire.Semantics.certificateVerify_scheme cv in
    if scheme <> TLS13.Types.Ecdsa_secp256r1_sha256 then
      Reject.wrong_scheme (Some?.v hs.hs_validated_peer).TLS13.X509.Spec.leaf_public_key
        (Some?.v hs.hs_buffers.hb_certificate_verify_input) (TLS13.Wire.Semantics.certificateVerify_signature_bytes cv) scheme;
    client_auth_reject Reject.Signature x h network 0 available cap)

let client_dh (f:X.functions{X.realizes f})
  (x:local{synchronized x /\ Reach.connection_state_consistent x.conn /\ DH.enabled x.conn /\
    (match x.pc with | Client (CK.Tick _) -> True | _ -> False)})
  (h:RT.trace) (network:B.bytes) (available cap:nat)
  : GTot (q:N.quantum local N.Client available cap{Client.action x.conn (P.quantum project q) /\
    Reach.connection_state_consistent q.local'.conn /\ synchronized q.local' /\
    q.local'.ahead == x.ahead /\ q.local'.physical == x.physical /\ q.consumed == 0 /\ q.emitted == B.empty /\
    q.draws == [] /\ q.attempts == [] /\ q.milestones == [] /\ q.outcome == status q.local'.pc /\
    (let v = DH.shared f x.conn in q.local'.conn == snd (DH.result x.conn v) /\
      (match x.pc with | Client (CK.Tick fuel) -> q.local'.pc ==
         Client (if Some? v then CK.Drain fuel else CK.Stop CDS.DriverWorkflowStepFailed) | _ -> False))}) =
  let Client (CK.Tick fuel) = x.pc in
  let v = DH.shared f x.conn in let s = DH.step x.conn v h network in
  DH.generates f x.conn h network fuel;
  let pc = Client (if Some? v then CK.Drain fuel else CK.Stop CDS.DriverWorkflowStepFailed) in
  let q:N.quantum CS.connection_state N.Client available cap = {
    local'=s.after;consumed=0;emitted=B.empty;draws=[];attempts=[];milestones=[];outcome=status pc} in
  introduce exists (a:CH.step). CH.valid a /\ CJ.exact a.before /\ CJ.exact a.after /\
    a.before == x.conn /\ a.after == q.local' /\ CQ.new_milestones a == q.milestones with s and ();
  pack q pc x.ahead x.physical

let client_install (x:local{synchronized x /\ Reach.connection_state_consistent x.conn /\
    (match x.pc with | Client (CK.Tick _) -> True | _ -> False)})
  (e:CS.traffic_epoch) (d:CS.traffic_direction) (h:RT.trace)
  (network:B.bytes{TLS13.Impl.Client.local_action_enabled x.conn (B.length network) 0 (Install.kind e d)})
  (available cap:nat)
  : GTot (q:N.quantum local N.Client available cap{Client.action x.conn (P.quantum project q) /\
    q.local'.conn == CM.installed_traffic_keys_state x.conn (Install.install x.conn e d (B.length network)) /\
    synchronized q.local' /\ Reach.connection_state_consistent q.local'.conn /\
    q.local'.ahead == x.ahead /\ q.local'.physical == x.physical /\ q.consumed == 0 /\ q.emitted == B.empty /\
    q.draws == [] /\ q.attempts == [] /\ q.milestones == [] /\ q.outcome == N.Running /\
    (match x.pc with | Client (CK.Tick fuel) -> q.local'.pc == Client (CK.Drain fuel) | _ -> False)}) =
  let Client (CK.Tick fuel) = x.pc in let s = Install.step x.conn e d h network in
  Install.generates x.conn e d h network fuel;
  let q:N.quantum CS.connection_state N.Client available cap = {
    local'=s.after;consumed=0;emitted=B.empty;draws=[];attempts=[];milestones=[];outcome=N.Running} in
  introduce exists (a:CH.step). CH.valid a /\ CJ.exact a.before /\ CJ.exact a.after /\
    a.before == x.conn /\ a.after == q.local' /\ CQ.new_milestones a == q.milestones with s and ();
  pack q (Client (CK.Drain fuel)) x.ahead x.physical

let client_finished (x:local{synchronized x /\ Reach.connection_state_consistent x.conn /\
    (match x.pc with | Client (CK.Tick _) -> True | _ -> False)})
  (h:RT.trace) (network:B.bytes{TLS13.Impl.Client.local_action_enabled x.conn (B.length network) 0 CT.LocalVerifyFinished})
  (available cap:nat)
  : GTot (q:N.quantum local N.Client available cap{Client.action x.conn (P.quantum project q) /\
    Reach.connection_state_consistent q.local'.conn /\ synchronized q.local' /\
    q.local'.ahead == x.ahead /\ q.local'.physical == x.physical /\ q.consumed == 0 /\
    q.emitted == B.empty /\ q.attempts == [] /\ q.draws == [] /\ q.outcome == status q.local'.pc /\
    (let code,next = TLS13.Impl.Handle.Local.server_finished_result x.conn in
     q.local'.conn == next /\ (q.outcome == N.Running <==> code == CT.StepOk) /\
     (match CJ.journal x.conn with
      | Some (_,None) ->
        (if code = CT.StepOk then
           let hs = next.cs_model.model_handshake in
           Some? hs.hs_keys.ks_master_secret /\
           q.milestones == [Atlas.KeySchedule.ActiveClientMilestone.milestone hs]
         else q.milestones == [])
      | _ -> q.milestones == []))}) =
  let Client (CK.Tick fuel) = x.pc in
  let s = FinishedStep.step x.conn h network in
  FinishedStep.generates x.conn h network fuel;
  FinishedStep.receipt x.conn h network;
  let pc = Some?.v (CK.advance (CK.Tick fuel) s) in
  let q:N.quantum CS.connection_state N.Client available cap = {
    local'=s.after; consumed=0; emitted=B.empty; attempts=[]; draws=[];
    outcome=CK.public_status pc; milestones=CQ.new_milestones s} in
  introduce exists (a:CH.step). CH.valid a /\ CJ.exact a.before /\ CJ.exact a.after /\
    a.before == x.conn /\ a.after == q.local' /\ CQ.new_milestones a == q.milestones with s and ();
  pack q (Client pc) x.ahead x.physical

let client_hello (x:local{synchronized x /\ Reach.connection_state_consistent x.conn /\
    (match x.pc with | Client (CK.Tick _) -> True | _ -> False)})
  (h:RT.trace) (network:SZ.t{TLS13.Impl.Client.local_action_enabled x.conn (SZ.v network) 0 CT.LocalSendClientHello})
  (available cap:nat)
  : GTot (q:N.quantum local N.Client available cap{Client.action x.conn (P.quantum project q) /\
    Reach.connection_state_consistent q.local'.conn /\ synchronized q.local' /\
    q.local'.ahead == x.ahead /\ q.local'.physical == x.physical /\ q.consumed == 0 /\
    q.draws == [] /\ q.attempts == [] /\ q.milestones == [] /\ q.outcome == status q.local'.pc /\
    (let _,wire,ok = Write.state_wire x.conn (SZ.v network) in q.emitted == B.take (min cap (B.length wire)) wire /\
      (q.outcome == N.Running <==> ok /\ B.length wire <= cap)) /\
    (match x.pc with | Client (CK.Tick fuel) -> q == retain x (Write.issue x.conn (SZ.v network) fuel available cap) | _ -> False)}) =
  let Client (CK.Tick fuel) = x.pc in
  HelloStep.generates x.conn h network cap available fuel;
  let s = HelloStep.step x.conn h network cap in let pc,q = Write.issue x.conn (SZ.v network) fuel available cap in
  let _,wire,ok = Write.state_wire x.conn (SZ.v network) in
  (if ok && B.length wire <= cap then assert (pc == CK.Drain fuel)
   else assert (pc == CK.Stop CDS.DriverWorkflowStepFailed));
  introduce exists (a:CH.step). CH.valid a /\ CJ.exact a.before /\ CJ.exact a.after /\
    a.before == x.conn /\ a.after == q.local' /\ CQ.new_milestones a == q.milestones with s and ();
  pack q (Client pc) x.ahead x.physical

let client_finished_write (x:local{synchronized x /\ Reach.connection_state_consistent x.conn /\
    (match x.pc with | Client (CK.Tick _) -> True | _ -> False)})
  (h:RT.trace) (network:SZ.t{TLS13.Impl.Client.local_action_enabled x.conn (SZ.v network) 0 CT.LocalSendClientFinished})
  (available cap:nat)
  : GTot (q:N.quantum local N.Client available cap{Client.action x.conn (P.quantum project q) /\
    Reach.connection_state_consistent q.local'.conn /\ synchronized q.local' /\
    q.local'.ahead == x.ahead /\ q.local'.physical == x.physical /\ q.consumed == 0 /\
    q.draws == [] /\ q.attempts == [] /\ q.milestones == [] /\ q.outcome == status q.local'.pc /\
    (let next,raw,code = FinWrite.output x.conn (SZ.v network) in
     q.local'.conn == next /\ q.emitted == B.take (min cap (B.length raw)) raw /\
     (match x.pc with | Client (CK.Tick fuel) -> q.local'.pc == Client
       (if code = CT.StepOk && B.length raw <= cap then CK.Drain fuel else CK.Stop CDS.DriverWorkflowStepFailed)
       | _ -> False))}) =
  let Client (CK.Tick fuel) = x.pc in
  FinWrite.generates x.conn h network cap fuel;
  let s = FinWrite.step x.conn h network cap in let next,raw,code = FinWrite.output x.conn (SZ.v network) in
  let pc = Client (if code = CT.StepOk && B.length raw <= cap then CK.Drain fuel else CK.Stop CDS.DriverWorkflowStepFailed) in
  let q:N.quantum CS.connection_state N.Client available cap = {
    local'=next; consumed=0; emitted=B.take (min cap (B.length raw)) raw; attempts=[]; draws=[]; milestones=[]; outcome=status pc} in
  introduce exists (a:CH.step). CH.valid a /\ CJ.exact a.before /\ CJ.exact a.after /\
    a.before == x.conn /\ a.after == q.local' /\ CQ.new_milestones a == q.milestones with s and ();
  pack q pc x.ahead x.physical

private let started (st:CS.connection_state{ST.server_end_to_end_invariant st /\ CM.can_start_server st})
  : Lemma (let mid = CM.started_server_state st in ST.server_end_to_end_invariant mid /\
    mid.cs_wire_log.raw_received == st.cs_wire_log.raw_received) =
  let mid = CM.started_server_state st in
  let d = {CS.delta_event=CS.ConnLocalEvent CS.LocalStartServer;delta_raw_sent=B.empty;delta_raw_received=B.empty} in
  CM.lemma_started_server_state_evolves st;
  FStar.Seq.lemma_eq_elim B.empty FStar.Seq.empty;
  FStar.Seq.append_empty_r st.cs_wire_log.raw_received;
  assert (mid.cs_wire_log.raw_received == B.append st.cs_wire_log.raw_received B.empty);
  CSL.lemma_legal_connection_delta_full_log_consistent_for_role CS.ServerEndpoint st d mid;
  CSL.lemma_legal_connection_delta_raw_event_replay_consistent st d mid;
  CSL.lemma_connection_state_protected_raw_segmented_replay mid;
  CSL.lemma_legal_connection_delta_sent_seal_replay_consistent st d mid;
  CSL.lemma_legal_connection_delta_received_decode_replay_consistent st d mid

let server_start (x:local{synchronized x /\ ST.server_end_to_end_invariant x.conn /\ CM.can_start_server x.conn /\
    x.conn.cs_model.model_record.record_read == Epoch.initial_direction_state /\
    (match x.pc with | Server (SK.Tick n) -> n > 0 | _ -> False)}) (available cap:nat)
  : GTot (q:N.quantum local N.Server available cap{q.local'.conn == CM.started_server_state x.conn /\
    ST.server_end_to_end_invariant q.local'.conn /\ SR.read_phase q.local'.conn /\ not (Sch.local_available q.local'.conn) /\
    synchronized q.local' /\ q.local'.physical == x.physical /\ q.local'.ahead == x.ahead /\
    q.draws == [] /\ q.attempts == [] /\ q.milestones == [] /\ q.consumed == 0 /\ q.emitted == B.empty /\
    q.outcome == status q.local'.pc /\ (match x.pc with | Server (SK.Tick fuel) ->
      q.local'.pc == Server (SK.boundary (fuel-1) q.local'.conn) | _ -> False) /\
    (forall (src:Auth.source). x.conn.cs_model.model_config == src.cfg ==> Source.acts src x.conn (P.quantum project q))}) =
  let Server (SK.Tick fuel) = x.pc in let pc,q = ServerStart.issue x.conn fuel available cap in
  assert (q.local' == CM.started_server_state x.conn);
  started x.conn;
  assert (q.local'.cs_wire_log.raw_received == x.conn.cs_wire_log.raw_received);
  assert (x.physical == B.append q.local'.cs_wire_log.raw_received x.ahead);
  introduce forall (src:Auth.source). x.conn.cs_model.model_config == src.cfg ==> Source.acts src x.conn q
    with introduce _ ==> _ with (ServerStart.generates src x.conn fuel available cap);
  pack q (Server pc) x.ahead x.physical

let retain_server (x:local{Server? x.pc}) (#av #cap:nat)
  (p:SK.cursor & N.quantum CS.connection_state N.Server av cap)
  : q:N.quantum local N.Server av cap{P.quantum project q == snd p /\ q.local'.pc == Server (fst p) /\
    q.local'.ahead == x.ahead /\ q.local'.physical == x.physical} =
  let pc,q = p in pack q (Server pc) x.ahead x.physical

let server_install (x:local{synchronized x /\ ServerInstall.enabled x.conn /\
    (match x.pc with | Server (SK.Tick n) -> n > 0 | _ -> False)}) (available cap:nat)
  : GTot (q:N.quantum local N.Server available cap{ST.server_end_to_end_invariant q.local'.conn /\
    synchronized q.local' /\ q.local'.ahead == x.ahead /\ q.local'.physical == x.physical /\
    q.consumed == 0 /\ q.emitted == B.empty /\ q.attempts == [] /\ q.draws == [] /\ q.milestones == [] /\
    q.local'.conn == (ServerInstall.step x.conn).after /\ q.outcome == status q.local'.pc /\
    (match x.pc with | Server (SK.Tick n) -> q.local'.pc == Server (SK.boundary (n-1) q.local'.conn) | _ -> False) /\
    (forall (src:Auth.source). x.conn.cs_model.model_config == src.cfg ==> Source.acts src x.conn (P.quantum project q))}) =
  let Server (SK.Tick n) = x.pc in let out = ServerInstall.issue x.conn n available cap in
  introduce forall (src:Auth.source). x.conn.cs_model.model_config == src.cfg ==> Source.acts src x.conn (snd out)
    with introduce _ ==> _ with (ServerInstall.action src x.conn n available cap);
  retain_server x out

let server_flight_write (src:Auth.source) (p:Atlas.KeySchedule.ActiveFlightWrite.phase)
  (x:local{synchronized x /\ FlightStep.enabled p x.conn /\ x.conn.cs_model.model_config == src.cfg /\
    (match x.pc with | Server (SK.Tick n) -> n > 0 | _ -> False)}) (available cap:nat)
  : GTot (q:N.quantum local N.Server available cap{let raw = FlightStep.wire p x.conn in
    Source.acts src x.conn (P.quantum project q) /\ synchronized q.local' /\
    q.local'.ahead == x.ahead /\ q.local'.physical == x.physical /\
    q.local'.conn == FlightStep.after p x.conn /\ ST.server_end_to_end_invariant q.local'.conn /\
    q.consumed == 0 /\ q.attempts == [] /\ q.draws == [] /\ q.milestones == [] /\
    q.emitted == B.take (min cap (B.length raw)) raw /\ q.outcome == status q.local'.pc /\
    (match x.pc with | Server (SK.Tick fuel) -> q.local'.pc ==
      Server (if cap >= B.length raw then SK.boundary (fuel-1) q.local'.conn
        else SK.Stop TLS13.Impl.Server.Driver.BufferedWorkflow.HandshakeTransportFailed) | _ -> False)}) =
  let Server (SK.Tick n) = x.pc in
  FlightStep.generates p x.conn cap src.cred.identity src.cred.scalar;
  FlightStep.action src p x.conn n available cap;
  retain_server x (FlightStep.issue p x.conn n available cap)

let server_finished_write (src:Auth.source)
  (x:local{synchronized x /\ SF.enabled x.conn /\ x.conn.cs_model.model_config == src.cfg /\
    (match x.pc with | Server (SK.Tick n) -> n > 0 | _ -> False)}) (available cap:nat)
  : GTot (q:N.quantum local N.Server available cap{Source.acts src x.conn (P.quantum project q) /\
    synchronized q.local' /\ q.local'.ahead == x.ahead /\ q.local'.physical == x.physical /\
    q.local'.conn == (SF.step x.conn cap).after /\ ST.server_end_to_end_invariant q.local'.conn /\
    q.consumed == 0 /\ q.attempts == [] /\ q.draws == [] /\ q.emitted == B.take (min cap 58) (SF.wire x.conn) /\
    q.milestones == Atlas.KeySchedule.ActiveFinishedLedger.events [SF.entry src.cred.verification_point x.conn] /\
    q.outcome == status q.local'.pc /\ (match x.pc with | Server (SK.Tick fuel) ->
      q.local'.pc == Server (if cap >= 58 then SK.boundary (fuel-1) q.local'.conn
        else SK.Stop TLS13.Impl.Server.Driver.BufferedWorkflow.HandshakeTransportFailed) | _ -> False)}) =
  let Server (SK.Tick n) = x.pc in
  SF.generates x.conn cap src.cred.identity src.cred.scalar;
  SF.action src x.conn n available cap;
  retain_server x (SF.issue src.cred.verification_point x.conn n available cap)

let server_refresh_stop (x:local{synchronized x /\ x.conn.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\
    (match x.pc with | Server (SK.Tick n) -> n > 0 | _ -> False)})
  (sample:RefreshStop.draw{Some? (RefreshStop.reason x.conn sample)}) (available cap:nat)
  : GTot (q:N.quantum local N.Server available cap{q.local'.conn == x.conn /\
    q.local'.pc == Server (Atlas.KeySchedule.ActiveServerHelloWrite.stopped (Some?.v (RefreshStop.reason x.conn sample))) /\
    q.local'.ahead == x.ahead /\ q.local'.physical == x.physical /\ q.outcome == N.Failure /\
    q.consumed == 0 /\ q.emitted == B.empty /\ q.attempts == [] /\ q.milestones == [] /\ q.draws == [(128,Some? sample)] /\
    (forall (src:Auth.source). x.conn.cs_model.model_config == src.cfg ==> Source.acts src x.conn (P.quantum project q))}) =
  let Server (SK.Tick n) = x.pc in let out = RefreshStop.issue x.conn sample n available cap in
  introduce forall (src:Auth.source). x.conn.cs_model.model_config == src.cfg ==> Source.acts src x.conn (snd out)
    with introduce _ ==> _ with (RefreshStop.action src x.conn sample n available cap);
  retain_server x out

let server_classical_refresh (src:Auth.source)
  (x:local{synchronized x /\ Selection.entry x.conn src.cred.identity /\ x.conn.cs_model.model_config == src.cfg /\
    (match x.pc with | Server (SK.Tick n) -> n > 0 | _ -> False)})
  (sample:RefreshStop.draw) (available cap:nat)
  : GTot (q:N.quantum local N.Server available cap{synchronized q.local' /\ q.local'.ahead == x.ahead /\
    q.local'.physical == x.physical /\ ST.server_end_to_end_invariant q.local'.conn /\
    q.local'.conn.cs_model.model_config == src.cfg /\ Source.acts src x.conn (P.quantum project q) /\
    q.consumed == 0 /\ q.attempts == [] /\ q.milestones == [] /\ q.draws == [(128,Some? sample)] /\
    q.outcome == status q.local'.pc /\
    (match x.pc,q.local'.pc with | Server (SK.Tick n), Server pc ->
      Atlas.KeySchedule.ActiveServerHelloWrite.refresh x.conn sample n available cap == Some (pc,P.quantum project q)
    | _ -> False)}) =
  let Server (SK.Tick n) = x.pc in
  retain_server x (Selection.issue src x.conn sample n available cap)

(* ---- The client startup of either build ([ActiveClientStartOffer]). ---- *)

module StartOffer = Atlas.KeySchedule.ActiveClientStartOffer
module StartupOffer = Atlas.KeySchedule.ActiveClientStartStepOffer

let offer_client_start (x:local{(match x.pc with | Client (CK.Tick _) -> True | _ -> False) /\ synchronized x /\
    Reach.connection_state_consistent x.conn /\ Queries.client_start_ready x.conn})
  (policy:RNG.failure_policy) (pub:N.rng_history) (f:X.functions) (p:Hello.p256_public_function) (available cap:nat)
  : d:N.law (N.quantum local N.Client available cap){match x.pc with
      | Client (CK.Tick fuel) -> d == D.map #(CK.cursor & N.quantum CS.connection_state N.Client available cap)
          #(N.quantum local N.Client available cap) (retain x #available #cap) (StartOffer.run policy pub f p x.conn fuel available cap)
      | _ -> False} =
  let Client (CK.Tick fuel) = x.pc in
  let d = StartOffer.run policy pub f p x.conn fuel available cap in
  map (retain x) d

let offer_client_start_classical (x:local{(match x.pc with | Client (CK.Tick _) -> True | _ -> False) /\ synchronized x /\
    Reach.connection_state_consistent x.conn /\ Queries.client_start_ready x.conn /\ not TLS13.KEX.client_offers_hybrid})
  (policy:RNG.failure_policy) (pub:N.rng_history) (f:X.functions) (p:Hello.p256_public_function) (available cap:nat)
  : Lemma (offer_client_start x policy pub f p available cap == client_start x policy pub f p available cap) =
  let Client (CK.Tick fuel) = x.pc in
  StartOffer.run_classical policy pub f p x.conn fuel available cap

let offer_start_law (x:local{(match x.pc with | Client (CK.Tick _) -> True | _ -> False) /\ synchronized x /\
    Reach.connection_state_consistent x.conn /\ Queries.client_start_ready x.conn})
  (policy:RNG.failure_policy) (h:RT.trace) (f:X.functions{X.realizes f}) (p:Hello.p256_public_function{Hello.realizes_p256 p})
  (network:B.bytes) (available cap:nat)
  : Lemma (D.supported (offer_client_start x policy (RT.public_history h) f p available cap) (startup_action x h)) =
  let Client (CK.Tick fuel) = x.pc in
  let d = StartOffer.run policy (RT.public_history h) f p x.conn fuel available cap in
  assert (offer_client_start x policy (RT.public_history h) f p available cap == D.map (retain x) d);
  StartupOffer.sampled policy f p x.conn h network fuel available cap;
  let one (out:CK.cursor & N.quantum CS.connection_state N.Client available cap)
    : Lemma (StartupOffer.witnessed x.conn h fuel out ==> startup_action x h (retain x out)) =
    if StartupOffer.witnessed x.conn h fuel out then (
      assert (Startup.witnessed x.conn h fuel out) by (FStar.Tactics.norm [delta_only [`%Startup.witnessed; `%StartupOffer.witnessed]]; FStar.Tactics.smt ());
      retain_start fuel x h #available #cap out) in
  FStar.Classical.forall_intro one;
  D.supported_mono d (StartupOffer.witnessed x.conn h fuel) (fun out -> startup_action x h (retain x out));
  D.supported_map d (retain x) (startup_action x h)
