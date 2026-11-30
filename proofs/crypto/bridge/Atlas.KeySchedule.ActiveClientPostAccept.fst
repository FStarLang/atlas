module Atlas.KeySchedule.ActiveClientPostAccept

// The client's drives after it verifies the server Finished, through the
// classical endpoint kernel: installing its application write secret, the
// quiet local drains, and sending its own Finished. Each is a deterministic
// native quantum selected by a public condition on the client state, for
// every input, so a controller can predict it at cost 0.

module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module U = Atlas.KeySchedule.ActiveCredentialUnion
module OC = Atlas.KeySchedule.ActivePairOfferCoupling
module A = Atlas.KeySchedule.ActiveAliases
module Startup = Atlas.KeySchedule.ActiveEndpointStartup
module Setup = Atlas.KeySchedule.ActiveClientSetupLaw
module Derive = Atlas.KeySchedule.ActiveClientDerivationLaw
module Install = Atlas.KeySchedule.ActiveClientInstallLaw
module Chain = Atlas.KeySchedule.ActiveClientValidationLaw
module Sig = Atlas.KeySchedule.ActiveClientSignatureLaw
module Accept = Atlas.KeySchedule.ActiveClientAcceptanceLaw
module PD = Atlas.KeySchedule.ActiveClientProtectedDrain
module Direct = Atlas.KeySchedule.ActiveProtectedRecordStep
module CFin = Atlas.KeySchedule.ActiveClientFinishedLaw
module OL = Atlas.KeySchedule.ActiveClientOfferLaw
module Peer = Atlas.KeySchedule.ActiveClientPeerLaw
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveClientClock
module CS = TLS13.Spec.StateMachine
module Repr = TLS13.Impl.ConnectionState.Repr
module B = TLS13.Bytes
module SZ = FStar.SizeT
module C = TLS13.Crypto.Spec
module WS = Atlas.KeySchedule.ActiveClientWriterStable
module Tab = Atlas.KeySchedule.ActiveInstallLaw
module Bounds = TLS13.Impl.ConnectionState.Bounds
module RS = Atlas.KeySchedule.ActiveAppReadSim
module RW = Atlas.KeySchedule.ActiveAppReadWait
module J = Atlas.KeySchedule.ActivePairJointState
module V = Atlas.KeySchedule.ActivePairReaderState
module View = Atlas.KeySchedule.ActivePairReceiveState
module G = Atlas.KeySchedule.ActiveFragment
module Limit = Atlas.KeySchedule.ActiveTranscriptBounds
module Cert = Atlas.KeySchedule.ClientCertificate
module Lem = TLS13.ConnectionState.Lemmas
module D = SSProve.Distribution
module TCore = TLS.Core
module TOut = TLS.OutputFunctionality
module FOn = Atlas.KeySchedule.ActiveFinishedOnline
module Residue = Atlas.KeySchedule.ActiveClientResidueLaw

// A Tick of a client past the server Finished check selects none of the
// handshake layers before Install.
private let past_setup (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:EP.parameters pub time n)
  (ep:E.local{(match ep.pc with | E.Client (K.Tick _) -> True | _ -> False) /\
    ep.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\
    ep.conn.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified}) :
  Lemma (let p = f.EP.profiles ep.conn.cs_model.model_config.config_server_name in
    not (Startup.select ep) /\ not (OL.quiet_drain ep) /\ not (OL.idle (SZ.v p.OC.network) ep) /\
    not (OL.selected p.OC.cfg (SZ.v p.OC.network) ep) /\ not (Peer.selected ep) /\ not (Derive.selected ep)) = ()

let install_drive (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid})
  (ep:E.local{(match ep.pc with | E.Client (K.Tick _) -> True | _ -> False) /\
    ep.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\
    ep.conn.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified})
  (e:CS.traffic_epoch) (d:CS.traffic_direction{Install.selection n ep == Some (e,d)})
  (rng:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma ((EP.kernel s bs f fuel tail ()).drive N.Client ep rng input cap work ==
    D.Return #(N.quantum E.local N.Client (B.length input) cap) (Install.issue f.EP.protected.Atlas.KeySchedule.ActiveServerFlightLaw.installs ep e d (B.length input) cap)) =
  past_setup f ep; EP.client s bs f fuel tail () ep rng input cap work

let quiet_drive (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (ep:E.local{OL.quiet_drain ep})
  (rng:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma ((EP.kernel s bs f fuel tail ()).drive N.Client ep rng input cap work ==
    D.Return #(N.quantum E.local N.Client (B.length input) cap) (OL.drained ep (B.length input) cap)) =
  assert (not (Startup.select ep)); EP.client s bs f fuel tail () ep rng input cap work

#push-options "--z3rlimit 60"
let send_drive (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (ep:E.local{CFin.selected n ep})
  (rng:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma ((EP.kernel s bs f fuel tail ()).drive N.Client ep rng input cap work ==
    D.Return #(N.quantum E.local N.Client (B.length input) cap) (CFin.issue f.EP.client_finished ep (B.length input) cap)) =
  let name = ep.conn.cs_model.model_config.config_server_name in
  past_setup f ep; EP.client s bs f fuel tail () ep rng input cap work;
  assert (None? (Install.selection n ep) /\ not (Sig.selected f.EP.signature ep) /\ not (Accept.selected n f.EP.leaf_bound ep));
  if B.length name <= f.EP.names then assert (not (Chain.selected (Repr.configured_connection_config name pub.N.trust_anchors time) ep));
  assert (not (PD.enabled n f.EP.leaf_bound ep) /\ not (Direct.waiting f.EP.read_budget ep) /\
    not (Direct.select n f.EP.leaf_bound f.EP.read_budget ep))

// A drain with plaintext left after the server Finished, and a Tick whose
// client Finished cannot be sent, reach the residue law.
let parked_drive (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (ep:E.local{Residue.parked ep})
  (rng:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma ((EP.kernel s bs f fuel tail ()).drive N.Client ep rng input cap work ==
    D.Return #(N.quantum E.local N.Client (B.length input) cap) (Residue.parked_drain ep (B.length input) cap)) =
  let name = ep.conn.cs_model.model_config.config_server_name in
  let p = f.EP.profiles name in
  assert (not (Startup.select ep) /\ not (OL.quiet_drain ep) /\ not (OL.idle (SZ.v p.OC.network) ep) /\
    not (OL.selected p.OC.cfg (SZ.v p.OC.network) ep) /\ not (Peer.selected ep) /\ not (Derive.selected ep));
  EP.client s bs f fuel tail () ep rng input cap work;
  assert (None? (Install.selection n ep) /\ not (Sig.selected f.EP.signature ep) /\ not (Accept.selected n f.EP.leaf_bound ep));
  if B.length name <= f.EP.names then assert (not (Chain.selected (Repr.configured_connection_config name pub.N.trust_anchors time) ep));
  assert (not (PD.enabled n f.EP.leaf_bound ep) /\ not (Direct.waiting f.EP.read_budget ep) /\
    not (Direct.select n f.EP.leaf_bound f.EP.read_budget ep) /\ not (CFin.selected n ep))

let stall_drive (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (ep:E.local{Residue.stalled ep})
  (rng:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma ((EP.kernel s bs f fuel tail ()).drive N.Client ep rng input cap work ==
    D.Return #(N.quantum E.local N.Client (B.length input) cap) (Residue.stall ep (B.length input) cap)) =
  let name = ep.conn.cs_model.model_config.config_server_name in
  past_setup f ep; EP.client s bs f fuel tail () ep rng input cap work;
  assert (None? (Install.selection n ep) /\ not (Sig.selected f.EP.signature ep) /\ not (Accept.selected n f.EP.leaf_bound ep));
  if B.length name <= f.EP.names then assert (not (Chain.selected (Repr.configured_connection_config name pub.N.trust_anchors time) ep));
  assert (not (PD.enabled n f.EP.leaf_bound ep) /\ not (Direct.waiting f.EP.read_budget ep) /\
    not (Direct.select n f.EP.leaf_bound f.EP.read_budget ep));
  assert_norm (pow2 64 == 18446744073709551616);
  assert (not (CFin.selected n ep)); assert (not (Residue.parked ep))
#pop-options


// The post-accept phase machine. Every quantity a phase's reply depends on is
// public (the tick budget, the transcript of the verified view, and whether
// the client Finished fits: nothing is buffered after the server Finished and
// the transcript has room), except the client Finished record, which depends
// on the client handshake traffic secret and the negotiated AEAD. Without
// room, the drain and send drives are the public residue law.
type phase = | Installing | Draining | Sending | Closing
noeq type post = {phase:phase; ticks:pos; transcript:B.bytes; room:bool}

let fits (ep:E.local) : prop =
  let h = ep.conn.cs_model.model_handshake in let b = h.hs_buffers in
  B.length b.hb_encrypted_server_handshake_bytes == 0 /\ b.hb_encrypted_server_handshake_parsed == 0 /\
  B.length h.hs_transcript + 36 <= Bounds.max_transcript_len

let common (n:nat) (alg:C.aead_alg) (kc:C.secret) (ps:post) (ep:E.local) : prop =
  let m = ep.conn.cs_model in let h = m.model_handshake in
  h.hs_transcript == ps.transcript /\ B.length ps.transcript <= n /\
  (ps.room <==> fits ep) /\
  m.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\ None? h.hs_client_finished /\
  Some? h.hs_keys.ks_server_application_traffic /\
  (match h.hs_keys.ks_master_secret with | Some s -> B.length s == 32 | None -> False) /\
  h.hs_keys.ks_client_handshake_traffic == Some (CS.traffic_key_material_for_secret alg kc) /\
  m.model_record.record_write.alg == alg /\ WS.writer m

let held (n:nat) (alg:C.aead_alg) (kc:C.secret) (ps:post) (ep:E.local) : prop =
  let m = ep.conn.cs_model in let b = m.model_handshake.hs_buffers in
  (match ps.phase with
   | Closing -> B.length b.hb_encrypted_server_handshake_bytes == 0 /\ b.hb_encrypted_server_handshake_parsed == 0 /\
     ep.pc == E.Client (K.Drain ps.ticks) /\ m.model_control == CS.ControlApplicationData
   | Installing -> common n alg kc ps ep /\ ep.pc == E.Client (K.Tick ps.ticks) /\
     None? m.model_handshake.hs_keys.ks_client_application_traffic
   | Draining -> common n alg kc ps ep /\ ep.pc == E.Client (K.Drain ps.ticks) /\
     Some? m.model_handshake.hs_keys.ks_client_application_traffic
   | Sending -> common n alg kc ps ep /\ ep.pc == E.Client (K.Tick ps.ticks) /\
     Some? m.model_handshake.hs_keys.ks_client_application_traffic)

let wire (#n:nat) (cf:CFin.functions n) (alg:C.aead_alg) (kc:C.secret) (t:B.bytes{B.length t <= n}) : B.bytes =
  let _,_,w = cf alg kc t in w

// The predicted reply (output, status) and the next phase.
let step (#n:nat) (cf:CFin.functions n) (alg:C.aead_alg) (kc:C.secret) (ps:post) (cap:nat) :
  option (B.bytes & N.status & post) =
  match ps.phase with
  | Installing -> Some (B.empty,N.Running,{ps with phase=Draining})
  | Draining -> if ps.ticks = 1 then Some (B.empty,N.Failure,ps)
    else Some (B.empty,N.Running,{ps with phase=Sending;ticks=ps.ticks-1})
  | Sending -> if not ps.room then Some (B.empty,N.Failure,ps) else if B.length ps.transcript <= n then
      (let w = wire cf alg kc ps.transcript in
       if B.length w <= cap then Some (w,N.Running,{ps with phase=Closing}) else Some (B.take cap w,N.Failure,ps))
    else None
  | Closing -> if ps.ticks = 1 then Some (B.empty,N.Failure,ps) else Some (B.empty,N.Success,ps)

let exact_post (#av #cap:nat) (n:nat) (alg:C.aead_alg) (kc:C.secret) (out:B.bytes) (status:N.status) (ps':post)
  (x:N.quantum E.local N.Client av cap) : prop =
  x.emitted == out /\ x.consumed == 0 /\ x.draws == [] /\ x.attempts == [] /\ x.milestones == [] /\
  x.outcome == status /\ (status == N.Running ==> held n alg kc ps' x.local')

#push-options "--z3rlimit 80 --fuel 1 --ifuel 1"
private let install_phase (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (alg:C.aead_alg) (kc:C.secret) (ps:post{ps.phase == Installing})
  (ep:E.local{held n alg kc ps ep /\ ep.conn.cs_model.model_config.config_role == CS.ClientEndpoint}) (rng:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (exists (x:N.quantum E.local N.Client (B.length input) cap).
    (EP.kernel s bs f fuel tail ()).drive N.Client ep rng input cap work == D.Return x /\
    exact_post n alg kc B.empty N.Running ({ps with phase=Draining}) x) =
  assert (Install.selection n ep == Some (CS.TrafficApplication,CS.TrafficWrite));
  install_drive s bs f fuel tail () ep CS.TrafficApplication CS.TrafficWrite rng input cap work;
  let x = Install.issue f.EP.protected.Atlas.KeySchedule.ActiveServerFlightLaw.installs ep CS.TrafficApplication CS.TrafficWrite (B.length input) cap in
  assert (held n alg kc ({ps with phase=Draining}) x.local')

private let drain_phase (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (alg:C.aead_alg) (kc:C.secret)
  (ps:post{ps.phase == Draining \/ ps.phase == Closing})
  (ep:E.local{held n alg kc ps ep /\ ep.conn.cs_model.model_config.config_role == CS.ClientEndpoint}) (rng:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (match step f.EP.client_finished alg kc ps cap with | None -> False | Some (out,status,ps') ->
    exists (x:N.quantum E.local N.Client (B.length input) cap).
    (EP.kernel s bs f fuel tail ()).drive N.Client ep rng input cap work == D.Return x /\
    exact_post n alg kc out status ps' x) =
  let Some (out,status,ps') = step f.EP.client_finished alg kc ps cap in
  if OL.quiet_drain ep then (
    quiet_drive s bs f fuel tail () ep rng input cap work;
    let x = OL.drained ep (B.length input) cap in
    assert (x.local'.conn == ep.conn);
    assert (exact_post n alg kc out status ps' x))
  else (
    assert (Residue.parked ep);
    parked_drive s bs f fuel tail () ep rng input cap work;
    let x = Residue.parked_drain ep (B.length input) cap in
    assert (x.local'.conn == ep.conn);
    assert (exact_post n alg kc out status ps' x))

private let send_phase (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (alg:C.aead_alg) (kc:C.secret) (ps:post{ps.phase == Sending})
  (ep:E.local{held n alg kc ps ep /\ ep.conn.cs_model.model_config.config_role == CS.ClientEndpoint}) (rng:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (match step f.EP.client_finished alg kc ps cap with | None -> False | Some (out,status,ps') ->
    exists (x:N.quantum E.local N.Client (B.length input) cap).
    (EP.kernel s bs f fuel tail ()).drive N.Client ep rng input cap work == D.Return x /\
    exact_post n alg kc out status ps' x) =
  let h = ep.conn.cs_model.model_handshake in
  if not ps.room then (
    assert (Residue.stalled ep);
    stall_drive s bs f fuel tail () ep rng input cap work;
    let x = Residue.stall ep (B.length input) cap in
    assert (exact_post n alg kc B.empty N.Failure ps x)) else (
  assert (B.length (CS.traffic_key_material_for_secret alg kc).CS.traffic_secret == 32);
  assert (CFin.selected n ep);
  send_drive s bs f fuel tail () ep rng input cap work;
  let x = CFin.issue f.EP.client_finished ep (B.length input) cap in
  let Some (out,status,ps') = step f.EP.client_finished alg kc ps cap in
  let w = wire f.EP.client_finished alg kc ps.transcript in
  assert (x.emitted == B.take (min cap (B.length w)) w);
  assert (exact_post n alg kc out status ps' x))
#pop-options

// Every post-accept drive is the predicted deterministic quantum, for every
// attacker input.
let exact (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (alg:C.aead_alg) (kc:C.secret) (ps:post)
  (ep:E.local{held n alg kc ps ep /\ ep.conn.cs_model.model_config.config_role == CS.ClientEndpoint}) (rng:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (match step f.EP.client_finished alg kc ps cap with | None -> False | Some (out,status,ps') ->
    exists (x:N.quantum E.local N.Client (B.length input) cap).
    (EP.kernel s bs f fuel tail ()).drive N.Client ep rng input cap work == D.Return x /\
    exact_post n alg kc out status ps' x) =
  match ps.phase with
  | Installing -> install_phase s bs f fuel tail () alg kc ps ep rng input cap work
  | Draining | Closing -> drain_phase s bs f fuel tail () alg kc ps ep rng input cap work
  | Sending -> send_phase s bs f fuel tail () alg kc ps ep rng input cap work


// The phase after a Running drive.
let next (ps:post) : post = match ps.phase with
  | Installing -> {ps with phase=Draining}
  | Draining -> {ps with phase=Sending;ticks=(if ps.ticks > 1 then ps.ticks-1 else 1)}
  | Sending | Closing -> {ps with phase=Closing}

let step_next (#n:nat) (cf:CFin.functions n) (alg:C.aead_alg) (kc:C.secret) (ps:post) (cap:nat) :
  Lemma (match step cf alg kc ps cap with | Some (_,status,ps') -> status == N.Running ==> ps' == next ps | None -> True) = ()

// Whether the verified view leaves room for the client Finished.
let room (v:View.projection) : bool =
  B.length v.View.buf.G.bytes = 0 && v.View.buf.G.parsed = 0 &&
  B.length v.View.transcript + 36 <= Bounds.max_transcript_len

// The public condition under which the accepting drain enters the phase
// machine: budget left for the install.
let accept_post (t:RS.tools) (p:OC.profile) (alg:C.aead_alg) (ks:C.secret) (rd:V.result) : option post =
  match RS.finish t p alg ks rd with | None -> None | Some (_,v) ->
  match rd.V.pc with
  | K.Drain ticks ->
    if ticks > 1 then Some ({phase=Installing;ticks=ticks-1;transcript=v.View.transcript;room=room v}) else None
  | _ -> None

let accept_finish (t:RS.tools) (p:OC.profile) (alg:C.aead_alg) (ks:C.secret) (rd:V.result) :
  Lemma (requires Some? (accept_post t p alg ks rd)) (ensures Some? (RS.finish t p alg ks rd)) = ()

#push-options "--z3rlimit 100"
let entry (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (s:U.provisioning count) (bs:list (A.binding s))
  (f:EP.parameters pub time Limit.limit{Cert.wire_bound <= f.EP.leaf_bound /\ None? f.EP.read_budget})
  (fuel:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (t:RS.tools) (g:J.reading) (rd:V.result)
  (ep:E.local{RS.held g rd ep /\ g.profile == f.EP.profiles ep.conn.cs_model.model_config.config_server_name /\
    WS.good ep.conn.cs_model})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (requires Some? (accept_post t g.profile g.alg g.ks rd))
    (ensures exists (x:N.quantum E.local N.Client (B.length input) cap).
      (EP.kernel s bs f fuel tail ()).drive N.Client ep h input cap work == D.Return x /\
      x.emitted == B.empty /\ x.consumed == 0 /\ x.draws == [] /\ x.attempts == [] /\ x.outcome == N.Running /\
      held Limit.limit g.alg g.kc (Some?.v (accept_post t g.profile g.alg g.ks rd)) x.local') =
  let st = ep.conn in let m = st.cs_model in
  Atlas.KeySchedule.ActiveClientUnfinished.unfinished st;
  RS.finished s bs f fuel tail () t g rd ep h input cap work;
  Lem.lemma_consistent_client_handshake_traffic_slot_shared_secret st;
  Lem.lemma_connection_state_consistent_shared_secret_supported_profile_key_schedule_lineage st;
  Lem.lemma_connection_state_consistent_record_keys_consistent_for_config_role st;
  assert (m.model_record.record_write.alg == g.alg);
  assert (match m.model_handshake.hs_keys.ks_master_secret with | Some s -> B.length s == 32 | None -> False);
  let Some (status,v) = RS.finish t g.profile g.alg g.ks rd in
  let Some ps = accept_post t g.profile g.alg g.ks rd in
  eliminate exists (x:N.quantum E.local N.Client (B.length input) cap).
      (EP.kernel s bs f fuel tail ()).drive N.Client ep h input cap work == D.Return x /\
      x.emitted == B.empty /\ x.draws == [] /\ x.attempts == [] /\ x.consumed == 0 /\ x.outcome == status /\
      x.milestones == [Accept.mark f.EP.protected.Atlas.KeySchedule.ActiveServerFlightLaw.installs f.EP.point m.model_handshake v.View.transcript] /\
      PD.finished_shape st x.local'.conn /\ View.view x.local'.conn == v /\
      x.local'.physical == ep.physical /\ x.local'.ahead == ep.ahead /\
      (match ep.pc with | E.Client (K.Drain t) -> x.local'.pc == E.Client (K.boundary (t-1) x.local'.conn) | _ -> False)
  with (
    let E.Client (K.Drain ticks) = ep.pc in
    assert (K.boundary (ticks-1) x.local'.conn == K.Tick (ticks-1));
    let m' = x.local'.conn.cs_model in let h' = m'.model_handshake in
    assert (ps.transcript == h'.hs_transcript);
    assert (B.length ps.transcript <= Limit.limit);
    assert (ps.room <==> fits x.local');
    assert (m'.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified);
    assert (None? h'.hs_client_finished);
    assert (Some? h'.hs_keys.ks_server_application_traffic);
    assert (match h'.hs_keys.ks_master_secret with | Some s -> B.length s == 32 | None -> False);
    assert (h'.hs_keys.ks_client_handshake_traffic == Some (CS.traffic_key_material_for_secret g.alg g.kc));
    assert (m'.model_record.record_write.alg == g.alg);
    assert (WS.writer m');
    assert (common Limit.limit g.alg g.kc ps x.local');
    assert (x.local'.pc == E.Client (K.Tick ps.ticks));
    assert (None? h'.hs_keys.ks_client_application_traffic);
    assert (held Limit.limit g.alg g.kc ps x.local');
    introduce exists (y:N.quantum E.local N.Client (B.length input) cap).
      (EP.kernel s bs f fuel tail ()).drive N.Client ep h input cap work == D.Return y /\
      y.emitted == B.empty /\ y.consumed == 0 /\ y.draws == [] /\ y.attempts == [] /\ y.outcome == N.Running /\
      held Limit.limit g.alg g.kc ps y.local'
    with x and ())
#pop-options

// The public condition under which the accepting network read enters the
// phase machine: the read returns Running at a tick.
let accept_net (t:RS.tools) (p:OC.profile) (alg:C.aead_alg) (ks:C.secret) (rd:V.result) (q:B.bytes) (offered:nat) :
  option (post & B.bytes) =
  match RW.finish t p alg ks rd q offered with None -> None | Some (status,_,post,q') ->
  match status,post.V.projection,post.V.pc with
  | N.Running,Some v,K.Tick ticks ->
    Some ({phase=Installing;ticks=ticks;transcript=v.View.transcript;room=room v},q')
  | _ -> None

let net_finish (t:RS.tools) (p:OC.profile) (alg:C.aead_alg) (ks:C.secret) (rd:V.result) (q:B.bytes) (offered:nat) :
  Lemma (requires Some? (accept_net t p alg ks rd q offered)) (ensures Some? (RW.finish t p alg ks rd q offered)) = ()

#push-options "--z3rlimit 100"
let net_entry (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (s:U.provisioning count) (bs:list (A.binding s))
  (f:EP.parameters pub time Limit.limit{Cert.wire_bound <= f.EP.leaf_bound /\ None? f.EP.read_budget})
  (fuel:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (t:RS.tools) (g:J.reading) (rd:V.result)
  (ep:E.local{RS.held g rd ep /\ g.profile == f.EP.profiles ep.conn.cs_model.model_config.config_server_name /\
    WS.good ep.conn.cs_model})
  (q:B.bytes) (offered:nat) (h:N.rng_history) (cap:nat) (work:pos) :
  Lemma (requires Some? (accept_net t g.profile g.alg g.ks rd q offered))
    (ensures (let Some (ps,q') = accept_net t g.profile g.alg g.ks rd q offered in
      exists (x:N.quantum E.local N.Client (B.length (RS.input q offered)) cap).
      (EP.kernel s bs f fuel tail ()).drive N.Client ep h (RS.input q offered) cap work == D.Return x /\
      x.emitted == B.empty /\ x.draws == [] /\ x.attempts == [] /\ x.outcome == N.Running /\
      x.consumed <= B.length q /\ B.drop x.consumed q == q' /\
      held Limit.limit g.alg g.kc ps x.local')) =
  let st = ep.conn in let m = st.cs_model in
  Atlas.KeySchedule.ActiveClientUnfinished.unfinished st;
  RW.finished s bs f fuel tail () t g rd ep q offered h cap work;
  Lem.lemma_consistent_client_handshake_traffic_slot_shared_secret st;
  Lem.lemma_connection_state_consistent_shared_secret_supported_profile_key_schedule_lineage st;
  Lem.lemma_connection_state_consistent_record_keys_consistent_for_config_role st;
  assert (m.model_record.record_write.alg == g.alg);
  assert (match m.model_handshake.hs_keys.ks_master_secret with | Some s -> B.length s == 32 | None -> False);
  let Some (status,through,post,q') = RW.finish t g.profile g.alg g.ks rd q offered in
  let Some (ps,_) = accept_net t g.profile g.alg g.ks rd q offered in
  let bs' = RS.input q offered in
  eliminate exists (x:N.quantum E.local N.Client (B.length bs') cap).
      (EP.kernel s bs f fuel tail ()).drive N.Client ep h bs' cap work == D.Return x /\
      x.emitted == B.empty /\ x.draws == [] /\ x.attempts == [] /\ x.outcome == status /\ B.drop x.consumed q == q' /\
      x.milestones == [Accept.mark f.EP.protected.Atlas.KeySchedule.ActiveServerFlightLaw.installs f.EP.point m.model_handshake through] /\
      PD.finished_shape st x.local'.conn /\ x.local'.pc == E.Client post.V.pc /\
      x.local'.conn.cs_model.model_handshake.hs_transcript == through /\
      (status == N.Running ==> post.V.projection == Some (View.view x.local'.conn) /\
        post.V.physical' == x.local'.physical /\ post.V.ahead' == x.local'.ahead)
  with (
    let m' = x.local'.conn.cs_model in let h' = m'.model_handshake in
    assert (ps.transcript == h'.hs_transcript);
    assert (B.length ps.transcript <= Limit.limit);
    assert (ps.room <==> fits x.local');
    assert (m'.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified);
    assert (None? h'.hs_client_finished);
    assert (h'.hs_keys.ks_client_handshake_traffic == Some (CS.traffic_key_material_for_secret g.alg g.kc));
    assert (WS.writer m');
    assert (common Limit.limit g.alg g.kc ps x.local');
    assert (x.local'.pc == E.Client (K.Tick ps.ticks));
    assert (held Limit.limit g.alg g.kc ps x.local');
    assert (x.consumed <= B.length bs');
    introduce exists (y:N.quantum E.local N.Client (B.length bs') cap).
      (EP.kernel s bs f fuel tail ()).drive N.Client ep h bs' cap work == D.Return y /\
      y.emitted == B.empty /\ y.draws == [] /\ y.attempts == [] /\ y.outcome == N.Running /\
      y.consumed <= B.length q /\ B.drop y.consumed q == q' /\
      held Limit.limit g.alg g.kc ps y.local'
    with x and ())
#pop-options

let moved (#av #cap:nat) (n:nat) (alg:C.aead_alg) (kc:C.secret) (ps:post) (x:N.quantum E.local N.Client av cap) : prop =
  x.consumed == 0 /\ (x.outcome == N.Running ==> held n alg kc (next ps) x.local')

// The phase machine's invariant across every drive of a held client.
let advance (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (alg:C.aead_alg) (kc:C.secret) (ps:post)
  (ep:E.local{held n alg kc ps ep /\ ep.conn.cs_model.model_config.config_role == CS.ClientEndpoint}) (rng:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (D.supported ((EP.kernel s bs f fuel tail ()).drive N.Client ep rng input cap work) (moved #(B.length input) #cap n alg kc ps)) =
  exact s bs f fuel tail () alg kc ps ep rng input cap work;
  step_next f.EP.client_finished alg kc ps cap
