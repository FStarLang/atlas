module Atlas.KeySchedule.ActiveMixedRefresh

module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module G = Atlas.KeySchedule.ActiveServerSelection
module Hy = Atlas.KeySchedule.ActiveHybridStep
module Stop = Atlas.KeySchedule.ActiveServerRefreshStop
module R = Atlas.KeySchedule.ActiveRefreshProgram
module BR = Atlas.KeySchedule.ActiveBufferedRefresh
module F = Atlas.KeySchedule.ActiveHybridFlight
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module H = TLS13.Impl.Server.HandshakeTrace
module P = Atlas.KeySchedule.ActiveTraceProjection
module SZ = FStar.SizeT
module B = TLS13.Bytes
module CPI = Common.ProtocolImplementation
module K = Atlas.KeySchedule.ActiveServerClock
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module ST = TLS13.Impl.Server.Types
module CS = TLS13.Spec.StateMachine
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module Q = TLS13.Impl.ConnectionState.Queries
module D = SSProve.Distribution
module Random = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module Enc = Atlas.KeySchedule.Encoding

type endpoint (src:Auth.source) (fuel:pos) = x:E.local{E.synchronized x /\ x.pc == E.Server (K.Tick fuel) /\
  x.conn.cs_model.model_config == src.cfg /\ ST.server_end_to_end_invariant x.conn /\
  x.conn.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\
  (Q.server_parameters_ready x.conn ==>
    TLS13.Impl.Server.CanonicalProtocol.server_supported_profile_selection x.conn src.cred.identity /\
    (match x.conn.cs_model.model_config.config_server with
     | Some cfg -> cfg.server_credential_identity == src.cred.identity | None -> False))}

let issue (src:Auth.source) (fuel:pos) (x:endpoint src fuel) (av cap:nat) (d:R.draw)
  : GTot (q:BR.result av cap{BR.witnessed src x q /\ q.draws == [(128,Some? d)] /\
    (not (BH.uses_hybrid_flight x.conn) ==> q.consumed == 0 /\ q.milestones == [] /\ q.attempts == [] /\
      q.local'.ahead == x.ahead /\ q.local'.physical == x.physical) /\
    (match Stop.reason x.conn d with
     | Some why -> q.local'.conn == x.conn /\ q.local'.pc == E.Server (SH.stopped why) /\ q.emitted == B.empty
     | None -> Some? d /\ (if BH.uses_hybrid_flight x.conn then
         F.enabled x.conn /\ TLS13.ConnectionLog.raw_slice (Some?.v d) 0 32 <> TLS13.Wire.Generated.ServerHello_body.serverHello_body_cst /\
         (let pc,base = F.quantum x.conn (Some?.v d) fuel av cap in
          q.local'.pc == E.Server pc /\ P.quantum E.project q == base)
       else match q.local'.pc with | E.Server pc -> SH.refresh x.conn d fuel av cap == Some (pc,P.quantum E.project q)
       | _ -> False))}) =
  match Stop.reason x.conn d with
  | Some _ -> E.server_refresh_stop x d av cap
  | None ->
    let Some p = d in
    if BH.uses_hybrid_flight x.conn then Hy.buffered src fuel x p av cap
    else E.server_classical_refresh src x d av cap

let actual (src:Auth.source) (fuel:pos) (x:endpoint src fuel) (av cap:nat)
  (s:H.step{H.valid src.cred.identity src.cred.scalar s /\ s.before == x.conn /\
    (match s.action with | H.StoppedRefresh _ _ -> True
     | H.Flight _ _ out -> SZ.v out.written == min cap (SZ.v out.requested) | _ -> False)})
  : Lemma (match H.step_draws s.action with
    | [e] -> e.RT.width == 128 /\ (let q = issue src fuel x av cap e.value in
      q.local'.conn == s.after /\ (match q.local'.pc with | E.Server pc -> K.advance (K.Tick fuel) s == Some pc | _ -> False) /\
      (match s.action with | H.Flight _ _ out -> q.emitted == CPI.output_prefix out.network out.written
       | H.StoppedRefresh _ _ -> q.emitted == B.empty | _ -> False))
    | _ -> False) =
  let id = src.cred.identity in let sk = src.cred.scalar in
  let _ = Atlas.KeySchedule.ServerHelloSampling.actual id sk s (SH.ready x.conn) in
  match s.action with
  | H.StoppedRefresh why e ->
    let _ = issue src fuel x av cap e.value in
    (match why with | H.RefreshRandomFailed | H.RefreshSelectionNotReady | H.RefreshSentinelCollision -> ())
  | H.Flight r p out ->
    let _ = issue src fuel x av cap (Some p) in
    if BH.uses_hybrid_flight x.conn then F.tick id sk s p r out fuel av cap
    else SH.refresh_native id sk s fuel av cap

let replay (src:Auth.source) (fuel:pos) (x:endpoint src fuel) (av cap:nat)
  : GTot (r:(R.draw -> Tot (BR.result av cap)){forall d. r d == issue src fuel x av cap d}) =
  let failed = issue src fuel x av cap None in
  let table = Atlas.KeySchedule.Finite.tabulate 128 (fun b -> if FStar.List.Tot.length b = 128 then
    issue src fuel x av cap (Some (Enc.to_bytes b)) else failed) failed in
  let run (d:R.draw) : BR.result av cap = match d with | Some b -> table (Enc.from_bytes b) | None -> failed in
  introduce forall d. run d == issue src fuel x av cap d with
    (match d with | Some b -> Enc.bytes_inverse b | None -> ());
  run

let sampled (src:Auth.source) (fuel:pos) (x:endpoint src fuel) (#av #cap:nat)
  (r:(R.draw -> Tot (BR.result av cap)){forall d. r d == issue src fuel x av cap d})
  (rng:Random.source) (policy:Random.failure_policy{Random.per_call rng policy}) (history:RT.trace)
  : Lemma (D.supported (R.draw_law r rng policy history) (BR.witnessed src x)) =
  let base = rng history 128 in
  let dist = R.draw_law r rng policy history in
  assert (dist == D.map r base);
  introduce forall (d:R.draw). BR.witnessed src x (r d) with (let _ = issue src fuel x av cap d in ());
  D.supported_all base (fun d -> BR.witnessed src x (r d));
  D.supported_map base r (BR.witnessed src x)

