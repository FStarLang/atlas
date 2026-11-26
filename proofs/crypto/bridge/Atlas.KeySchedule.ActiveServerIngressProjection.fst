module Atlas.KeySchedule.ActiveServerIngressProjection

module W = Atlas.KeySchedule.ActiveServerWriteProjection
module Src = Atlas.KeySchedule.ActiveSigningSource
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module F = Atlas.KeySchedule.ActiveClassicalFlight
module H = Atlas.KeySchedule.ActiveHybridServerFlight
module Flight = Atlas.KeySchedule.ActiveEndpointClassicalFlight
module M = Atlas.KeySchedule.ActiveMixedRefresh
module BR = Atlas.KeySchedule.ActiveBufferedRefresh
module Ref = Atlas.KeySchedule.ActiveServerRefreshRefusal
module In = Atlas.KeySchedule.ActiveServerHelloIngress
module Start = Atlas.KeySchedule.ActiveServerStartupInstance
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module P = Atlas.KeySchedule.ActiveTraceProjection
module K = Atlas.KeySchedule.ActiveServerClock
module CS = TLS13.Spec.StateMachine
module D = SSProve.Distribution
module B = TLS13.Bytes
module RNG = Atlas.KeySchedule.RandomTrace
module X = Atlas.KeySchedule.X25519
module EC = Atlas.KeySchedule.ClientHelloSampling

let post (v:N.kernel CS.connection_state) (ep:E.local) (#av #cap:nat) (q:N.quantum E.local N.Server av cap) =
  W.domain N.Server q.local' /\ q.outcome == E.status q.local'.pc /\ (forall src. Src.installed v src /\ ep.conn.cs_model.model_config == src.Auth.cfg ==>
    Src.acts src ep.conn (P.quantum E.project q))

let start (v:N.kernel CS.connection_state) (ep:E.local{W.domain N.Server ep /\ Start.select ep}) (av cap:nat) :
  Lemma (post v ep (Start.issue ep av cap)) =
  Start.native ep av cap;
  let _ = E.initial_server ep.conn.cs_model.model_config 1sz in
  let q = E.server_start ep av cap in let E.Server (K.Tick n) = ep.pc in
  let _ = Atlas.KeySchedule.ActiveServerStart.issue ep.conn n av cap in
  assert ((Start.issue ep av cap).local'.pc == q.local'.pc)

let probe (v:N.kernel CS.connection_state) (ep:E.local{W.domain N.Server ep /\ Start.awaits_hello ep}) (av cap:nat) :
  Lemma (post v ep (Start.probe ep av cap)) =
  Start.probe_native ep av cap; let _ = Start.probe ep av cap in ()

let read (v:N.kernel CS.connection_state) (reader:In.reader) (ep:E.local{W.domain N.Server ep /\ In.selected ep}) (input:B.bytes) (cap:nat) :
  Lemma (post v ep (In.issue reader ep input cap)) =
  In.native reader ep input cap [] B.empty B.empty;
  let _ = E.read ep [] input cap reader.width reader.fuel B.empty B.empty in ()

let refusal (v:N.kernel CS.connection_state) (d:N.directory) (ep:E.local{Ref.selected d ep /\ W.domain N.Server ep})
  (policy:RNG.failure_policy) (hist:N.rng_history) (av cap work:nat) :
  Lemma (D.supported (Ref.law policy hist ep av cap work) (post v ep)) =
  let one (draw:F.draw) : Lemma (post v ep (Ref.issue ep av cap draw)) =
    Ref.native d ep av cap draw; let _ = E.server_refresh_stop ep draw av cap in () in
  Ref.mapped_support ep av cap (policy hist 128) (post v ep) one;
  let _ = Ref.law policy hist ep av cap work in ()

private let profile (v:N.kernel CS.connection_state{W.configured v}) (src:Auth.source{Src.installed v src})
  (ep:E.local{ep.conn.cs_model.model_config == src.cfg}) (d:N.directory{F.ready d ep.conn}) :
  Lemma (TLS13.Impl.Server.CanonicalProtocol.server_supported_profile_selection ep.conn src.cred.identity /\
    (Some?.v ep.conn.cs_model.model_config.config_server).CS.server_credential_identity == src.cred.identity) =
  eliminate exists nm. N.lookup nm v.credentials == Some src.cred /\ v.init_server nm src.cred == CS.initial src.cfg with (
    assert (src.cfg == Init.server_cfg src.cred.identity);
    TLS13.Crypto.Spec.lemma_credential_signature_scheme_def src.cred.identity;
    Flight.profile src.cred.identity ep.conn)

let classical (v:N.kernel CS.connection_state{W.configured v}) (d:N.directory) (f:F.functions)
  (x:X.functions{X.realizes x}) (p:EC.p256_public_function{EC.realizes_p256 p})
  (ep:E.local{W.domain N.Server ep /\ F.selected d ep}) (src:Auth.source{Src.installed v src /\ ep.conn.cs_model.model_config == src.cfg})
  (policy:RNG.failure_policy) (h:N.rng_history) (av cap work:nat) :
  Lemma (D.supported (F.law d f x p policy h ep av cap work) (BR.witnessed src ep)) =
  profile v src ep d; let E.Server (K.Tick ticks) = ep.pc in F.support d f x p src ticks ep av cap work policy h

let hybrid (v:N.kernel CS.connection_state{W.configured v}) (d:N.directory) (f:H.functions)
  (ep:E.local{W.domain N.Server ep /\ H.selected d ep}) (src:Auth.source{Src.installed v src /\ ep.conn.cs_model.model_config == src.cfg})
  (policy:RNG.failure_policy) (h:N.rng_history) (av cap work:nat) :
  Lemma (D.supported (H.law d f policy h ep av cap work) (BR.witnessed src ep)) =
  profile v src ep d;
  let E.Server (K.Tick ticks) = ep.pc in let base = Atlas.KeySchedule.Entropy.attempt 128 (policy h 128) in
  let run = H.emit d f ep av cap in
  let one (draw:F.draw) : Lemma (BR.witnessed src ep (run draw)) =
    H.native d f src ticks ep av cap draw; let _ = M.issue src ticks ep av cap draw in () in
  FStar.Classical.forall_intro one; D.supported_all base (fun draw -> BR.witnessed src ep (run draw));
  let law = H.law d f policy h ep av cap work in
  D.bind_ext base (fun draw -> D.Return (H.emit d f ep av cap draw)) (fun draw -> D.Return (run draw));
  assert (law == D.map run base);
  D.supported_map base run (BR.witnessed src ep);
  assert (D.supported (H.law d f policy h ep av cap work) (BR.witnessed src ep)) by (
    FStar.Tactics.grewrite (quote (H.law d f policy h ep av cap work)) (quote (D.map run base));
    FStar.Tactics.assumption ())
