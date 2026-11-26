module Atlas.KeySchedule.ActiveBufferedRefresh

open FStar.Real
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module G = Atlas.KeySchedule.ActiveServerSelection
module R = Atlas.KeySchedule.ActiveRefreshProgram
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module K = Atlas.KeySchedule.ActiveServerClock
module N = Atlas.KeySchedule.ActiveHandshake
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Sign = Atlas.KeySchedule.ActiveSigningSource
module Trace = Atlas.KeySchedule.ActiveTraceProjection
module ST = TLS13.Impl.Server.Types
module D = SSProve.Distribution
module Random = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module U = Atlas.KeySchedule.ActiveCredentialUnion
module I = Atlas.KeySchedule.ActiveCredentialProgram
module Q = SSProve.QueryBound
module A = Atlas.KeySchedule.ActivePrefix
module V = Atlas.KeySchedule.ClientSignature

type endpoint (src:Auth.source) (fuel:pos) = x:E.local{E.synchronized x /\ x.pc == E.Server (K.Tick fuel) /\
  G.entry x.conn src.cred.identity /\ x.conn.cs_model.model_config == src.cfg}
type result (av cap:nat) = N.quantum E.local N.Server av cap

private let has_result (src:Auth.source) (fuel:pos) (x:endpoint src fuel) (av cap:nat) (d:R.draw)
  : Lemma (Some? (SH.refresh x.conn d fuel av cap)) =
  let _ = G.issue src x.conn d fuel av cap in ()

let witnessed (src:Auth.source) (x:E.local) (#av #cap:nat) (q:result av cap) =
  Sign.acts src x.conn (Trace.quantum E.project q) /\ ST.server_end_to_end_invariant q.local'.conn /\
  E.synchronized q.local' /\ q.local'.ahead == x.ahead /\ q.local'.physical == x.physical /\
  q.local'.conn.cs_model.model_config == src.cfg /\ q.outcome == E.status q.local'.pc /\
  q.consumed == 0 /\ q.attempts == [] /\ q.milestones == []

let replay (src:Auth.source) (fuel:pos) (x:endpoint src fuel) (av cap:nat)
  : GTot (r:(R.draw -> Tot (R.classical_result av cap)){forall draw. SH.refresh x.conn draw fuel av cap == Some (r draw)}) =
  let table = R.concrete x.conn fuel av cap in
  let run (draw:R.draw) : R.classical_result av cap =
    has_result src fuel x av cap draw; Some?.v (table draw) in
  introduce forall draw. SH.refresh x.conn draw fuel av cap == Some (run draw) with
    (has_result src fuel x av cap draw);
  run

private let buffered (src:Auth.source) (fuel:pos) (x:endpoint src fuel) (#av #cap:nat) (d:R.draw)
  (p:R.classical_result av cap{SH.refresh x.conn d fuel av cap == Some p})
  : Lemma (witnessed src x (E.retain_server x p) /\ (snd p).draws == [(128,Some? d)]) =
  let _ = G.issue src x.conn d fuel av cap in ()

let draw (src:Auth.source) (fuel:pos) (x:endpoint src fuel) (#av #cap:nat)
  (r:(R.draw -> Tot (R.classical_result av cap)){forall d. SH.refresh x.conn d fuel av cap == Some (r d)})
  (d:R.draw) : result av cap =
  E.retain_server x (r d)

let law (src:Auth.source) (fuel:pos) (x:endpoint src fuel) (#av #cap:nat)
  (r:(R.draw -> Tot (R.classical_result av cap)){forall d. SH.refresh x.conn d fuel av cap == Some (r d)})
  (rng:Random.source) (policy:Random.failure_policy{Random.per_call rng policy}) (history:RT.trace)
  : d:N.law (result av cap){D.supported d (witnessed src x) /\
    d == D.map (draw src fuel x r) (rng history 128)} =
  let base = rng history 128 in let run = draw src fuel x r in
  let ideal = Random.ideal_source policy history 128 in
  eliminate forall (h:RT.trace) (width:nat).
    D.equivalent (rng h width) (Random.ideal_source policy h width) with history 128;
  eliminate forall f. D.expect base f == D.expect ideal f with (fun _ -> 1.0R);
  Atlas.KeySchedule.Entropy.attempt_normalized 128 (policy (RT.public_history history) 128);
  assert (D.mass base == 1.0R);
  D.expect_map_as base run (fun _ -> 1.0R) (fun _ -> 1.0R);
  introduce forall (d:R.draw). witnessed src x (run d) with (buffered src fuel x d (r d));
  D.supported_all base (fun d -> witnessed src x (run d));
  D.supported_map base run (witnessed src x);
  D.bind_ext base (fun s -> D.Return (run s)) (fun s -> D.Return (draw src fuel x r s));
  D.map run base

let continuation (#n:nat) (#c:pos) (src:Auth.source) (fuel:pos) (x:endpoint src fuel) (#av #cap:nat)
  (r:(R.draw -> Tot (R.classical_result av cap)){forall d. SH.refresh x.conn d fuel av cap == Some (r d)})
  (budget:nat) (next:result av cap -> Tot (p:I.program n c{Q.bounded p budget})) (d:R.draw)
  : I.program n c = next (draw src fuel x r d)

let online (#n:nat) (#c:pos) (src:Auth.source) (fuel:pos) (x:endpoint src fuel) (#av #cap:nat)
  (r:(R.draw -> Tot (R.classical_result av cap)){forall d. SH.refresh x.conn d fuel av cap == Some (r d)})
  (setup:U.provisioning c) (input:A.cv_input n) (v:V.verifier) (st:U.state n c)
  (rng:Random.source) (policy:Random.failure_policy{Random.per_call rng policy}) (history:RT.trace)
  (test:U.state n c -> Tot real) (budget:nat)
  (next:result av cap -> Tot (p:I.program n c{Q.bounded p budget}))
  (score:(result av cap -> Tot real){forall q. score q == D.expect (I.play setup input v (next q) st) test})
  : Lemma (let code = R.coins (Random.ideal_source policy history 128) (continuation src fuel x r budget next) in
    Q.bounded (I.compile code) budget /\
    D.expect (U.run (U.oracle setup) (U.key setup) input (U.public setup) v (I.compile code) st) test ==
    D.expect (law src fuel x r rng policy history) score) =
  let base = rng history 128 in let run = draw src fuel x r in
  let ideal = Random.ideal_source policy history 128 in let k = continuation src fuel x r budget next in
  Atlas.KeySchedule.ActiveCredentialProjection.attempt 128 (policy (RT.public_history history) 128);
  R.compiled setup input v st test ideal k budget;
  D.expect_ext ideal (fun d -> D.expect (I.play setup input v (k d) st) test) (fun d -> score (run d));
  eliminate forall (h:RT.trace) (width:nat).
    D.equivalent (rng h width) (Random.ideal_source policy h width) with history 128;
  eliminate forall f. D.expect base f == D.expect ideal f with (fun d -> score (run d));
  let actual = law src fuel x r rng policy history in
  D.bind_ext base (fun d -> D.Return (draw src fuel x r d)) (fun d -> D.Return (run d));
  assert (actual == D.map run base);
  D.expect_map_as base run score (fun d -> score (run d))
