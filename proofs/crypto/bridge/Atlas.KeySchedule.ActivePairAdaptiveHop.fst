module Atlas.KeySchedule.ActivePairAdaptiveHop

open FStar.Real
module V = Atlas.KeySchedule.ActivePairAdaptiveScore
module S = Atlas.KeySchedule.ActivePairAdaptiveSelection
module K = Atlas.KeySchedule.ActivePairKeyGame
module A = Atlas.KeySchedule.Adaptive
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module F = TLS.OutputFunctionality
module Sim = TLS.OutputSimulator
module E = SSProve.Stopped
module D = SSProve.Distribution
module I = Atlas.KeySchedule.ActivePairIdealPrefix
module DR = TLS.DPatternReduction
module RH = TLS.RealHybrid
module ER = TLS.EndpointReduction

#set-options "--z3rlimit 10"

let observed (m:V.model) (p:A.code) :
  Lemma (D.probability (Sim.observe m.pr (DH.completion m.f) 0 m.limit m.parse p false) (fun b -> b) ==
    V.score m p Sim.initial F.initial) =
  let run = V.run m p Sim.initial in
  assert (Sim.observe m.pr (DH.completion m.f) 0 m.limit m.parse p false ==
    E.observe (V.run m p Sim.initial) F.step (D.Return F.initial) false) by (FStar.Tactics.trefl ());
  E.observe_return run F.step F.initial false;
  D.expect_map_as (E.run run F.step F.initial) (E.resolve false) (D.indicator (fun b -> b)) (D.indicator I.bit)

let checked (m:V.model{X.realizes m.f}) (n:nat) (policy:Atlas.KeySchedule.RandomTrace.failure_policy)
  (h:Atlas.KeySchedule.ActiveFocusedStartup.hist) (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function)
  (cfg:TLS13.Spec.StateMachine.connection_config) (next:K.bounded_wait n) (c:real{0.0R <=. c})
  (pre:DR.stage -> Tot real) (entry sodh xtr xpd hash endpoint_hash early outputs:real) :
  Lemma (requires (let prog = K.game policy h p cfg next S.miss in let dh = DH.completion m.f in
    S.supported m p cfg next F.initial c /\ 2*(n+12) <= m.limit /\ DR.assumptions m.pr m.parse dh 0 m.limit prog false pre /\
    (forall bit. RH.assumptions (RH.context m.pr m.parse dh 0 m.limit prog false bit) entry sodh xtr xpd hash) /\
    (forall bit. ER.assumptions (RH.context m.pr m.parse dh 0 m.limit prog false bit) endpoint_hash early outputs)))
    (ensures (let prog = K.game policy h p cfg next S.miss in let dh = DH.completion m.f in
      D.probability (TLS.Check.observe m.pr m.parse dh TLS.Core.real_policy false 0 prog false) (fun b -> b) <=.
      c +. ((DR.cost pre +. RH.chain_cost m.limit entry sodh xtr xpd hash) +. (endpoint_hash +. (early +. outputs))))) =
  let prog = K.game policy h p cfg next S.miss in
  S.game m policy h p cfg next F.initial c;
  observed m prog;
  K.security m.pr m.f m.parse n m.limit policy h p cfg next S.miss false pre entry sodh xtr xpd hash endpoint_hash early outputs
