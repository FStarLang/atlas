module Atlas.KeySchedule.SimulatorScoreCongruence

(* The adaptive-score form of [SimulatorCongruence.run_congruence]: the
   score of the classical simulator model [ActivePairAdaptiveScore]
   (built on [DH.completion f]) equals the score of the same program run
   on the simulator of any other dh record, for programs that issue no
   Generate/Combine.  [score_with] is [V.score] with the dh record as a
   parameter. *)

module V = Atlas.KeySchedule.ActivePairAdaptiveScore
module Gen = Atlas.KeySchedule.ActivePairPrivateGenerate
module SC = Atlas.KeySchedule.SimulatorCongruence
module A = Atlas.KeySchedule.Adaptive
module DH = Atlas.KeySchedule.DH
module Core = TLS.Core
module F = TLS.OutputFunctionality
module Sim = TLS.OutputSimulator
module CT = SSProve.Context
module O = SSProve.Oracle
module D = SSProve.Distribution
module Access = SSProve.Access

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

let score_with (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript)
  (p:A.code) (s:Sim.state) (store:F.state) : FStar.Real.real =
  Gen.probability (O.bind (CT.reduce p (SC.impl pr dh 0 limit parse) s) V.finish) store

let classical (m:V.model) (p:A.code) (s:Sim.state) (store:F.state)
  : Lemma (V.score m p s store == score_with m.V.pr (DH.completion m.V.f) m.V.limit m.V.parse p s store)
  = assert (V.score m p s store == score_with m.V.pr (DH.completion m.V.f) m.V.limit m.V.parse p s store)
      by (FStar.Tactics.norm [delta_only [`%V.score; `%V.run; `%V.impl; `%score_with; `%SC.impl]];
          FStar.Tactics.trefl ())

let congruence (pr:TLS.Crypto.primitives) (dh1 dh2:Core.dh) (limit:nat) (parse:TLS.Check.transcript)
  (p:A.code) (s:Sim.state) (store:F.state)
  : Lemma (requires Access.uses p SC.plain)
    (ensures score_with pr dh1 limit parse p s store == score_with pr dh2 limit parse p s store)
  = SC.run_congruence pr dh1 dh2 0 limit parse p s V.finish store
      (D.indicator Atlas.KeySchedule.ActivePairIdealPrefix.bit)
