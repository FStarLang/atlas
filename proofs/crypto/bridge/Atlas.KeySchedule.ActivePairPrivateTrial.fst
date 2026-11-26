module Atlas.KeySchedule.ActivePairPrivateTrial

open FStar.Real
module Gen = Atlas.KeySchedule.ActivePairPrivateGenerate
module Score = Atlas.KeySchedule.ActivePairSimulatorScore
module Bound = Atlas.KeySchedule.ActivePairSimulatorTrial
module Trial = Atlas.KeySchedule.ActivePairIdealTrial
module Target = Atlas.KeySchedule.ActiveTargetInteraction
module Traffic = Atlas.KeySchedule.ActiveTrafficFinished
module PRF = Atlas.KeySchedule.ActiveTrafficPRF
module Mac = Atlas.KeySchedule.ActiveFinished
module Slots = Atlas.KeySchedule.ActiveOutputSlots
module R = Atlas.KeySchedule.ActivePairIdealReads
module N = Atlas.KeySchedule.NoPSKExecution
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module F = TLS.OutputFunctionality

let security (#a:Type0) (pr:TLS.Crypto.primitives) (f:X.functions{X.realizes f}) (parse:TLS.Check.transcript)
  (limit:nat) (hello:nat -> nat -> TLS.Types.bytes) (alg:TLS13.Crypto.Spec.aead_alg)
  (choose:(r:N.nodes -> a -> Target.turn (Score.server r) alg a)) (hash:Atlas.KeySchedule.ActiveCollisionReport.hash)
  (fuel:nat) (#queries:nat{queries == fuel+1}) (start:R.answer -> a)
  (expand:Traffic.expand alg{forall k l. expand k l == Traffic.native alg k l}) (prf:PRF.hash{PRF.realizes prf})
  (mac:Mac.mac{Mac.realizes mac}) (eps_label eps_mac:real) :
  Lemma (requires PRF.prf prf 3 eps_label /\ Mac.prf mac queries eps_mac /\
    0.0R <=. eps_label +. of_int fuel *. (eps_mac +. Mac.point))
    (ensures (let go = fun r -> Trial.continuation (choose r) hash fuel start expand mac in
      Gen.probability (Gen.pair pr (DH.completion f) parse limit (TLS.Mapping.initial,TLS.Components.initial)
        (Gen.flight pr f parse limit hello go)) F.initial <=. eps_label +. of_int fuel *. (eps_mac +. Mac.point))) =
  let go = fun r -> Trial.continuation (choose r) hash fuel start expand mac in
  let cost = eps_label +. of_int fuel *. (eps_mac +. Mac.point) in
  let law (r:N.nodes) (game:Score.game (Score.client r) (Score.server r)) :
    Lemma (Gen.probability (game.run (go r)) F.initial <=. cost) =
    Slots.initial ();
    Bound.security (Score.client r) (Score.server r) game alg (choose r) hash fuel #queries start F.initial Slots.empty
      expand prf mac eps_label eps_mac in
  Gen.from_initial pr f parse limit hello go cost law
