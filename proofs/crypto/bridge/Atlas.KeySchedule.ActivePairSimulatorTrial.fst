module Atlas.KeySchedule.ActivePairSimulatorTrial

open FStar.Real
module A = Atlas.KeySchedule.ActivePairSimulatorScore
module Trial = Atlas.KeySchedule.ActivePairIdealTrial
module I = Atlas.KeySchedule.ActivePairIdealPrefix
module R = Atlas.KeySchedule.ActivePairIdealReads
module T = Atlas.KeySchedule.ActiveTrafficFinished
module PRF = Atlas.KeySchedule.ActiveTrafficPRF
module Mac = Atlas.KeySchedule.ActiveFinished
module Target = Atlas.KeySchedule.ActiveTargetInteraction
module G = Atlas.KeySchedule.ActiveTargetReplay
module Slots = Atlas.KeySchedule.ActiveOutputSlots
module Cut = Atlas.KeySchedule.ActiveFirstIssuance
module F = TLS.OutputFunctionality
module D = SSProve.Distribution
module E = SSProve.Stopped

let security (#state:Type0) (c:R.client) (h:R.server) (game:A.game c h) (alg:TLS13.Crypto.Spec.aead_alg)
  (choose:state -> Target.turn h alg state) (hash:Atlas.KeySchedule.ActiveCollisionReport.hash)
  (fuel:nat) (#queries:nat{queries == fuel+1}) (start:R.answer -> state)
  (store:F.state{Cut.absent h store /\ I.vacant c store}) (slots:Slots.slots{Slots.agrees store slots})
  (x:T.expand alg{forall k l. x k l == T.native alg k l}) (prf:PRF.hash{PRF.realizes prf})
  (mac:Mac.mac{Mac.realizes mac}) (eps_label eps_mac:real) :
  Lemma (requires PRF.prf prf 3 eps_label /\ Mac.prf mac queries eps_mac /\
      0.0R <=. eps_label +. of_int fuel *. (eps_mac +. Mac.point))
    (ensures (let go = Trial.continuation choose hash fuel start x mac in
      D.probability (E.run (game.run go) F.step store) I.bit <=.
        eps_label +. of_int fuel *. (eps_mac +. Mac.point))) =
  let go = Trial.continuation choose hash fuel start x mac in
  calc (<=.) {
    D.probability (E.run (game.run go) F.step store) I.bit;
    <=. {game.bound go store}
      D.probability (E.run (A.ideal c h go) F.step store) I.bit;
    == {assert (D.probability (E.run (A.ideal c h go) F.step store) I.bit ==
        D.probability (E.run (I.issue c (Trial.at_client c h go)) F.step store) G.event) by (FStar.Tactics.trefl ())}
      D.probability (E.run (I.issue c (Trial.at_client c h go)) F.step store) G.event;
    <=. {Trial.pair_security c h alg choose hash fuel #queries start store slots x prf mac eps_label eps_mac}
      eps_label +. of_int fuel *. (eps_mac +. Mac.point);
  }
