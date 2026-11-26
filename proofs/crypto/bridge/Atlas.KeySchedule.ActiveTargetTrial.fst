module Atlas.KeySchedule.ActiveTargetTrial

open FStar.Real
module F = TLS.OutputFunctionality
module I = Atlas.KeySchedule.ActiveFinishedInstall
module RI = Atlas.KeySchedule.ActiveRoutedInstall
module Slots = Atlas.KeySchedule.ActiveOutputSlots
module T = Atlas.KeySchedule.ActiveTrafficFinished
module P = Atlas.KeySchedule.ActiveTrafficPRF
module MAC = Atlas.KeySchedule.ActiveFinished
module H = Atlas.KeySchedule.ActiveCollisionReport
module C = TLS13.Crypto.Spec
module TI = Atlas.KeySchedule.ActiveTargetInteraction
module Game = Atlas.KeySchedule.ActiveTargetReplay
module D = SSProve.Distribution
module E = SSProve.Stopped

let security (h:I.handle) (alg:C.aead_alg) (#s:Type0) (choose:s -> TI.turn h alg s)
  (hash:H.hash) (fuel:nat) (#prf_queries:nat{prf_queries == fuel+1}) (st:s)
  (store:F.state{Atlas.KeySchedule.ActiveFirstIssuance.absent h store})
  (slots:Slots.slots{Slots.agrees store slots})
  (x:T.expand alg{forall k l. x k l == T.native alg k l})
  (prf:P.hash{P.realizes prf}) (mac:MAC.mac{MAC.realizes mac}) (eps_label eps_mac:real)
  : Lemma (requires P.prf prf 3 eps_label /\ MAC.prf mac prf_queries eps_mac)
    (ensures D.probability (E.run (Game.trial (TI.suffix choose hash fuel st) x mac) F.step store) Game.event <=.
      eps_label +. of_int fuel *. (eps_mac +. MAC.point)) =
  Game.trial_exact (TI.suffix choose hash fuel st) x mac store;
  RI.security h alg store slots fuel (TI.suffix choose hash fuel st) x prf mac eps_label eps_mac
