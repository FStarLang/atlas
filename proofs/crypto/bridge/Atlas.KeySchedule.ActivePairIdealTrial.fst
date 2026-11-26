module Atlas.KeySchedule.ActivePairIdealTrial

open FStar.Real
open Atlas.KeySchedule.ActivePairIdealReads
module A = Atlas.KeySchedule.ActiveAppInstall
module I = Atlas.KeySchedule.ActiveFinishedInstall
module Game = Atlas.KeySchedule.ActiveTargetReplay
module Target = Atlas.KeySchedule.ActiveTargetInteraction
module Cut = Atlas.KeySchedule.ActiveFirstIssuance
module Slots = Atlas.KeySchedule.ActiveOutputSlots
module T = Atlas.KeySchedule.ActiveTrafficFinished
module P = Atlas.KeySchedule.ActiveTrafficPRF
module Mac = Atlas.KeySchedule.ActiveFinished
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module F = TLS.OutputFunctionality
module C = TLS13.Crypto.Spec
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution

let continuation (#s:Type0) (#h:I.handle) (#alg:C.aead_alg)
  (choose:s -> Target.turn h alg s) (hash:Hash.hash) (fuel:nat) (start:answer -> s)
  (x:T.expand alg) (mac:Mac.mac) (kc:answer) = Game.use (Target.suffix choose hash fuel (start kc)) x mac

let specialized (#s:Type0) (#h:I.handle) (#alg:C.aead_alg)
  (choose:s -> Target.turn h alg s) (hash:Hash.hash) (fuel:nat) (start:answer -> s)
  (x:T.expand alg) (mac:Mac.mac) (kc:answer) :
  Lemma (frozen h (continuation choose hash fuel start x mac) kc ==
    Game.trial (Target.suffix choose hash fuel (start kc)) x mac) =
  assert (frozen h (continuation choose hash fuel start x mac) kc ==
    Game.trial (Target.suffix choose hash fuel (start kc)) x mac) by (FStar.Tactics.trefl ())

let security (#s:Type0) (c:client) (h:I.handle) (alg:C.aead_alg)
  (choose:s -> Target.turn h alg s) (hash:Hash.hash) (fuel:nat) (#queries:nat{queries == fuel+1}) (start:answer -> s)
  (store:F.state{Cut.absent h store}) (v:TLS.Secrets.secret{A.stored c v store})
  (slots:Slots.slots{Slots.agrees store slots})
  (x:T.expand alg{forall k l. x k l == T.native alg k l})
  (prf:P.hash{P.realizes prf}) (mac:Mac.mac{Mac.realizes mac}) (eps_label eps_mac:real) :
  Lemma (requires P.prf prf 3 eps_label /\ Mac.prf mac queries eps_mac)
    (ensures (let go = continuation choose hash fuel start x mac in
      D.probability (E.run (trial c h go) F.step store) Game.event <=.
        eps_label +. of_int fuel *. (eps_mac +. Mac.point))) =
  let go = continuation choose hash fuel start x mac in
  let kc = honest v in let sub = Target.suffix choose hash fuel (start kc) in
  calc (<=.) {
    D.probability (E.run (trial c h go) F.step store) Game.event;
    == {freeze c h go store v}
    D.probability (E.run (frozen h go kc) F.step store) Game.event;
    == {specialized choose hash fuel start x mac kc}
    D.probability (E.run (Game.trial sub x mac) F.step store) Game.event;
    <=. {Atlas.KeySchedule.ActiveTargetTrial.security h alg choose hash fuel #queries (start kc)
           store slots x prf mac eps_label eps_mac}
    eps_label +. of_int fuel *. (eps_mac +. Mac.point);
  }

module Prefix = Atlas.KeySchedule.ActivePairIdealPrefix
let at_client (c:client) (h:I.handle) (go:answer -> answer -> program) (_:unit) = trial c h go

private let same_event (d:D.dist (E.result (bool & F.state))) :
  Lemma (D.probability d Game.event == D.probability d Prefix.bit) =
  assert (D.probability d Game.event == D.probability d Prefix.bit) by (FStar.Tactics.trefl ())

let pair_security (#s:Type0) (c:client) (h:I.handle) (alg:C.aead_alg)
  (choose:s -> Target.turn h alg s) (hash:Hash.hash) (fuel:nat) (#queries:nat{queries == fuel+1}) (start:answer -> s)
  (store:F.state{Cut.absent h store /\ Prefix.vacant c store})
  (slots:Slots.slots{Slots.agrees store slots})
  (x:T.expand alg{forall k l. x k l == T.native alg k l})
  (prf:P.hash{P.realizes prf}) (mac:Mac.mac{Mac.realizes mac}) (eps_label eps_mac:real) :
  Lemma (requires P.prf prf 3 eps_label /\ Mac.prf mac queries eps_mac /\
      0.0R <=. eps_label +. of_int fuel *. (eps_mac +. Mac.point))
    (ensures (let go = continuation choose hash fuel start x mac in
      D.probability (E.run (Prefix.issue c (at_client c h go)) F.step store) Game.event <=.
        eps_label +. of_int fuel *. (eps_mac +. Mac.point))) =
  let go = continuation choose hash fuel start x mac in let k = at_client c h go in
  let eps = eps_label +. of_int fuel *. (eps_mac +. Mac.point) in
  let sub (s:F.state{Cut.absent h s}) (v:TLS.Secrets.secret{A.stored c v s}) (t:Slots.slots{Slots.agrees s t}) :
    Lemma (D.probability (E.run (k ()) F.step s) Prefix.bit <=. eps) =
    calc (<=.) {
      D.probability (E.run (k ()) F.step s) Prefix.bit;
      == {same_event (E.run (k ()) F.step s)} D.probability (E.run (trial c h go) F.step s) Game.event;
      <=. {security c h alg choose hash fuel #queries start s v t x prf mac eps_label eps_mac} eps;
    } in
  calc (<=.) {
    D.probability (E.run (Prefix.issue c k) F.step store) Game.event;
    == {same_event (E.run (Prefix.issue c k) F.step store)} D.probability (E.run (Prefix.issue c k) F.step store) Prefix.bit;
    <=. {Prefix.witnessed Prefix.bit c h store slots k eps sub} eps;
  }
