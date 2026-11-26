module Atlas.KeySchedule.ActivePairNegotiatedFlight

open FStar.Real
module Core = Atlas.KeySchedule.ActivePairControllerFinished
module Game = Atlas.KeySchedule.ActivePairControllerGame
module Start = Atlas.KeySchedule.ActivePairStartupGame
module C = TLS13.Crypto.Spec
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module Label = Atlas.KeySchedule.ActiveTrafficPRF
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module D = SSProve.Distribution

#set-options "--z3rlimit 10"

noeq type packed (s:Type0) = {alg:C.aead_alg; flight:Core.flight s alg}

let wrap (#s:Type0) (hash:Hash.hash) (fuel:nat) (expand:(alg:C.aead_alg -> Tr.expand alg)) (mac:Mac.mac)
  (a:option (packed s)) : option Game.flight = match a with
  | None -> None | Some v -> Core.wrap #s #v.alg hash fuel (expand v.alg) mac (Some v.flight)

let wait (#s:Type0) (w:Start.receipt -> D.dist (option (packed s))) (hash:Hash.hash)
  (fuel:nat) (expand:(alg:C.aead_alg -> Tr.expand alg)) (mac:Mac.mac) (o:Start.receipt) =
  D.map (wrap hash fuel expand mac) (w o)

let supported (#s:Type0) (w:Start.receipt -> D.dist (option (packed s))) (hash:Hash.hash)
  (fuel:nat) (#queries:nat{queries == fuel+1}) (expand:(alg:C.aead_alg -> Tr.expand alg))
  (prf:Label.hash{Label.realizes prf}) (mac:Mac.mac{Mac.realizes mac}) (label tag:real) (o:Start.receipt) :
  Lemma (requires (forall alg k l. expand alg k l == Tr.native alg k l) /\
    Label.prf prf 3 label /\ Mac.prf mac queries tag /\ 0.0R <=. Core.cost fuel label tag)
    (ensures D.supported (wait w hash fuel expand mac o) (Game.within (Core.cost fuel label tag))) =
  let each (a:option (packed s)) : Lemma (Game.within (Core.cost fuel label tag) (wrap hash fuel expand mac a)) =
    match a with | None -> () | Some v ->
      Core.bounded_flight #s #v.alg (Some v.flight) hash fuel #queries (expand v.alg) prf mac label tag in
  FStar.Classical.forall_intro each;
  D.supported_all (w o) (fun a -> Game.within (Core.cost fuel label tag) (wrap hash fuel expand mac a));
  D.supported_map (w o) (wrap hash fuel expand mac) (Game.within (Core.cost fuel label tag))

module Model = Atlas.KeySchedule.ActivePairAdaptiveScore
module Hop = Atlas.KeySchedule.ActivePairAdaptiveHop
module Sel = Atlas.KeySchedule.ActivePairAdaptiveSelection
module Key = Atlas.KeySchedule.ActivePairKeyGame
module DH = Atlas.KeySchedule.DH
module DR = TLS.DPatternReduction
module RH = TLS.RealHybrid
module ER = TLS.EndpointReduction

let security (#s:Type0) (w:Start.receipt -> D.dist (option (packed s))) (hash:Hash.hash)
  (fuel:nat) (#queries:nat{queries == fuel+1}) (expand:(alg:C.aead_alg -> Tr.expand alg))
  (prf:Label.hash{Label.realizes prf}) (mac:Mac.mac{Mac.realizes mac}) (label tag:real)
  (m:Model.model{Atlas.KeySchedule.X25519.realizes m.f}) (policy:Atlas.KeySchedule.RandomTrace.failure_policy)
  (hist:Atlas.KeySchedule.ActiveFocusedStartup.hist) (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function)
  (cfg:TLS13.Spec.StateMachine.connection_config) (pre:DR.stage -> Tot real)
  (entry sodh xtr xpd hash_cost endpoint_hash early outputs:real) :
  Lemma (requires (let prog = Key.game policy hist p cfg (Game.next (wait w hash fuel expand mac)) Sel.miss in
    let dh = DH.completion m.f in (forall alg k l. expand alg k l == Tr.native alg k l) /\
    Label.prf prf 3 label /\ Mac.prf mac queries tag /\ 0.0R <=. Core.cost fuel label tag /\ 24 <= m.limit /\
    DR.assumptions m.pr m.parse dh 0 m.limit prog false pre /\
    (forall bit. RH.assumptions (RH.context m.pr m.parse dh 0 m.limit prog false bit) entry sodh xtr xpd hash_cost) /\
    (forall bit. ER.assumptions (RH.context m.pr m.parse dh 0 m.limit prog false bit) endpoint_hash early outputs)))
    (ensures (let prog = Key.game policy hist p cfg (Game.next (wait w hash fuel expand mac)) Sel.miss in
      D.probability (TLS.Check.observe m.pr m.parse (DH.completion m.f) TLS.Core.real_policy false 0 prog false) (fun b -> b) <=.
      Core.cost fuel label tag +. ((DR.cost pre +. RH.chain_cost m.limit entry sodh xtr xpd hash_cost) +.
        (endpoint_hash +. (early +. outputs))))) =
  FStar.Classical.forall_intro (supported w hash fuel #queries expand prf mac label tag);
  Game.supported m p cfg (wait w hash fuel expand mac) (Core.cost fuel label tag);
  Hop.checked m 0 policy hist p cfg (Game.next (wait w hash fuel expand mac)) (Core.cost fuel label tag)
    pre entry sodh xtr xpd hash_cost endpoint_hash early outputs
