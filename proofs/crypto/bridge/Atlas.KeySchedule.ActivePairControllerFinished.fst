module Atlas.KeySchedule.ActivePairControllerFinished

open FStar.Real
module C = Atlas.KeySchedule.ActivePairControllerGame
module V = Atlas.KeySchedule.ActivePairAdaptiveScore
module Hop = Atlas.KeySchedule.ActivePairAdaptiveHop
module Sel = Atlas.KeySchedule.ActivePairAdaptiveSelection
module K = Atlas.KeySchedule.ActivePairKeyGame
module G = Atlas.KeySchedule.ActivePairHelloGame
module Start = Atlas.KeySchedule.ActivePairStartupGame
module Gen = Atlas.KeySchedule.ActivePairPrivateGenerate
module Sc = Atlas.KeySchedule.ActivePairSimulatorScore
module Trial = Atlas.KeySchedule.ActivePairIdealTrial
module Target = Atlas.KeySchedule.ActiveTargetInteraction
module Game = Atlas.KeySchedule.ActiveTargetReplay
module Slots = Atlas.KeySchedule.ActiveOutputSlots
module T = Atlas.KeySchedule.ActiveTrafficFinished
module P = Atlas.KeySchedule.ActiveTrafficPRF
module Mac = Atlas.KeySchedule.ActiveFinished
module N = Atlas.KeySchedule.NoPSKExecution
module R = Atlas.KeySchedule.ActivePairIdealReads
module F = TLS.OutputFunctionality
module D = SSProve.Distribution
module DR = TLS.DPatternReduction
module RH = TLS.RealHybrid
module ER = TLS.EndpointReduction
module DH = Atlas.KeySchedule.DH
module H = Atlas.KeySchedule.ActiveCollisionReport
module Alg = TLS13.Crypto.Spec

#set-options "--z3rlimit 10"

noeq type flight (s:Type0) (alg:Alg.aead_alg) = {
  weight:D.weight; build:G.builder; ready:bool; room:bool; cap:nat; fuel:pos;
  choose:(out:G.receipt -> r:N.nodes -> s -> Target.turn (Sc.server r) alg s);
  start:G.receipt -> N.nodes -> R.answer -> s
}

let program (#s:Type0) (#alg:Alg.aead_alg) (v:flight s alg) (hash:H.hash) (fuel:nat)
  (expand:T.expand alg) (mac:Mac.mac) (out:G.receipt) (r:N.nodes) : Sc.resume =
  Trial.continuation (v.choose out r) hash fuel (v.start out r) expand mac

module Rep = Atlas.KeySchedule.ActivePairControllerReplay
module Router = Atlas.KeySchedule.ActiveFinishedRouter
module E = SSProve.Stopped
module Enc = Atlas.KeySchedule.Encoding
module Prefix = Atlas.KeySchedule.ActivePairIdealPrefix

let real_resume (#s:Type0) (#alg:Alg.aead_alg) (v:flight s alg) (hash:H.hash) (fuel:nat)
  (expand:T.expand alg) (mac:Mac.mac) (u y:nat) (raw:TLS13.Bytes.bytes) (out:G.receipt{out.issued == Some (y,raw)})
  (kc ks:R.answer) (key:Mac.word{key == Enc.decode (fst ks).TLS.Store.value})
  (step:E.handler TLS.Core.request TLS.Core.response TLS.Components.state) (st:TLS.Components.state) :
  Lemma (requires snd ks /\ (fst ks).TLS.Store.algorithm == Some TLS.Types.SHA256 /\ FStar.List.Tot.length (fst ks).TLS.Store.value == 256)
    (ensures (let r = N.make_nodes u y (Enc.from_bytes raw) [] in
      let p = Target.run (v.choose out r) hash (expand key T.RecordKey) (expand key T.RecordIV) fuel (v.start out r kc) in
      D.probability (E.run (C.resume u (program v hash fuel expand mac) out kc ks) step st) Rep.real_bit ==
        Router.run p F.step (Rep.recorded r kc ks) (mac (expand key T.Finished)) [])) =
  let r = N.make_nodes u y (Enc.from_bytes raw) [] in let go = program v hash fuel expand mac out r in
  let tag = mac (expand key T.Finished) in let store = Rep.recorded r kc ks in
  let p = Target.run (v.choose out r) hash (expand key T.RecordKey) (expand key T.RecordIV) fuel (v.start out r kc) in
  Rep.real_leaf r go kc ks step st;
  assert (go kc ks == Game.replay p tag []);
  assert (D.probability (E.run (go kc ks) F.step store) Prefix.bit ==
    D.probability (E.run (go kc ks) F.step store) Game.event) by (FStar.Tactics.trefl ());
  Game.exact p tag [] store

module HK = Atlas.KeySchedule.ActivePairHandshakeKeys
module Src = Atlas.KeySchedule.ActiveAuthBranches
module Mix = Atlas.KeySchedule.ActiveMixedRefresh
module X = Atlas.KeySchedule.X25519
module Mat = Atlas.KeySchedule.Derivations
module Focus = Atlas.KeySchedule.ActiveFocusedDH
module Plan = Atlas.KeySchedule.Plan
module Ex = Atlas.KeySchedule.DHExecution
module Receiving = Atlas.KeySchedule.ClientStartupReceiving

let issued_leaf (#s:Type0) (#alg:Alg.aead_alg) (v:flight s alg) (hash:H.hash) (fuel:nat)
  (expand:T.expand alg) (mac:Mac.mac) (pr:TLS.Crypto.primitives) (f:X.functions{X.realizes f}) (parse:TLS.Check.transcript)
  (src:Src.source) (ticks:pos) (ep:Mix.endpoint src ticks) (av cap:nat) (x:Alg.x25519_private)
  (draw:TLS13.Bytes.bytes_of_len 128) (out:G.receipt{out == G.native src ticks ep av cap (Some draw) /\ Some? out.issued}) :
  Lemma (let y = G.exponent draw in match f.shared x (f.public y),out.issued with
    | Some shared,Some (server,raw) ->
     let u = DH.encode (f.public x) in let args = Enc.from_bytes raw in
     let r = N.make_nodes u server args [] in let nodes = N.make_nodes u server args args in
     let m = Mat.atlas shared raw raw in let kc,ks = HK.answers nodes m in
     let key = Receiving.secret m.server_handshake in
     HK.leaf pr f parse src ticks ep av cap x (C.resume u (program v hash fuel expand mac)) Sel.miss (D.indicator Rep.real_bit) (Some draw) ==
       Router.run (Target.run (v.choose out r) hash (expand key T.RecordKey) (expand key T.RecordIV) fuel (v.start out r kc))
         F.step (Rep.recorded r kc ks) (mac (expand key T.Finished)) []
    | _ -> False) =
  let y = G.exponent draw in DH.honest_shared f x y;
  let u = DH.encode (f.public x) in let server,raw = Some?.v out.issued in let args = Enc.from_bytes raw in
  let nodes = N.make_nodes u server args args in let m = Mat.atlas (Some?.v (f.shared x (f.public y))) raw raw in
  let kc,ks = HK.answers nodes m in let st = Plan.finish pr (Ex.combined f x y) (N.handshake_witnesses nodes m) in
  Atlas.KeySchedule.AdaptiveExecution.answer_value (Plan.address nodes.server_handshake) {TLS.Store.value=m.server_handshake;honest=true};
  assert (out.issued == Some (server,raw));
  assert (snd ks /\ (fst ks).TLS.Store.algorithm == Some TLS.Types.SHA256 /\ FStar.List.Tot.length (fst ks).TLS.Store.value == 256);
  assert (Receiving.secret m.server_handshake == Enc.decode (fst ks).TLS.Store.value);
  real_resume v hash fuel expand mac u server raw out kc ks (Receiving.secret m.server_handshake) (Focus.step pr f parse) st

let wrap (#s:Type0) (#alg:Alg.aead_alg) (hash:H.hash) (fuel:nat) (expand:T.expand alg) (mac:Mac.mac)
  (arg:option (flight s alg)) : option C.flight =
  match arg with | None -> None | Some v ->
    Some {C.weight=v.weight; build=v.build; ready=v.ready; room=v.room; cap=v.cap; fuel=v.fuel; go=program v hash fuel expand mac}

let wait (#s:Type0) (#alg:Alg.aead_alg) (w:Start.receipt -> D.dist (option (flight s alg))) (hash:H.hash)
  (fuel:nat) (expand:T.expand alg) (mac:Mac.mac) (o:Start.receipt) =
  D.map (wrap #s #alg hash fuel expand mac) (w o)

let cost (fuel:nat) (label mac:real) = label +. of_int fuel *. (mac +. Mac.point)

let bounded_flight (#s:Type0) (#alg:Alg.aead_alg) (arg:option (flight s alg)) (hash:H.hash)
  (fuel:nat) (#queries:nat{queries == fuel+1}) (expand:T.expand alg{forall k l. expand k l == T.native alg k l}) (prf:P.hash{P.realizes prf})
  (mac:Mac.mac{Mac.realizes mac}) (label tag:real) :
  Lemma (requires P.prf prf 3 label /\ Mac.prf mac queries tag /\ 0.0R <=. cost fuel label tag)
    (ensures C.within (cost fuel label tag) (wrap hash fuel expand mac arg)) =
  match arg with | None -> () | Some v ->
      let one (out:G.receipt) (r:N.nodes) :
        Lemma (Gen.probability (Sc.ideal (Sc.client r) (Sc.server r) (program v hash fuel expand mac out r)) F.initial <=. cost fuel label tag) =
        Slots.initial ();
        Atlas.KeySchedule.ActivePairSimulatorTrial.security (Sc.client r) (Sc.server r) (Sc.identity r) alg
          (v.choose out r) hash fuel #queries (v.start out r) F.initial Slots.empty expand prf mac label tag in
      FStar.Classical.forall_intro_2 one

let supported (#s:Type0) (#alg:Alg.aead_alg) (w:Start.receipt -> D.dist (option (flight s alg))) (hash:H.hash)
  (fuel:nat) (#queries:nat{queries == fuel+1}) (expand:T.expand alg{forall k l. expand k l == T.native alg k l}) (prf:P.hash{P.realizes prf})
  (mac:Mac.mac{Mac.realizes mac}) (label tag:real) (o:Start.receipt) :
  Lemma (requires P.prf prf 3 label /\ Mac.prf mac queries tag /\ 0.0R <=. cost fuel label tag)
    (ensures D.supported (wait w hash fuel expand mac o) (C.within (cost fuel label tag))) =
  let each arg = bounded_flight #s #alg arg hash fuel #queries expand prf mac label tag in
  FStar.Classical.forall_intro each;
  D.supported_all (w o) (fun a -> C.within (cost fuel label tag) (wrap hash fuel expand mac a));
  D.supported_map (w o) (wrap #s #alg hash fuel expand mac) (C.within (cost fuel label tag))

let security (#s:Type0) (#alg:Alg.aead_alg) (w:Start.receipt -> D.dist (option (flight s alg))) (hash:H.hash)
  (fuel:nat) (#queries:nat{queries == fuel+1}) (expand:T.expand alg{forall k l. expand k l == T.native alg k l}) (prf:P.hash{P.realizes prf})
  (mac:Mac.mac{Mac.realizes mac}) (label tag:real) (m:V.model{Atlas.KeySchedule.X25519.realizes m.f})
  (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (hist:Atlas.KeySchedule.ActiveFocusedStartup.hist)
  (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function) (cfg:TLS13.Spec.StateMachine.connection_config)
  (pre:DR.stage -> Tot real) (entry sodh xtr xpd hash_cost endpoint_hash early outputs:real) :
  Lemma (requires (let prog = K.game policy hist p cfg (C.next (wait w hash fuel expand mac)) Sel.miss in let dh = DH.completion m.f in
    P.prf prf 3 label /\ Mac.prf mac queries tag /\ 0.0R <=. cost fuel label tag /\ 24 <= m.limit /\
    DR.assumptions m.pr m.parse dh 0 m.limit prog false pre /\
    (forall bit. RH.assumptions (RH.context m.pr m.parse dh 0 m.limit prog false bit) entry sodh xtr xpd hash_cost) /\
    (forall bit. ER.assumptions (RH.context m.pr m.parse dh 0 m.limit prog false bit) endpoint_hash early outputs)))
    (ensures (let prog = K.game policy hist p cfg (C.next (wait w hash fuel expand mac)) Sel.miss in
      D.probability (TLS.Check.observe m.pr m.parse (DH.completion m.f) TLS.Core.real_policy false 0 prog false) (fun b -> b) <=.
        cost fuel label tag +. ((DR.cost pre +. RH.chain_cost m.limit entry sodh xtr xpd hash_cost) +. (endpoint_hash +. (early +. outputs))))) =
  let each o = supported w hash fuel #queries expand prf mac label tag o in
  FStar.Classical.forall_intro each;
  C.supported m p cfg (wait w hash fuel expand mac) (cost fuel label tag);
  Hop.checked m 0 policy hist p cfg (C.next (wait w hash fuel expand mac)) (cost fuel label tag)
    pre entry sodh xtr xpd hash_cost endpoint_hash early outputs
