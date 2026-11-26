module Atlas.KeySchedule.ActivePairAdaptiveSelection

open FStar.Real
module V = Atlas.KeySchedule.ActivePairAdaptiveScore
module S = Atlas.KeySchedule.ActiveFocusedStartup
module R = Atlas.KeySchedule.ActiveFocusedRefresh
module G = Atlas.KeySchedule.ActivePairHelloGame
module K = Atlas.KeySchedule.ActivePairKeyGame
module HK = Atlas.KeySchedule.ActivePairHandshakeKeys
module Start = Atlas.KeySchedule.ActivePairStartupGame
module P = Atlas.KeySchedule.ClientHelloSampling
module PD = Atlas.KeySchedule.ActivePairPrivateDH
module DX = Atlas.KeySchedule.DHExecution
module DH = Atlas.KeySchedule.DH
module A = Atlas.KeySchedule.Adaptive
module F = TLS.OutputFunctionality
module Map = TLS.Mapping
module B = TLS.Components
module D = SSProve.Distribution
module O = SSProve.Oracle

#set-options "--z3rlimit 10"

let miss : A.code = O.Ret false
let stopped (m:V.model) (st:TLS.OutputSimulator.state) (store:F.state) :
  Lemma (V.score m miss st store == 0.0R) = ()

let at_flight (#n:nat) (m:V.model) (client:PD.seed) (store:F.state) (c:real) (arg:option (K.limited n)) =
  match arg with | None -> True | Some v ->
    forall (r:R.nonce) (server:PD.seed).
      let x = DH.encode (m.f.public client) in let y = DH.encode (m.f.public server) in
      let out = G.finish v.build v.ready v.room v.cap v.fuel r y in
      let st = Map.initial,DX.written m.f server (DX.written m.f client B.initial) in
      V.score m (HK.route x out v.resume miss) st store <=. c

let pick (#n:nat) (m:V.model) (client:PD.seed) (store:F.state) (c:real{0.0R <=. c})
  (arg:option (K.limited n){at_flight m client store c arg}) :
  Lemma (let x = DH.encode (m.f.public client) in let s = DX.written m.f client B.initial in
    V.score m (K.pick #n x miss arg) (Map.initial,s) store <=. c) =
  let x = DH.encode (m.f.public client) in let s = DX.written m.f client B.initial in
  stopped m (Map.initial,s) store;
  match arg with | None -> () | Some v ->
    let k = HK.sent v.build v.ready v.room v.cap v.fuel x v.resume miss in
    let law (r:R.nonce) (server:PD.seed) (aux:R.aux) :
      Lemma (let y = DH.encode (m.f.public server) in
        V.score m (k r y aux) (Map.initial,DX.written m.f server s) store <=. c) = () in
    V.refresh m v.weight miss k Map.initial s store c law

let supported (#n:nat) (m:V.model) (p:P.p256_public_function) (cfg:TLS13.Spec.StateMachine.connection_config)
  (next:K.bounded_wait n) (store:F.state) (c:real) =
  forall (r client aux:PD.seed). let x = DH.encode (m.f.public client) in
    let receipt = Start.issued p cfg (Some r) (Some x) (Some aux) in
    D.supported (next receipt) (at_flight m client store c)

let game (#n:nat) (m:V.model) (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (h:S.hist)
  (p:P.p256_public_function) (cfg:TLS13.Spec.StateMachine.connection_config) (next:K.bounded_wait n)
  (store:F.state) (c:real{0.0R <=. c}) :
  Lemma (requires supported m p cfg next store c)
    (ensures V.score m (K.game policy h p cfg next miss) (Map.initial,B.initial) store <=. c) =
  let k = K.started p cfg next miss in
  let law (r x aux:S.draw) : Lemma (V.score m (k r (S.pk m.f x) aux) (Map.initial,S.state m.f B.initial x) store <=. c) =
    match r,x,aux with | Some first,Some client,Some last ->
      let public = DH.encode (m.f.public client) in let pk = Some public in
      let s = DX.written m.f client B.initial in let receipt = Start.issued p cfg r pk aux in
      let d = next receipt in let pred = at_flight #n m client store c in
      let bounded = fun v -> V.score m (K.pick #n public miss v) (Map.initial,s) store <=. c in
      let each (v:option (K.limited n){pred v}) : Lemma (bounded v) = pick m client store c v in
      FStar.Classical.forall_intro each;
      D.supported_mono d pred bounded;
      V.sampled m d (K.pick #n public miss) (Map.initial,s) store c
    | _,_,_ -> stopped m (Map.initial,S.state m.f B.initial x) store in
  V.startup m policy h k Map.initial B.initial store c law
