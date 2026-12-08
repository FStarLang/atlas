module Atlas.KeySchedule.ActivePairHybridFlight

(* The hybrid twin of [ActivePairAdaptiveFlight]: a hybrid flight whose
   continuation issues no Core calls and meets the classical per-transcript
   obligation ([hobligation], the [ActivePairAdaptiveFlight.obligation] of
   the hybrid ServerHello receipt [HG.hfinish]) meets
   [ActivePairHybridSelection.at_hybrid]: the classical
   [ActivePairAdaptiveReads.bound] gives [ActivePairAdaptiveRoute.at_keys]
   for the hybrid pair, and [ActivePairHybridRoute.hleaf] lifts it to the
   multi-group record (at any [pq]).  X25519 flights keep the obligation
   [at_x25519]. *)

open FStar.Real
module HR = Atlas.KeySchedule.ActivePairHybridRoute
module HSel = Atlas.KeySchedule.ActivePairHybridSelection
module KG = Atlas.KeySchedule.ActivePairHybridKeyGame
module HG = Atlas.KeySchedule.ActivePairHybridHelloGame
module HS = Atlas.KeySchedule.ActivePairHybridStartupGame
module V = Atlas.KeySchedule.ActivePairAdaptiveScore
module Route = Atlas.KeySchedule.ActivePairAdaptiveRoute
module Reads = Atlas.KeySchedule.ActivePairAdaptiveReads
module Private = Atlas.KeySchedule.ActivePairPrivatePrefix
module Gen = Atlas.KeySchedule.ActivePairPrivateGenerate
module FR = Atlas.KeySchedule.ActiveFocusedHybridRefresh
module P = Atlas.KeySchedule.ClientHelloSampling
module PD = Atlas.KeySchedule.ActivePairPrivateDH
module DX = Atlas.KeySchedule.DHExecution
module HDX = Atlas.KeySchedule.HybridDHExecution
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module KX = TLS13.Crypto.Kex.Spec
module CS = TLS13.Crypto.Spec
module SM = TLS13.Spec.StateMachine
module N = Atlas.KeySchedule.NoPSKExecution
module Enc = Atlas.KeySchedule.Encoding
module F = TLS.OutputFunctionality
module B = TLS.Components
module D = SSProve.Distribution
module Q = SSProve.QueryBound

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

let hobligation (hm:HR.hmodel) (x:nat) (cost:real) (v:KG.flight) : prop =
  forall (random:FR.nonce) (y:nat).
    let out = HG.hfinish v.KG.hbuild v.KG.ready v.KG.room v.KG.cap v.KG.fuel random y in
    match out.Atlas.KeySchedule.ActivePairHelloGame.issued with | None -> True | Some (_,raw) ->
      let b = Enc.from_bytes raw in
      Gen.matches hm.HR.parse x y b ==> Reads.after_reads (HR.classical hm) (N.make_nodes x y b []) v.KG.resume out F.initial cost

let obligation (hm:HR.hmodel) (xs:PD.seed) (csk:K.client_private) (cost:real) (arg:option (KG.limited 0)) : prop =
  match arg with | None -> True | Some v ->
    if v.KG.hybrid then hobligation hm (HDX.client_pub hm.HR.f csk) cost v
    else HSel.at_x25519 hm xs csk F.initial cost v

let hybrid (hm:HR.hmodel{X.realizes hm.HR.f}) (xs:PD.seed) (csk:K.client_private) (cost:real{0.0R <=. cost})
  (v:KG.limited 0{hobligation hm (HDX.client_pub hm.HR.f csk) cost v}) :
  Lemma (HSel.at_hybrid hm xs csk F.initial cost v) =
  let m = HR.classical hm in
  let x = HDX.client_pub hm.HR.f csk in
  let client = hm.HR.f.X.kem.K.client_public csk in
  let s0 = DX.written hm.HR.f xs B.initial in
  assert (HDX.clean s0);
  let one (r:FR.nonce) (ssk:K.server_private) (server:K.server_share) :
    Lemma (requires KX.kex_server_share CS.KexX25519MLKEM768 ssk client == Some server)
      (ensures HR.hscore hm (Atlas.KeySchedule.ActivePairHybridKeyTurn.hroute client
          (HG.hfinish v.KG.hbuild v.KG.ready v.KG.room v.KG.cap v.KG.fuel r (DH.response_encode client server))
          v.KG.resume Atlas.KeySchedule.ActivePairAdaptiveSelection.miss)
        (HR.pair_state hm s0 csk ssk server) F.initial <=. cost) =
    let y = HDX.response hm.HR.f csk server in
    let out = HG.hfinish v.KG.hbuild v.KG.ready v.KG.room v.KG.cap v.KG.fuel r y in
    (match out.Atlas.KeySchedule.ActivePairHelloGame.issued with | None -> () | Some (pk,raw) ->
      assert (pk == y);
      let b = Enc.from_bytes raw in let nodes = N.make_nodes x y b [] in
      assert (Gen.matches hm.HR.parse x y b ==> Reads.after_reads m nodes v.KG.resume out F.initial cost);
      let bound (st:TLS.OutputSimulator.state{Private.honest nodes () st}) :
        Lemma (V.score m (Route.tail nodes out v.KG.resume ()) st F.initial <=. cost) =
        Reads.bound m x y b nodes v.KG.resume out st F.initial cost in
      FStar.Classical.forall_intro bound);
    let plain (a b:Atlas.KeySchedule.Adaptive.answer) :
      Lemma (SSProve.Access.uses (v.KG.resume out a b) Atlas.KeySchedule.SimulatorCongruence.plain) =
      HR.bounded_plain (v.KG.resume out a b) in
    FStar.Classical.forall_intro_2 plain;
    HR.hleaf hm s0 csk ssk server out v.KG.resume F.initial cost in
  let each (r:FR.nonce) (ssk:K.server_private) (server:K.server_share) :
    Lemma (KX.kex_server_share CS.KexX25519MLKEM768 ssk client == Some server ==>
      HR.hscore hm (Atlas.KeySchedule.ActivePairHybridKeyTurn.hroute client
          (HG.hfinish v.KG.hbuild v.KG.ready v.KG.room v.KG.cap v.KG.fuel r (DH.response_encode client server))
          v.KG.resume Atlas.KeySchedule.ActivePairAdaptiveSelection.miss)
        (HR.pair_state hm s0 csk ssk server) F.initial <=. cost) =
    FStar.Classical.move_requires (one r ssk) server in
  FStar.Classical.forall_intro_3 each

let flight (hm:HR.hmodel{X.realizes hm.HR.f}) (xs:PD.seed) (csk:K.client_private) (cost:real{0.0R <=. cost})
  (arg:option (KG.limited 0){obligation hm xs csk cost arg}) :
  Lemma (HSel.at_flight hm xs csk F.initial cost arg) =
  match arg with | None -> () | Some v -> if v.KG.hybrid then hybrid hm xs csk cost v else ()

let selection (hm:HR.hmodel{X.realizes hm.HR.f}) (p:P.p256_public_function) (cfg:SM.connection_config)
  (next:KG.bounded_wait 0) (cost:real{0.0R <=. cost}) :
  Lemma (requires forall (r xs aux:PD.seed) (csk:K.client_private).
      D.supported (next (HS.hissued p cfg (Some r) (Some (DH.encode (hm.HR.f.X.public xs))) (Some aux)
        (Some (HDX.client_pub hm.HR.f csk)))) (obligation hm xs csk cost))
    (ensures HSel.supported hm p cfg next F.initial cost) =
  let one (r xs aux:PD.seed) (csk:K.client_private) :
    Lemma (D.supported (next (HS.hissued p cfg (Some r) (Some (DH.encode (hm.HR.f.X.public xs))) (Some aux)
        (Some (HDX.client_pub hm.HR.f csk)))) (HSel.at_flight hm xs csk F.initial cost)) =
    let d = next (HS.hissued p cfg (Some r) (Some (DH.encode (hm.HR.f.X.public xs))) (Some aux)
      (Some (HDX.client_pub hm.HR.f csk))) in
    let sub (a:option (KG.limited 0){obligation hm xs csk cost a}) : Lemma (HSel.at_flight hm xs csk F.initial cost a) =
      flight hm xs csk cost a in
    FStar.Classical.forall_intro sub;
    D.supported_mono d (obligation hm xs csk cost) (HSel.at_flight hm xs csk F.initial cost) in
  FStar.Classical.forall_intro_4 one
