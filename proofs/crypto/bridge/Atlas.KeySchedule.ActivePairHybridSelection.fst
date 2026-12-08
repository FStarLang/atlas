module Atlas.KeySchedule.ActivePairHybridSelection

(* The hybrid twin of [ActivePairAdaptiveSelection]: the score of the
   shipped client's focused pair game [ActivePairHybridKeyGame.game] on
   the multi-group record is bounded by [c] when every flight the
   reduction may pick after the startup meets [at_flight]:

   - a hybrid flight ([v.hybrid]): for every server nonce and every server
     key whose encapsulation succeeds, the hybrid route on the honest pair
     (client group-28 address, server group-(30+client) response) scores
     at most [c] ([at_hybrid]; discharged by [ActivePairHybridRoute.hleaf]
     in [ActivePairHybridFlight]);
   - an X25519 flight: for every server nonce and X25519 server seed, the
     classical route on the client's X25519 share, over the state that also
     holds the client's hybrid exponent, scores at most [c]
     ([at_x25519]). *)

open FStar.Real
module HV = Atlas.KeySchedule.ActivePairHybridScore
module HR = Atlas.KeySchedule.ActivePairHybridRoute
module KG = Atlas.KeySchedule.ActivePairHybridKeyGame
module KT = Atlas.KeySchedule.ActivePairHybridKeyTurn
module HG = Atlas.KeySchedule.ActivePairHybridHelloGame
module HS = Atlas.KeySchedule.ActivePairHybridStartupGame
module HF = Atlas.KeySchedule.ActiveFocusedHybridStartup
module FR = Atlas.KeySchedule.ActiveFocusedHybridRefresh
module G = Atlas.KeySchedule.ActivePairHelloGame
module HK = Atlas.KeySchedule.ActivePairHandshakeKeys
module Sel = Atlas.KeySchedule.ActivePairAdaptiveSelection
module S = Atlas.KeySchedule.ActiveFocusedStartup
module R = Atlas.KeySchedule.ActiveFocusedRefresh
module P = Atlas.KeySchedule.ClientHelloSampling
module PD = Atlas.KeySchedule.ActivePairPrivateDH
module DX = Atlas.KeySchedule.DHExecution
module HDX = Atlas.KeySchedule.HybridDHExecution
module HSS = Atlas.KeySchedule.HybridServerShare
module MDH = Atlas.KeySchedule.MultiDH
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module KX = TLS13.Crypto.Kex.Spec
module CS = TLS13.Crypto.Spec
module SM = TLS13.Spec.StateMachine
module SC = Atlas.KeySchedule.SimulatorCongruence
module A = Atlas.KeySchedule.Adaptive
module F = TLS.OutputFunctionality
module Map = TLS.Mapping
module B = TLS.Components
module D = SSProve.Distribution
module O = SSProve.Oracle

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

let stopped (hm:HR.hmodel) (st:TLS.OutputSimulator.state) (store:F.state) :
  Lemma (HR.hscore hm Sel.miss st store == 0.0R) =
  HR.to_classical hm Sel.miss st store; Sel.stopped (HR.classical hm) st store

(* The client's state after the startup: its X25519 exponent, then its hybrid exponent. *)
let base (hm:HR.hmodel) (xs:PD.seed) (csk:K.client_private) : B.state =
  HDX.written_initiator hm.HR.f csk (DX.written hm.HR.f xs B.initial)

let at_hybrid (hm:HR.hmodel) (xs:PD.seed) (csk:K.client_private) (store:F.state) (c:real) (v:KG.flight) : prop =
  let client = hm.HR.f.X.kem.K.client_public csk in
  forall (r:FR.nonce) (ssk:K.server_private) (server:K.server_share).
    KX.kex_server_share CS.KexX25519MLKEM768 ssk client == Some server ==>
    HR.hscore hm (KT.hroute client (HG.hfinish v.KG.hbuild v.KG.ready v.KG.room v.KG.cap v.KG.fuel r
        (DH.response_encode client server)) v.KG.resume Sel.miss)
      (HR.pair_state hm (DX.written hm.HR.f xs B.initial) csk ssk server) store <=. c

let at_x25519 (hm:HR.hmodel) (xs:PD.seed) (csk:K.client_private) (store:F.state) (c:real) (v:KG.flight) : prop =
  forall (r:R.nonce) (server:PD.seed).
    let x = DH.encode (hm.HR.f.X.public xs) in let y = DH.encode (hm.HR.f.X.public server) in
    HR.hscore hm (HK.route x (G.finish v.KG.build v.KG.ready v.KG.room v.KG.cap v.KG.fuel r y) v.KG.resume Sel.miss)
      (Map.initial,DX.written hm.HR.f server (base hm xs csk)) store <=. c

let at_flight (#n:nat) (hm:HR.hmodel) (xs:PD.seed) (csk:K.client_private) (store:F.state) (c:real)
  (arg:option (KG.limited n)) : prop =
  match arg with | None -> True | Some v ->
    if v.KG.hybrid then at_hybrid hm xs csk store c v else at_x25519 hm xs csk store c v

let pick (#n:nat) (hm:HR.hmodel{X.realizes hm.HR.f}) (xs:PD.seed) (csk:K.client_private) (store:F.state)
  (c:real{0.0R <=. c}) (arg:option (KG.limited n){at_flight hm xs csk store c arg}) :
  Lemma (HR.hscore hm (KG.pick #n (DH.encode (hm.HR.f.X.public xs)) (hm.HR.f.X.kem.K.client_public csk) Sel.miss arg)
    (Map.initial,base hm xs csk) store <=. c) =
  let x = DH.encode (hm.HR.f.X.public xs) in let client = hm.HR.f.X.kem.K.client_public csk in
  let s = base hm xs csk in
  stopped hm (Map.initial,s) store;
  match arg with | None -> () | Some v ->
  if v.KG.hybrid then begin
    HSS.honest_initiator hm.HR.f csk;
    let k = KT.hsent v.KG.hbuild v.KG.ready v.KG.room v.KG.cap v.KG.fuel client v.KG.resume Sel.miss in
    let law (r:FR.nonce) (aux:FR.aux) (ssk:K.server_private) (server:K.server_share) :
      Lemma (requires KX.kex_server_share CS.KexX25519MLKEM768 ssk client == Some server)
        (ensures HR.hscore hm (k r (DH.response_encode client server) aux)
          (Map.initial,TLS.MappingCorrespondence.write_exponent s (DH.response_encode client server) (DH.encode_bytes ssk))
          store <=. c) =
      let pk = DH.response_encode client server in
      assert (KT.hsent v.KG.hbuild v.KG.ready v.KG.room v.KG.cap v.KG.fuel (hm.HR.f.X.kem.K.client_public csk) v.KG.resume Sel.miss
          r (DH.response_encode (hm.HR.f.X.kem.K.client_public csk) server) aux ==
        KT.hroute (hm.HR.f.X.kem.K.client_public csk) (HG.hfinish v.KG.hbuild v.KG.ready v.KG.room v.KG.cap v.KG.fuel r
          (DH.response_encode (hm.HR.f.X.kem.K.client_public csk) server)) v.KG.resume Sel.miss) by (FStar.Tactics.norm [delta_only [`%KT.hsent]]; FStar.Tactics.trefl ());
      assert (HR.pair_state hm (DX.written hm.HR.f xs B.initial) csk ssk server ==
        (Map.initial,TLS.MappingCorrespondence.write_exponent (HDX.written_initiator hm.HR.f csk (DX.written hm.HR.f xs B.initial))
          (DH.response_encode (hm.HR.f.X.kem.K.client_public csk) server) (DH.encode_bytes ssk)))
        by (FStar.Tactics.norm [delta_only [`%HR.pair_state; `%HDX.pair_written_at; `%HDX.response]];
            FStar.Tactics.trefl ()) in
    HV.refresh_hybrid hm v.KG.weight Sel.miss client k Map.initial s store c law
  end else begin
    let k = HK.sent v.KG.build v.KG.ready v.KG.room v.KG.cap v.KG.fuel x v.KG.resume Sel.miss in
    let law (r:R.nonce) (server:PD.seed) (aux:R.aux) :
      Lemma (HR.hscore hm (k r (DH.encode (hm.HR.f.X.public server)) aux) (Map.initial,DX.written hm.HR.f server s) store <=. c) = () in
    HV.refresh29 hm v.KG.weight Sel.miss k Map.initial s store c law
  end

let supported (#n:nat) (hm:HR.hmodel) (p:P.p256_public_function) (cfg:SM.connection_config)
  (next:KG.bounded_wait n) (store:F.state) (c:real) : prop =
  forall (r xs aux:PD.seed) (csk:K.client_private).
    let receipt = HS.hissued p cfg (Some r) (Some (DH.encode (hm.HR.f.X.public xs))) (Some aux) (Some (HDX.client_pub hm.HR.f csk)) in
    D.supported (next receipt) (at_flight hm xs csk store c)

let game (#n:nat) (hm:HR.hmodel{X.realizes hm.HR.f}) (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (h:S.hist)
  (p:P.p256_public_function) (cfg:SM.connection_config) (next:KG.bounded_wait n)
  (store:F.state) (c:real{0.0R <=. c}) :
  Lemma (requires supported hm p cfg next store c)
    (ensures HR.hscore hm (KG.game policy h p cfg next Sel.miss) (Map.initial,B.initial) store <=. c) =
  let k = KG.started p cfg next Sel.miss in
  let law (r x aux:S.draw) (hc:HF.hdraw) :
    Lemma (HR.hscore hm (k r (S.pk hm.HR.f x) aux (HF.hpk hm.HR.f hc))
      (Map.initial,HF.hstate hm.HR.f (S.state hm.HR.f B.initial x) hc) store <=. c) =
    match r,x,aux,hc with
    | Some _,Some xs,Some _,Some csk ->
      let public = DH.encode (hm.HR.f.X.public xs) in
      let client = hm.HR.f.X.kem.K.client_public csk in
      let s = base hm xs csk in
      MDH.encode_roundtrip client;
      assert (DH.decode_n 1216 (HDX.client_pub hm.HR.f csk) == client);
      let receipt = HS.hissued p cfg r (Some public) aux (Some (HDX.client_pub hm.HR.f csk)) in
      let d = next receipt in let pred = at_flight #n hm xs csk store c in
      let bounded = fun v -> HR.hscore hm (KG.pick #n public client Sel.miss v) (Map.initial,s) store <=. c in
      let each (v:option (KG.limited n){pred v}) : Lemma (bounded v) = pick hm xs csk store c v in
      FStar.Classical.forall_intro each;
      D.supported_mono d pred bounded;
      HV.sampled hm d (KG.pick #n public client Sel.miss) (Map.initial,s) store c
    | _,_,_,_ -> stopped hm (Map.initial,HF.hstate hm.HR.f (S.state hm.HR.f B.initial x) hc) store in
  HV.startup hm policy h k Map.initial B.initial store c law
