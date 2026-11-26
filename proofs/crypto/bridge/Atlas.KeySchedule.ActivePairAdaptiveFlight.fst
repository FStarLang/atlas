module Atlas.KeySchedule.ActivePairAdaptiveFlight

open FStar.Real
module V = Atlas.KeySchedule.ActivePairAdaptiveScore
module Sel = Atlas.KeySchedule.ActivePairAdaptiveSelection
module Route = Atlas.KeySchedule.ActivePairAdaptiveRoute
module Reads = Atlas.KeySchedule.ActivePairAdaptiveReads
module Private = Atlas.KeySchedule.ActivePairPrivatePrefix
module Gen = Atlas.KeySchedule.ActivePairPrivateGenerate
module G = Atlas.KeySchedule.ActivePairHelloGame
module R = Atlas.KeySchedule.ActiveFocusedRefresh
module K = Atlas.KeySchedule.ActivePairKeyGame
module PD = Atlas.KeySchedule.ActivePairPrivateDH
module DH = Atlas.KeySchedule.DH
module N = Atlas.KeySchedule.NoPSKExecution
module Enc = Atlas.KeySchedule.Encoding
module F = TLS.OutputFunctionality
module D = SSProve.Distribution

#set-options "--z3rlimit 10"

let obligation (#n:nat) (m:V.model) (x:nat) (cost:real) (arg:option (K.limited n)) =
  match arg with | None -> True | Some v ->
    forall (random:R.nonce) (y:nat).
      let out = G.finish v.build v.ready v.room v.cap v.fuel random y in
      match out.issued with | None -> True | Some (_,raw) ->
        let b = Enc.from_bytes raw in
        Gen.matches m.parse x y b ==> Reads.after_reads m (N.make_nodes x y b []) v.resume out F.initial cost

let flight (#n:nat) (m:V.model{Atlas.KeySchedule.X25519.realizes m.f})
  (client:PD.seed) (cost:real{0.0R <=. cost})
  (arg:option (K.limited n){obligation m (DH.encode (m.f.public client)) cost arg}) :
  Lemma (Sel.at_flight m client F.initial cost arg) =
  let x = DH.encode (m.f.public client) in
  match arg with | None -> () | Some v ->
  let one (random:R.nonce) (server:PD.seed) :
    Lemma (let y = DH.encode (m.f.public server) in
      let out = G.finish v.build v.ready v.room v.cap v.fuel random y in
      let st = TLS.Mapping.initial,Atlas.KeySchedule.DHExecution.written m.f server
        (Atlas.KeySchedule.DHExecution.written m.f client TLS.Components.initial) in
      V.score m (Atlas.KeySchedule.ActivePairHandshakeKeys.route x out v.resume Sel.miss) st F.initial <=. cost) =
    let y = DH.encode (m.f.public server) in let out = G.finish v.build v.ready v.room v.cap v.fuel random y in
    (match out.issued with | None -> () | Some (pk,raw) ->
      assert (pk == y);
      let b = Enc.from_bytes raw in let r = N.make_nodes x y b [] in
      assert (Gen.matches m.parse x y b ==> Reads.after_reads m r v.resume out F.initial cost);
      let bound (st:TLS.OutputSimulator.state{Private.honest r () st}) :
        Lemma (V.score m (Route.tail r out v.resume ()) st F.initial <=. cost) =
        Reads.bound m x y b r v.resume out st F.initial cost in
      FStar.Classical.forall_intro bound);
    Route.leaf m client server out v.resume F.initial cost in
  FStar.Classical.forall_intro_2 one

let selection (#n:nat) (m:V.model{Atlas.KeySchedule.X25519.realizes m.f})
  (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function) (cfg:TLS13.Spec.StateMachine.connection_config)
  (next:K.bounded_wait n) (cost:real{0.0R <=. cost}) :
  Lemma (requires forall (r client aux:PD.seed). let x = DH.encode (m.f.public client) in
    D.supported (next (Atlas.KeySchedule.ActivePairStartupGame.issued p cfg (Some r) (Some x) (Some aux)))
      (obligation #n m x cost))
    (ensures Sel.supported m p cfg next F.initial cost) =
  let one (r client aux:PD.seed) :
    Lemma (let x = DH.encode (m.f.public client) in
      D.supported (next (Atlas.KeySchedule.ActivePairStartupGame.issued p cfg (Some r) (Some x) (Some aux)))
        (Sel.at_flight #n m client F.initial cost)) =
    let x = DH.encode (m.f.public client) in
    let d = next (Atlas.KeySchedule.ActivePairStartupGame.issued p cfg (Some r) (Some x) (Some aux)) in
    let sub (a:option (K.limited n){obligation m x cost a}) : Lemma (Sel.at_flight m client F.initial cost a) =
      flight m client cost a in
    FStar.Classical.forall_intro sub;
    D.supported_mono d (obligation #n m x cost) (Sel.at_flight #n m client F.initial cost) in
  FStar.Classical.forall_intro_3 one
