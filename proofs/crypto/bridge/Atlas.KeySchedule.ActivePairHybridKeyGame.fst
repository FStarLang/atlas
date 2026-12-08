module Atlas.KeySchedule.ActivePairHybridKeyGame

(* The hybrid twin of [ActivePairKeyGame]: the focused pair game for the
   shipped client, which offers X25519MLKEM768 (and X25519).

   The client startup is [ActiveFocusedHybridStartup] (Core Generate 29 for
   the X25519 exponent, Core Generate 28 for the 96-byte hybrid seed).  The
   server's flight, chosen by the reduction from the startup receipt, either
   selects X25519 ([ActivePairHandshakeKeys.turn] on the X25519 share) or
   X25519MLKEM768 ([ActivePairHybridKeyTurn.hturn] on the hybrid share: Core
   Generate (30 + client) and Combine).

   [security]: the game is a bounded Core program, so [TLS.Security.bound]
   applies with the multi-group record [DH.record f f.kem pq]: at
   [pq = false] ([DH.completion f], X25519 and KEM pairs trusted) for every
   negotiated session, at [pq = true] ([DH.pq_completion f]) for
   hybrid-negotiated sessions (see [HybridStepTransfer]). *)

open FStar.Real
module A = Atlas.KeySchedule.Adaptive
module K = Atlas.KeySchedule.ActivePairHandshakeKeys
module KT = Atlas.KeySchedule.ActivePairHybridKeyTurn
module HF = Atlas.KeySchedule.ActiveFocusedHybridStartup
module F = Atlas.KeySchedule.ActiveFocusedStartup
module HS = Atlas.KeySchedule.ActivePairHybridStartupGame
module G = Atlas.KeySchedule.ActivePairHelloGame
module HG = Atlas.KeySchedule.ActivePairHybridHelloGame
module R = Atlas.KeySchedule.RandomTrace
module P = Atlas.KeySchedule.ClientHelloSampling
module CS = TLS13.Spec.StateMachine
module D = SSProve.Distribution
module Q = SSProve.QueryBound
module O = SSProve.Oracle
module Core = TLS.Core
module Check = TLS.Check
module DR = TLS.DPatternReduction
module RH = TLS.RealHybrid
module ER = TLS.EndpointReduction
module X = Atlas.KeySchedule.X25519
module HKX = Atlas.KeySchedule.HybridKEX
module DH = Atlas.KeySchedule.DH

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

(* The server's flight: [hybrid] selects X25519MLKEM768. *)
noeq type flight = {weight:D.weight; hybrid:bool; build:G.builder; hbuild:HG.hbuilder;
  ready:bool; room:bool; cap:nat; fuel:pos; resume:K.resume}

type limited (n:nat) = v:flight{forall o a b. Q.bounded (v.resume o a b) n}
type bounded_wait (n:nat) = HS.receipt -> D.dist (option (limited n))

let pick (#n:nat) (client:nat) (hclient:HKX.client_share) (miss:A.code) (v:option (limited n)) : A.code =
  match v with | None -> miss | Some arg ->
  if arg.hybrid then KT.hturn arg.weight arg.hbuild arg.ready arg.room arg.cap arg.fuel hclient arg.resume miss
  else K.turn arg.weight arg.build arg.ready arg.room arg.cap arg.fuel client arg.resume miss

let started (#n:nat) (p:P.p256_public_function) (cfg:CS.connection_config) (next:bounded_wait n) (miss:A.code)
  (r:F.draw) (pk:option nat) (aux:F.draw) (c:option nat) : A.code =
  match r,pk,aux,c with
  | Some _,Some client,Some _,Some hc ->
    O.bind (O.sample (next (HS.hissued p cfg r pk aux c))) (pick #n client (DH.decode_n 1216 hc) miss)
  | _,_,_,_ -> miss

let game (#n:nat) (policy:R.failure_policy) (h:F.hist) (p:P.p256_public_function) (cfg:CS.connection_config)
  (next:bounded_wait n) (miss:A.code) = HF.startup policy h (started p cfg next miss)

let budget (n:nat) (policy:R.failure_policy) (h:F.hist) (p:P.p256_public_function) (cfg:CS.connection_config)
  (next:bounded_wait n) (miss:A.code{Q.bounded miss n}) :
  Lemma (Q.bounded (game policy h p cfg next miss) (n+13)) =
  Q.monotone miss n (n+11);
  let each (r:F.draw) (pk:option nat) (aux:F.draw) (c:option nat) :
    Lemma (Q.bounded (started p cfg next miss r pk aux c) (n+11)) =
    match r,pk,aux,c with
    | Some _,Some client,Some _,Some hc ->
      let hclient = DH.decode_n 1216 hc in
      let one (v:option (limited n)) : Lemma (Q.bounded (pick #n client hclient miss v) (n+11)) =
        match v with | None -> () | Some v ->
        if v.hybrid then KT.hbudget v.weight v.hbuild v.ready v.room v.cap v.fuel hclient v.resume miss n
        else K.budget v.weight v.build v.ready v.room v.cap v.fuel client v.resume miss n in
      FStar.Classical.forall_intro one;
      let d = next (HS.hissued p cfg r pk aux c) in
      Atlas.KeySchedule.ActiveTrafficFinished.no_calls #Core.request #Core.response d;
      Q.bind (O.sample d) (pick #n client hclient miss) 0 (n+11)
    | _,_,_,_ -> () in
  FStar.Classical.forall_intro_4 each;
  HF.budget policy h (started p cfg next miss) (n+11)

let security (pr:TLS.Crypto.primitives) (f:X.functions{X.realizes f}) (pq:bool) (parse:Check.transcript)
  (n limit:nat) (policy:R.failure_policy) (h:F.hist) (p:P.p256_public_function) (cfg:CS.connection_config)
  (next:bounded_wait n) (miss:A.code{Q.bounded miss n}) (on_win:bool)
  (pre:DR.stage -> Tot real) (entry sodh xtr xpd hash endpoint_hash early outputs:real) :
  Lemma (requires (let prog = game policy h p cfg next miss in let dh = DH.record f f.X.kem pq in
    2*(n+13) <= limit /\ DR.assumptions pr parse dh 0 limit prog on_win pre /\
    (forall bit. RH.assumptions (RH.context pr parse dh 0 limit prog on_win bit) entry sodh xtr xpd hash) /\
    (forall bit. ER.assumptions (RH.context pr parse dh 0 limit prog on_win bit) endpoint_hash early outputs)))
    (ensures (let prog = game policy h p cfg next miss in let dh = DH.record f f.X.kem pq in
      SSProve.Game.indistinguishable (Check.observe pr parse dh Core.real_policy false 0 prog on_win)
        (TLS.OutputSimulator.observe pr dh 0 limit parse prog on_win) (fun b -> b)
        ((DR.cost pre +. RH.chain_cost limit entry sodh xtr xpd hash) +. (endpoint_hash +. (early +. outputs))))) =
  budget n policy h p cfg next miss;
  TLS.Security.bound pr parse (DH.record f f.X.kem pq) 0 limit (n+13) (game policy h p cfg next miss) on_win
    pre entry sodh xtr xpd hash endpoint_hash early outputs
