module Atlas.KeySchedule.ActivePairKeyGame

open FStar.Real
module A = Atlas.KeySchedule.Adaptive
module K = Atlas.KeySchedule.ActivePairHandshakeKeys
module S = Atlas.KeySchedule.ActiveFocusedStartup
module Start = Atlas.KeySchedule.ActivePairStartupGame
module G = Atlas.KeySchedule.ActivePairHelloGame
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
module DH = Atlas.KeySchedule.DH

noeq type flight = {weight:D.weight; build:G.builder; ready:bool; room:bool; cap:nat; fuel:pos;
              resume:K.resume}

// A distribution-selected continuation may only contain bounded programs
// on its support, but QueryBound ranges over all syntactic responses.
// Carry the bound in the type of every selectable flight instead.
type limited (n:nat) = v:flight{forall o a b. Q.bounded (v.resume o a b) n}
type bounded_wait (n:nat) = Start.receipt -> D.dist (option (limited n))

let pick (#n:nat) (client:nat) (miss:A.code) (v:option (limited n)) =
  match v with | None -> miss | Some arg ->
  K.turn arg.weight arg.build arg.ready arg.room arg.cap arg.fuel client arg.resume miss

let started (#n:nat) (p:P.p256_public_function) (cfg:CS.connection_config) (next:bounded_wait n) (miss:A.code)
  (r:S.draw) (pk:option nat) (aux:S.draw) : A.code =
  match r,pk,aux with
  | Some _,Some client,Some _ ->
    O.bind (O.sample (next (Start.issued p cfg r pk aux))) (pick #n client miss)
  | _,_,_ -> miss

let game (#n:nat) (policy:R.failure_policy) (h:S.hist) (p:P.p256_public_function) (cfg:CS.connection_config)
  (next:bounded_wait n) (miss:A.code) = S.startup policy h (started p cfg next miss)

let budget (n:nat) (policy:R.failure_policy) (h:S.hist) (p:P.p256_public_function) (cfg:CS.connection_config)
  (next:bounded_wait n) (miss:A.code{Q.bounded miss n}) :
  Lemma (Q.bounded (game policy h p cfg next miss) (n+12)) =
  Q.monotone miss n (n+11);
  let each (r:S.draw) (pk:option nat) (aux:S.draw) : Lemma (Q.bounded (started p cfg next miss r pk aux) (n+11)) =
    match r,pk,aux with
    | Some _,Some client,Some _ ->
      let one (v:option (limited n)) : Lemma (Q.bounded (pick #n client miss v) (n+11)) =
        match v with | None -> () | Some v ->
        K.budget v.weight v.build v.ready v.room v.cap v.fuel client v.resume miss n in
      FStar.Classical.forall_intro one;
      let d = next (Start.issued p cfg r pk aux) in
      Atlas.KeySchedule.ActiveTrafficFinished.no_calls #Core.request #Core.response d;
      Q.bind (O.sample d) (pick #n client miss) 0 (n+11)
    | _,_,_ -> () in
  FStar.Classical.forall_intro_3 each;
  S.budget policy h (started p cfg next miss) (n+11)

let security (pr:TLS.Crypto.primitives) (f:X.functions{X.realizes f}) (parse:Check.transcript)
  (n limit:nat) (policy:R.failure_policy) (h:S.hist) (p:P.p256_public_function) (cfg:CS.connection_config)
  (next:bounded_wait n) (miss:A.code{Q.bounded miss n}) (on_win:bool)
  (pre:DR.stage -> Tot real) (entry sodh xtr xpd hash endpoint_hash early outputs:real) :
  Lemma (requires (let prog = game policy h p cfg next miss in let dh = DH.completion f in
    2*(n+12) <= limit /\ DR.assumptions pr parse dh 0 limit prog on_win pre /\
    (forall bit. RH.assumptions (RH.context pr parse dh 0 limit prog on_win bit) entry sodh xtr xpd hash) /\
    (forall bit. ER.assumptions (RH.context pr parse dh 0 limit prog on_win bit) endpoint_hash early outputs)))
    (ensures (let prog = game policy h p cfg next miss in let dh = DH.completion f in
      SSProve.Game.indistinguishable (Check.observe pr parse dh Core.real_policy false 0 prog on_win)
        (TLS.OutputSimulator.observe pr dh 0 limit parse prog on_win) (fun b -> b)
        ((DR.cost pre +. RH.chain_cost limit entry sodh xtr xpd hash) +. (endpoint_hash +. (early +. outputs))))) =
  budget n policy h p cfg next miss;
  TLS.Security.bound pr parse (DH.completion f) 0 limit (n+12) (game policy h p cfg next miss) on_win
    pre entry sodh xtr xpd hash endpoint_hash early outputs
