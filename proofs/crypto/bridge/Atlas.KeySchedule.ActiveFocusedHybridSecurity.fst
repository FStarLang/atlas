module Atlas.KeySchedule.ActiveFocusedHybridSecurity

(* [ActiveFocusedSecurity] for the hybrid focused session
   ([ActiveFocusedHybridDH.embed]), over [Start.record f pq]. *)

open FStar.Real
module A = Atlas.KeySchedule.ActiveFocusedHybridDH
module Sec = Atlas.KeySchedule.ActiveFocusedSecurity
module P = TLS.Crypto
module X = Atlas.KeySchedule.X25519
module HDX = Atlas.KeySchedule.HybridDHExecution
module Start = Atlas.KeySchedule.HybridStartShare
module Plan = Atlas.KeySchedule.Plan
module DR = TLS.DPatternReduction
module RH = TLS.RealHybrid
module ER = TLS.EndpointReduction
module C = TLS.Core
module Check = TLS.Check
module B = TLS.Components
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module Q = SSProve.QueryBound
module U = Atlas.KeySchedule.Entropy
module G = SSProve.Game

let indicator_yes () : Lemma (forall (b:bool). D.indicator Sec.yes b == D.indicator (fun b -> b) b) =
  assert (forall (b:bool). Sec.yes b == b)

let score (#a:Type0) (p:P.primitives) (f:X.functions{X.realizes f}) (pq:bool) (parse:Check.transcript)
  (wait:A.receiver a) (k:A.resume a bool) (miss:A.code bool) (on_win:bool) =
  D.expect (U.sample 96) (fun csk -> D.expect (wait (HDX.client_pub f csk))
    (fun r -> A.after p f pq parse csk k miss r (Sec.event on_win)))

let real_score (#a:Type0) (p:P.primitives) (f:X.functions{X.realizes f}) (pq:bool) (parse:Check.transcript)
  (wait:A.receiver a) (k:A.resume a bool) (miss:A.code bool) (on_win:bool) :
  Lemma (D.probability (Check.observe p parse (Start.record f pq) C.real_policy false 0 (A.embed wait k miss) on_win) Sec.yes ==
    score p f pq parse wait k miss on_win) =
  let prog = A.embed wait k miss in let dh = Start.record f pq in
  let linked = O.link prog (Check.implementation parse dh false 0) in
  let law = E.run linked (B.step p C.real_policy) B.initial in
  E.observe_return linked (B.step p C.real_policy) B.initial on_win;
  D.expect_map_as law (E.resolve on_win) (D.indicator Sec.yes) (Sec.event on_win);
  Plan.interpret_checked p parse dh B.initial prog (Sec.event on_win);
  assert (A.step p f pq parse == Plan.checked_handler p parse dh);
  A.exact p f pq parse wait k miss (Sec.event on_win)

let security (#a:Type0) (p:P.primitives) (f:X.functions{X.realizes f}) (pq:bool) (parse:Check.transcript)
  (wait:A.receiver a) (k:A.resume a bool) (miss:A.code bool) (on_win:bool)
  (n limit:nat) (pre:DR.stage -> Tot real) (entry sodh xtr xpd hash endpoint_hash early outputs:real) :
  Lemma (requires (let prog = A.embed wait k miss in let dh = Start.record f pq in
    Q.bounded miss n /\ (forall v x y h. Q.bounded (k v x y h) n) /\ 2*(n+3) <= limit /\
    DR.assumptions p parse dh 0 limit prog on_win pre /\
    (forall bit. RH.assumptions (RH.context p parse dh 0 limit prog on_win bit) entry sodh xtr xpd hash) /\
    (forall bit. ER.assumptions (RH.context p parse dh 0 limit prog on_win bit) endpoint_hash early outputs)))
    (ensures G.gap_le (score p f pq parse wait k miss on_win)
      (D.probability (TLS.OutputSimulator.observe p (Start.record f pq) 0 limit parse (A.embed wait k miss) on_win) Sec.yes)
      ((DR.cost pre +. RH.chain_cost limit entry sodh xtr xpd hash) +. (endpoint_hash +. (early +. outputs)))) =
  A.budget wait k miss n;
  TLS.Security.bound p parse (Start.record f pq) 0 limit (n+3) (A.embed wait k miss) on_win
    pre entry sodh xtr xpd hash endpoint_hash early outputs;
  real_score p f pq parse wait k miss on_win;
  let prog = A.embed wait k miss in let dh = Start.record f pq in
  indicator_yes ();
  D.expect_ext (Check.observe p parse dh C.real_policy false 0 prog on_win) (D.indicator Sec.yes) (D.indicator (fun b -> b));
  D.expect_ext (TLS.OutputSimulator.observe p dh 0 limit parse prog on_win) (D.indicator Sec.yes) (D.indicator (fun b -> b))
