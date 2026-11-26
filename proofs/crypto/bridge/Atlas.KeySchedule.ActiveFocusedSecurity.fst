module Atlas.KeySchedule.ActiveFocusedSecurity

open FStar.Real
module A = Atlas.KeySchedule.ActiveFocusedDH
module P = TLS.Crypto
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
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

let yes (b:bool) = b
let event (on_win:bool) (v:E.result (bool & B.state)) = D.indicator yes (E.resolve on_win v)

let score (#a:Type0) (p:P.primitives) (f:X.functions{X.realizes f}) (parse:Check.transcript)
  (wait:A.receiver a) (k:A.resume a bool) (miss:A.code bool) (on_win:bool) =
  D.expect (U.sample 32) (fun x -> D.expect (wait (DH.encode (f.public x)))
    (fun r -> A.after p f parse x k miss r (event on_win)))

let real_score (#a:Type0) (p:P.primitives) (f:X.functions{X.realizes f}) (parse:Check.transcript)
  (wait:A.receiver a) (k:A.resume a bool) (miss:A.code bool) (on_win:bool) :
  Lemma (D.probability (Check.observe p parse (DH.completion f) C.real_policy false 0 (A.embed wait k miss) on_win) yes ==
    score p f parse wait k miss on_win) =
  let prog = A.embed wait k miss in let dh = DH.completion f in
  let linked = O.link prog (Check.implementation parse dh false 0) in
  let law = E.run linked (B.step p C.real_policy) B.initial in
  E.observe_return linked (B.step p C.real_policy) B.initial on_win;
  D.expect_map_as law (E.resolve on_win) (D.indicator yes) (event on_win);
  Plan.interpret_checked p parse dh B.initial prog (event on_win);
  assert (A.step p f parse == Plan.checked_handler p parse dh);
  A.exact p f parse wait k miss (event on_win)

let security (#a:Type0) (p:P.primitives) (f:X.functions{X.realizes f}) (parse:Check.transcript)
  (wait:A.receiver a) (k:A.resume a bool) (miss:A.code bool) (on_win:bool)
  (n limit:nat) (pre:DR.stage -> Tot real) (entry sodh xtr xpd hash endpoint_hash early outputs:real) :
  Lemma (requires (let prog = A.embed wait k miss in let dh = DH.completion f in
    Q.bounded miss n /\ (forall v x y h. Q.bounded (k v x y h) n) /\ 2*(n+3) <= limit /\
    DR.assumptions p parse dh 0 limit prog on_win pre /\
    (forall bit. RH.assumptions (RH.context p parse dh 0 limit prog on_win bit) entry sodh xtr xpd hash) /\
    (forall bit. ER.assumptions (RH.context p parse dh 0 limit prog on_win bit) endpoint_hash early outputs)))
    (ensures G.gap_le (score p f parse wait k miss on_win)
      (D.probability (TLS.OutputSimulator.observe p (DH.completion f) 0 limit parse (A.embed wait k miss) on_win) yes)
      ((DR.cost pre +. RH.chain_cost limit entry sodh xtr xpd hash) +. (endpoint_hash +. (early +. outputs)))) =
  A.budget wait k miss n;
  TLS.Security.bound p parse (DH.completion f) 0 limit (n+3) (A.embed wait k miss) on_win
    pre entry sodh xtr xpd hash endpoint_hash early outputs;
  real_score p f parse wait k miss on_win;
  let prog = A.embed wait k miss in let dh = DH.completion f in
  D.expect_ext (Check.observe p parse dh C.real_policy false 0 prog on_win) (D.indicator yes) (D.indicator (fun b -> b));
  D.expect_ext (TLS.OutputSimulator.observe p dh 0 limit parse prog on_win) (D.indicator yes) (D.indicator (fun b -> b))
