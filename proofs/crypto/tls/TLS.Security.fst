module TLS.Security

open FStar.Real
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module DR = TLS.DPatternReduction
module RH = TLS.RealHybrid
module ER = TLS.EndpointReduction
module Real = TLS.RealEndpoint
module Ideal = TLS.OutputSimulator
module Equivalence = TLS.OutputEquivalence
module O = SSProve.Oracle
module G = SSProve.Game
module Q = SSProve.QueryBound

#set-options "--fuel 0 --ifuel 0 --z3rlimit 10"

let bound (p:C.primitives) (parse:Check.transcript) (dh:Core.dh)
  (original_limit canonical_limit budget:nat) (adversary:O.code Core.request Core.response bool) (on_win:bool)
  (preprocess:DR.stage -> Tot real) (entry sodh xtr xpd hash endpoint_hash early outputs:real)
  : Lemma
      (requires Q.bounded adversary budget /\ 2*budget <= canonical_limit /\
        DR.assumptions p parse dh original_limit canonical_limit adversary on_win preprocess /\
        (forall bit. RH.assumptions (RH.context p parse dh original_limit canonical_limit adversary on_win bit)
          entry sodh xtr xpd hash) /\
        (forall bit. ER.assumptions (RH.context p parse dh original_limit canonical_limit adversary on_win bit)
          endpoint_hash early outputs))
      (ensures G.indistinguishable
        (Check.observe p parse dh Core.real_policy false original_limit adversary on_win)
        (Ideal.observe p dh original_limit canonical_limit parse adversary on_win)
        (fun b -> b)
        ((DR.cost preprocess +. RH.chain_cost canonical_limit entry sodh xtr xpd hash) +.
          (endpoint_hash +. (early +. outputs))))
  = Real.bound p parse dh original_limit canonical_limit budget adversary on_win
      preprocess entry sodh xtr xpd hash endpoint_hash early outputs;
    Equivalence.endpoint p parse dh original_limit canonical_limit adversary on_win
