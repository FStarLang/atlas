module TLS.RealEndpoint

open FStar.Real
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module DR = TLS.DPatternReduction
module RH = TLS.RealHybrid
module ER = TLS.EndpointReduction
module O = SSProve.Oracle
module D = SSProve.Distribution
module G = SSProve.Game
module Q = SSProve.QueryBound

#set-options "--fuel 0 --ifuel 0 --z3rlimit 10"

let close (original lower upper ideal prefix suffix:real)
  : Lemma
      (requires lower <=. original +. prefix /\ original <=. upper +. prefix /\
        G.gap_le lower ideal suffix /\ G.gap_le upper ideal suffix)
      (ensures G.gap_le original ideal (prefix +. suffix))
  = ()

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
        (ER.final (RH.context p parse dh original_limit canonical_limit adversary on_win false))
        (fun b -> b)
        ((DR.cost preprocess +. RH.chain_cost canonical_limit entry sodh xtr xpd hash) +.
          (endpoint_hash +. (early +. outputs))))
  = RH.real_sandwich p parse dh original_limit canonical_limit budget adversary on_win
      preprocess entry sodh xtr xpd hash;
    let lower = RH.context p parse dh original_limit canonical_limit adversary on_win false in
    let upper = RH.context p parse dh original_limit canonical_limit adversary on_win true in
    ER.bound lower endpoint_hash early outputs;
    ER.bound upper endpoint_hash early outputs;
    ER.no_wins lower true;
    close (D.probability (Check.observe p parse dh Core.real_policy false original_limit adversary on_win) (fun b -> b))
      (D.probability (RH.final lower) (fun b -> b)) (D.probability (RH.final upper) (fun b -> b))
      (D.probability (ER.final lower) (fun b -> b))
      (DR.cost preprocess +. RH.chain_cost canonical_limit entry sodh xtr xpd hash)
      (endpoint_hash +. (early +. outputs))
