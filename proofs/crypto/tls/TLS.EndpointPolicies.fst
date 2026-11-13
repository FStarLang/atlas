module TLS.EndpointPolicies

open TLS.Types
module B = TLS.Components
module C = TLS.Crypto
module Log = TLS.Log
module Dep = TLS.Dependencies
module PG = TLS.PrimitiveGames
module J = TLS.PreimageState
module IR = TLS.PreimageReduction
module R = TLS.RPatternIntroduction
module Schedule = TLS.HybridSchedule
module Policy = TLS.Policy

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let base (limit:nat) : B.policy = Schedule.policy true (8*(limit+1))

let family_r (limit:nat) : B.policy = R.select (base limit) (PG.pi_child PG.EarlySalt)

let no_wins (limit:nat) : B.policy =
  {base limit with pattern=(fun n -> if n = DH then Log.Z else Log.D)}

let endpoint (limit:nat) : B.policy =
  {no_wins limit with pattern=(fun n -> if Dep.is_output n then Log.F else (no_wins limit).pattern n)}

let target (limit:nat) (family:PG.pi_family) (strong:bool) : B.policy =
  if not strong then no_wins limit
  else match family with | PG.EarlySalt -> family_r limit | PG.Outputs -> endpoint limit

let shape (family:PG.pi_family) (n:name)
  : Lemma
      (J.shared family n ==> n <> DH /\ n <> ZERO_SALT /\ n <> ZERO_IKM /\ n <> BOT /\ n <> PSK)
  = match family with
    | PG.EarlySalt | PG.Outputs ->
      (match n with
       | BOT | PSK | ZERO_SALT | DH | ZERO_IKM | ES | EEM | CET | BIND | ESALT | BINDER |
         HS | SHT | CHT | HSALT | AS | RM | CAT | SAT | EAM -> ())

let ideal (limit:nat) (family:PG.pi_family) (strong:bool) (n:name) (level:nat)
  : Lemma
      ((IR.hybrid_policy (no_wins limit) family limit strong).ideal n level ==
       (target limit family strong).ideal n level)
  = if J.shared family n && level <= limit then (
      shape family n;
      Schedule.completed_ideal limit n level
    );
    match family with | PG.EarlySalt | PG.Outputs -> ()

let metadata (limit:nat) (family:PG.pi_family) (strong:bool) (n:name)
  : Lemma
      ((IR.hybrid_policy (no_wins limit) family limit strong).pattern n == (target limit family strong).pattern n /\
       (IR.hybrid_policy (no_wins limit) family limit strong).mapping n == (target limit family strong).mapping n)
  = match family with
    | PG.EarlySalt | PG.Outputs ->
      (match n with
       | BOT | PSK | ZERO_SALT | DH | ZERO_IKM | ES | EEM | CET | BIND | ESALT | BINDER |
         HS | SHT | CHT | HSALT | AS | RM | CAT | SAT | EAM -> ())

let guards (limit:nat) (family:PG.pi_family) (strong:bool) (kind:C.kind)
  : Lemma
      ((IR.hybrid_policy (no_wins limit) family limit strong).reject_collision kind ==
       (target limit family strong).reject_collision kind)
  = match family with | PG.EarlySalt | PG.Outputs -> ()

let equivalent (limit:nat) (family:PG.pi_family) (strong:bool)
  : Lemma (Policy.equivalent (IR.hybrid_policy (no_wins limit) family limit strong) (target limit family strong))
  = FStar.Classical.forall_intro (fun n -> FStar.Classical.forall_intro (ideal limit family strong n));
    FStar.Classical.forall_intro (metadata limit family strong);
    FStar.Classical.forall_intro (guards limit family strong)

let stopping (limit:nat)
  : Lemma
      (forall n. PG.pi_child PG.EarlySalt n ==> (base limit).pattern n == Log.D \/ (base limit).pattern n == Log.R)
  = let per_name (n:name) : Lemma
      (PG.pi_child PG.EarlySalt n ==> (base limit).pattern n == Log.D \/ (base limit).pattern n == Log.R)
      = shape PG.EarlySalt n in
    FStar.Classical.forall_intro per_name
