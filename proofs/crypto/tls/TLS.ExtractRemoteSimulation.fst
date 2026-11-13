module TLS.ExtractRemoteSimulation

open FStar.Real
open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module C = TLS.Crypto
module B = TLS.Components
module PG = TLS.PrimitiveGames
module R = TLS.ExtractReduction
module J = TLS.ExtractState
module Shared = TLS.SplitRemote
module Core = TLS.Core
module PA = TLS.ExtractAccess
module Pruning = TLS.CryptoPruning
module D = SSProve.Distribution
module E = SSProve.Stopped
module Projection = SSProve.Projection

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold let project target level = Shared.project (J.layout target level)

let policy_agrees (background:B.policy) (target:PG.extract_name) (level:nat) (bit:bool)
  : Lemma (Shared.agrees (J.layout target level) (PG.xt_policy target level bit)
      (R.hybrid_policy background target level bit))
  = ()

let set_law (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (bit:bool) (n:name)
  (at_level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (local remote:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires J.remote_slot target level n h)
      (ensures
        D.expect (Pruning.step p (PG.xt_policy target level bit) (B.Set n at_level h honest key) remote)
          (fun x -> test (Projection.result (project target level local) x)) ==
        D.expect (Pruning.step p (R.hybrid_policy background target level bit)
          (B.Set n at_level h honest key) (project target level local remote)) test)
  = policy_agrees background target level bit;
    Shared.set_law p (J.layout target level) (PG.xt_policy target level bit)
      (R.hybrid_policy background target level bit) n at_level h honest key local remote test

let extract_sound (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (bit:bool)
  (left right:H.handle) (local remote:B.state) (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires H.level (H.Extract target left right) = level)
      (ensures
        D.expect (E.run (Core.extract (target = HS) level target left right)
          (Pruning.step p (PG.xt_policy target level bit)) remote)
          (fun x -> test (Projection.result (project target level local) x)) ==
        D.expect (E.run (Core.extract (target = HS) level target left right)
          (Pruning.step p (R.hybrid_policy background target level bit))
          (project target level local remote)) test)
  = PA.selected_access target level left right;
    policy_agrees background target level bit;
    Shared.run_sound p (J.layout target level) (PG.xt_policy target level bit)
      (R.hybrid_policy background target level bit)
      (Core.extract (target = HS) level target left right) local remote test
