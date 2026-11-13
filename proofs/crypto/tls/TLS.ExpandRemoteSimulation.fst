module TLS.ExpandRemoteSimulation

open FStar.Real
open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module C = TLS.Crypto
module B = TLS.Components
module PG = TLS.PrimitiveGames
module R = TLS.ExpandReduction
module J = TLS.ExpandState
module Shared = TLS.SplitRemote
module Core = TLS.Core
module PA = TLS.PrimitiveAccess
module Pruning = TLS.CryptoPruning
module D = SSProve.Distribution
module E = SSProve.Stopped
module Projection = SSProve.Projection
module Access = SSProve.Access

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold let project representative level = Shared.project (J.layout representative level)
unfold let allowed representative level = Shared.allowed (J.layout representative level)

let policy_agrees (background:B.policy) (representative:PG.expand_name) (level:nat) (bit:bool)
  : Lemma (Shared.agrees (J.layout representative level) (PG.xp_policy representative level bit)
      (R.hybrid_policy background representative level bit))
  = ()

let commit_law representative level = Shared.commit_law (J.layout representative level)
let store_set_law representative level = Shared.store_set_law (J.layout representative level)

let set_law (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool) (n:name)
  (at_level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (local remote:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires J.remote_slot representative level n h)
      (ensures
        D.expect (Pruning.step p (PG.xp_policy representative level bit) (B.Set n at_level h honest key) remote)
          (fun x -> test (Projection.result (project representative level local) x)) ==
        D.expect (Pruning.step p (R.hybrid_policy background representative level bit)
          (B.Set n at_level h honest key) (project representative level local remote)) test)
  = policy_agrees background representative level bit;
    Shared.set_law p (J.layout representative level) (PG.xp_policy representative level bit)
      (R.hybrid_policy background representative level bit) n at_level h honest key local remote test

let call_law (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool) (local:B.state)
  (q:B.request) (remote:B.state) (test:E.result (B.response q & B.state) -> Tot real)
  : Lemma
      (requires allowed representative level q)
      (ensures
        D.expect (Pruning.step p (PG.xp_policy representative level bit) q remote)
          (fun x -> test (Projection.result (project representative level local) x)) ==
        D.expect (Pruning.step p (R.hybrid_policy background representative level bit)
          q (project representative level local remote)) test)
  = policy_agrees background representative level bit;
    Shared.call_law p (J.layout representative level) (PG.xp_policy representative level bit)
      (R.hybrid_policy background representative level bit) local q remote test

let expand_access (representative:PG.expand_name) (level max_level:nat)
  (n:PG.expand_name) (parent:H.handle) (resuming:bool) (args:bytes)
  : Lemma
      (requires PG.child representative n /\ H.level parent == level)
      (ensures Access.uses (Core.expand max_level n parent resuming args) (allowed representative level))
  = PA.child_resumption representative n;
    match Core.label n resuming with
    | None -> ()
    | Some label ->
      let h = H.Expand n label parent args in
      if not (H.valid h) || H.level h > max_level then ()
      else (
        assert (J.remote_slot representative level (H.name_of parent) parent);
        assert (J.remote_slot representative level n h);
        match H.algorithm h with
        | None -> ()
        | Some a -> PA.expand_body_access_generic (allowed representative level) n a h parent label args
      )

let expand_sound (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level max_level:nat) (bit:bool)
  (n:PG.expand_name) (parent:H.handle) (resuming:bool) (args:bytes) (local remote:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires PG.child representative n /\ H.level parent == level)
      (ensures
        D.expect (E.run (Core.expand max_level n parent resuming args)
          (Pruning.step p (PG.xp_policy representative level bit)) remote)
          (fun x -> test (Projection.result (project representative level local) x)) ==
        D.expect (E.run (Core.expand max_level n parent resuming args)
          (Pruning.step p (R.hybrid_policy background representative level bit))
          (project representative level local remote)) test)
  = expand_access representative level max_level n parent resuming args;
    policy_agrees background representative level bit;
    Shared.run_sound p (J.layout representative level) (PG.xp_policy representative level bit)
      (R.hybrid_policy background representative level bit)
      (Core.expand max_level n parent resuming args) local remote test
