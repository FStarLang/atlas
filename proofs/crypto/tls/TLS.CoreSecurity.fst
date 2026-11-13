module TLS.CoreSecurity

module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module Pruning = TLS.CryptoPruning
module Bridge = TLS.ReductionObservation
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module XR = TLS.ExtractReduction
module XJ = TLS.ExtractState
module XS = TLS.ExtractSimulation
module XSound = TLS.ExtractSoundness
module PR = TLS.ExpandReduction
module PJ = TLS.ExpandState
module PS = TLS.ExpandSimulation
module PSound = TLS.ExpandSoundness
module SR = TLS.SODHReduction
module SJ = TLS.SODHState
module SS = TLS.SODHSimulation
module SSound = TLS.SODHSoundness
module IR = TLS.PreimageReduction
module IJ = TLS.PreimageState
module IS = TLS.PreimageSimulation
module ISound = TLS.PreimageSoundness

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let extract_adversary (p:C.primitives) (background:B.policy) (target:PG.extract_name) (level:nat)
  (dh:Core.dh) (max_level:nat) (a:O.code Core.request Core.response bool) (on_win:bool)
  : O.code PG.xt_request PG.xt_response bool =
  Bridge.adversary (XR.implementation p background target level dh max_level) a on_win

let extract_probability (p:C.primitives) (background:B.policy)
  (target:PG.extract_name) (level:nat) (bit:bool) (dh:Core.dh) (max_level:nat)
  (a:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (D.probability (PG.xt_observe p target level bit
        (extract_adversary p background target level dh max_level a on_win) on_win) (fun b -> b) ==
       D.probability (Core.observe p dh (XR.hybrid_policy background target level bit)
         true max_level a on_win) (fun b -> b))
  = XJ.initial_join target level;
    assert (XS.remote_step p target level bit ==
      (fun request state -> E.run (PG.xt_implementation target level request)
        (Pruning.step p (PG.xt_policy target level bit)) state)) by (FStar.Tactics.trefl ());
    Bridge.probability p (XR.hybrid_policy background target level bit) (PG.xt_policy target level bit)
      (Core.implementation dh true max_level) (PG.xt_implementation target level)
      (XS.remote_step p target level bit) (XR.implementation p background target level dh max_level)
      (XJ.join target level) a on_win
      (fun test -> XSound.run_sound p background target level bit dh max_level a B.initial B.initial test)

let expand_adversary (p:C.primitives) (background:B.policy) (representative:PG.expand_name) (level:nat)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat) (a:O.code Core.request Core.response bool) (on_win:bool)
  : O.code PG.xp_request PG.xp_response bool =
  Bridge.adversary (PR.implementation p background representative level dh randomize_dh max_level) a on_win

let expand_probability (p:C.primitives) (background:B.policy)
  (representative:PG.expand_name) (level:nat) (bit:bool) (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (a:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (D.probability (PG.xp_observe p representative level bit
        (expand_adversary p background representative level dh randomize_dh max_level a on_win) on_win) (fun b -> b) ==
       D.probability (Core.observe p dh (PR.hybrid_policy background representative level bit)
         randomize_dh max_level a on_win) (fun b -> b))
  = PJ.initial_join representative level;
    assert (PS.remote_step p representative level bit ==
      (fun request state -> E.run (PG.xp_implementation representative level request)
        (Pruning.step p (PG.xp_policy representative level bit)) state)) by (FStar.Tactics.trefl ());
    Bridge.probability p (PR.hybrid_policy background representative level bit) (PG.xp_policy representative level bit)
      (Core.implementation dh randomize_dh max_level) (PG.xp_implementation representative level)
      (PS.remote_step p representative level bit)
      (PR.implementation p background representative level dh randomize_dh max_level)
      (PJ.join representative level) a on_win
      (fun test -> PSound.run_sound p background representative level bit dh randomize_dh max_level
        a B.initial B.initial test)

let sodh_adversary (p:C.primitives) (background:B.policy)
  (dh:Core.dh) (max_level:nat) (a:O.code Core.request Core.response bool) (on_win:bool)
  : O.code PG.sodh_request PG.sodh_response bool =
  Bridge.adversary (SR.implementation p background dh max_level) a on_win

let sodh_probability (p:C.primitives) (background:B.policy)
  (dh:Core.dh) (max_level:nat) (bit:bool) (a:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (D.probability (PG.sodh_observe p dh max_level bit
        (sodh_adversary p background dh max_level a on_win) on_win) (fun b -> b) ==
       D.probability (Core.observe p dh (SR.hybrid_policy background)
         bit max_level a on_win) (fun b -> b))
  = SJ.initial_join ();
    assert (SS.remote_step p dh max_level bit ==
      (fun request state -> E.run (PG.sodh_implementation dh max_level bit request)
        (Pruning.step p PG.sodh_policy) state)) by (FStar.Tactics.trefl ());
    Bridge.probability p (SR.hybrid_policy background) PG.sodh_policy
      (Core.implementation dh bit max_level) (PG.sodh_implementation dh max_level bit)
      (SS.remote_step p dh max_level bit) (SR.implementation p background dh max_level)
      SJ.join a on_win
      (fun test -> SSound.run_sound p background dh max_level bit a B.initial B.initial test)

let preimage_adversary (p:C.primitives) (background:B.policy) (family:PG.pi_family)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat) (a:O.code Core.request Core.response bool) (on_win:bool)
  : O.code PG.xp_request PG.xp_response bool =
  Bridge.adversary (IR.implementation p background family dh randomize_dh max_level) a on_win

let preimage_probability (p:C.primitives) (background:B.policy)
  (family:PG.pi_family) (strong:bool) (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (a:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (D.probability (PG.pi_observe p family max_level strong
        (preimage_adversary p background family dh randomize_dh max_level a on_win) on_win) (fun b -> b) ==
       D.probability (Core.observe p dh (IR.hybrid_policy background family max_level strong)
         randomize_dh max_level a on_win) (fun b -> b))
  = IJ.initial_join family max_level;
    assert (IS.remote_step p family max_level strong ==
      (fun request state -> E.run (PG.pi_implementation family max_level request)
        (Pruning.step p (PG.pi_policy family strong)) state)) by (FStar.Tactics.trefl ());
    Bridge.probability p (IR.hybrid_policy background family max_level strong) (PG.pi_policy family strong)
      (Core.implementation dh randomize_dh max_level) (PG.pi_implementation family max_level)
      (IS.remote_step p family max_level strong)
      (IR.implementation p background family dh randomize_dh max_level)
      (IJ.join family max_level) a on_win
      (fun test -> ISound.run_sound p background family strong dh randomize_dh max_level
        a B.initial B.initial test)
