module TLS.HybridPolicies

open TLS.Types
module B = TLS.Components
module C = TLS.Crypto
module PG = TLS.PrimitiveGames
module XS = TLS.ExtractState
module XR = TLS.ExtractReduction
module PR = TLS.ExpandReduction
module SR = TLS.SODHReduction
module CR = TLS.CollisionReduction
module Policy = TLS.Policy
module Schedule = TLS.HybridSchedule

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let guarded (phase:Schedule.phase) : bool =
  match Schedule.operation_of phase with | Schedule.ExtractStep _ -> false | Schedule.ExpandStep _ -> true

let reduced_policy (level:nat) (phase:Schedule.phase) (bit:bool) : B.policy =
  let background = Schedule.policy false (8*level+phase) in
  match Schedule.operation_of phase with
  | Schedule.ExtractStep target -> XR.hybrid_policy background target level bit
  | Schedule.ExpandStep representative -> PR.hybrid_policy background representative level bit

let ideal_law (level:nat) (phase:Schedule.phase) (bit:bool) (n:name) (l:nat)
  : Lemma
      ((reduced_policy level phase bit).ideal n l ==
       Schedule.ideal (8*level+phase+(if bit then 1 else 0)) n l)
  = Schedule.phase_shape level phase n l;
    Schedule.advance (8*level+phase) n l;
    Schedule.input_is_ideal level phase;
    Schedule.selected_is_real level phase n l;
    match Schedule.operation_of phase with
    | Schedule.ExtractStep target ->
      (match target with | ES | HS | AS -> ());
      assert (not (Schedule.ideal (8*level+phase) (XS.public_parent target) l));
      assert (not (Schedule.ideal (8*level+phase+1) (XS.public_parent target) l))
    | Schedule.ExpandStep _ -> ()

let metadata_law (level:nat) (phase:Schedule.phase) (bit:bool) (n:name)
  : Lemma
      ((reduced_policy level phase bit).pattern n ==
         (Schedule.policy (guarded phase) (8*level+phase+(if bit then 1 else 0))).pattern n /\
       (reduced_policy level phase bit).mapping n ==
         (Schedule.policy (guarded phase) (8*level+phase+(if bit then 1 else 0))).mapping n)
  = match Schedule.operation_of phase with
    | Schedule.ExtractStep _ -> ()
    | Schedule.ExpandStep representative ->
      (match representative with
       | EEM | CET | BIND | BINDER | SHT | CHT | HSALT | RM | CAT | SAT | EAM | PSK | ESALT -> ());
      assert (not (PG.xp_names representative DH))

let reject_law (level:nat) (phase:Schedule.phase) (bit:bool) (kind:C.kind)
  : Lemma
      ((reduced_policy level phase bit).reject_collision kind ==
       (Schedule.policy (guarded phase) (8*level+phase+(if bit then 1 else 0))).reject_collision kind)
  = match Schedule.operation_of phase with | Schedule.ExtractStep _ | Schedule.ExpandStep _ -> ()

let equivalent_hybrid (level:nat) (phase:Schedule.phase) (bit:bool)
  : Lemma (Policy.equivalent (reduced_policy level phase bit)
      (Schedule.policy (guarded phase) (8*level+phase+(if bit then 1 else 0))))
  = FStar.Classical.forall_intro (fun n -> FStar.Classical.forall_intro (ideal_law level phase bit n));
    FStar.Classical.forall_intro (metadata_law level phase bit);
    FStar.Classical.forall_intro (reject_law level phase bit)

let guarded_policy (index:nat) (guarded:bool)
  : Lemma (Policy.equivalent
      (CR.with_reject (Schedule.policy false index) (if guarded then Schedule.hash_guard else Schedule.no_guard))
      (Schedule.policy guarded index))
  = ()

let sodh_initial ()
  : Lemma (Policy.equivalent (SR.hybrid_policy (Schedule.policy false 0)) (Schedule.policy false 0))
  = ()
