module TLS.ExtractState

open TLS.Types
module H = TLS.Handles
module Dep = TLS.Dependencies
module PG = TLS.PrimitiveGames
module Split = TLS.SplitState

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let secret_parent (target:PG.extract_name) : name =
  match target with | ES -> PSK | HS -> ESALT | AS -> HSALT

let public_parent (target:PG.extract_name) : name =
  match target with | ES -> ZERO_SALT | HS -> DH | AS -> ZERO_IKM

let remote_slot (target:PG.extract_name) (level:nat) (n:name) (h:H.raw) : bool =
  n = public_parent target || ((n = secret_parent target || n = target) && H.level h = level)

let remote_slot_named (target:PG.extract_name) (level:nat) (n:name) (h:H.raw)
  : Lemma (remote_slot target level n h ==> PG.xt_names target n)
  = match target with | ES | HS | AS -> ()

let layout (target:PG.extract_name) (level:nat) : Split.layout = {
  shared=PG.xt_names target;
  owned=(fun n h -> remote_slot_named target level n h; remote_slot target level n h);
  remote_exponents=false
}

unfold let store target level = Split.store (layout target level)
unfold let join target level = Split.join (layout target level)

let stores_eta target level = Split.stores_eta (layout target level)
let key_lookup target level = Split.key_lookup (layout target level)
let get_lookup target level = Split.get_lookup (layout target level)
let log_lookup target level = Split.log_lookup (layout target level)
let local_write target level = Split.local_write (layout target level)
let local_exponents target level = Split.local_exponents (layout target level)
let remote_log target level = Split.remote_log (layout target level)
let local_log target level = Split.local_log (layout target level)
let initial_join target level = Split.initial_join (layout target level)

let extraction_level (target:PG.extract_name) (left right:H.handle)
  : Lemma
      (requires H.valid (H.Extract target left right))
      (ensures H.level (H.Extract target left right) ==
        (if target = ES then H.level right else H.level left))
  = match target with
    | ES -> H.public_level left
    | HS | AS -> H.public_level right

let input_level (target:PG.extract_name) (n:name) (left right:H.handle) (level:nat)
  : Lemma
      (requires H.valid (H.Extract n left right) /\
        ((H.name_of left = secret_parent target /\ H.level left = level) \/
         (H.name_of right = secret_parent target /\ H.level right = level)))
      (ensures n == target /\ H.level (H.Extract n left right) == level)
  = (match n with
     | ES | HS | AS -> (match target with | ES | HS | AS -> ())
     | _ -> ());
    extraction_level target left right

let expand_parent_separate (target:PG.extract_name) (n:name)
  : Lemma
      (snd (Dep.parents n) = BOT ==> fst (Dep.parents n) <> secret_parent target)
  = match target with
    | ES | HS | AS ->
      (match n with
       | ES | HS | AS | EEM | CET | BIND | BINDER | SHT | CHT | HSALT | RM | CAT | SAT | EAM | PSK | ESALT
       | DH | ZERO_SALT | ZERO_IKM | BOT -> ())

let output_separate (target:PG.extract_name) (n:name)
  : Lemma (Dep.is_output n ==> n <> secret_parent target)
  = match target with | ES | HS | AS -> ()
