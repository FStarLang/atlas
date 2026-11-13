module TLS.HybridSchedule

open TLS.Types
module H = TLS.Handles
module Dep = TLS.Dependencies
module Log = TLS.Log
module C = TLS.Crypto
module B = TLS.Components
module PG = TLS.PrimitiveGames
module XS = TLS.ExtractState

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type phase = i:nat{i < 8}
type operation =
  | ExtractStep : PG.extract_name -> operation
  | ExpandStep : PG.expand_name -> operation

let operation_of (phase:phase) : operation =
  if phase = 0 then ExtractStep ES
  else if phase = 1 then ExpandStep ESALT
  else if phase = 2 then ExpandStep BINDER
  else if phase = 3 then ExtractStep HS
  else if phase = 4 then ExpandStep HSALT
  else if phase = 5 then ExtractStep AS
  else if phase = 6 then ExpandStep RM
  else ExpandStep PSK

let position (n:name) (level:nat) : option nat =
  match n with
  | ES -> Some (8*level)
  | EEM | CET | BIND | ESALT -> Some (8*level+1)
  | BINDER -> Some (8*level+2)
  | HS -> Some (8*level+3)
  | SHT | CHT | HSALT -> Some (8*level+4)
  | AS -> Some (8*level+5)
  | RM | CAT | SAT | EAM -> Some (8*level+6)
  | PSK -> if level = 0 then None else Some (8*(level-1)+7)
  | DH | ZERO_SALT | ZERO_IKM | BOT -> None

let ideal (index:nat) (n:name) (level:nat) : bool =
  (n = PSK && level = 0) || (match position n level with | None -> false | Some p -> p < index)

let hash_guard (kind:C.kind) : bool = kind = C.Hash
let no_guard (_:C.kind) : bool = false

let policy (hash_guarded:bool) (index:nat) : B.policy = {
  ideal=ideal index;
  pattern=(fun n -> if n = ESALT then Log.R else if n = DH then Log.Z else Log.D);
  mapping=(fun n -> if n = PSK then Log.Once else if n = DH then Log.Unlimited else Log.NoMap);
  reject_collision=(fun kind -> hash_guarded && hash_guard kind)
}

let selected (level:nat) (phase:phase) (n:name) (l:nat) : bool =
  match operation_of phase with
  | ExtractStep target -> n = target && l = level
  | ExpandStep representative -> PG.child representative n && l = PG.destination_level representative level

let phase_shape (level:nat) (phase:phase) (n:name) (l:nat)
  : Lemma (position n l == Some (8*level+phase) <==> selected level phase n l)
  = match n with
    | ES | EEM | CET | BIND | ESALT | BINDER | HS | SHT | CHT | HSALT | AS | RM | CAT | SAT | EAM |
      PSK | DH | ZERO_SALT | ZERO_IKM | BOT ->
      if phase = 0 then ()
      else if phase = 1 then ()
      else if phase = 2 then ()
      else if phase = 3 then ()
      else if phase = 4 then ()
      else if phase = 5 then ()
      else if phase = 6 then ()
      else ()

let advance (index:nat) (n:name) (level:nat)
  : Lemma (ideal (index+1) n level == (ideal index n level || position n level = Some index))
  = match position n level with | None | Some _ -> ()

let input_is_ideal (level:nat) (phase:phase)
  : Lemma
      (match operation_of phase with
       | ExtractStep target -> ideal (8*level+phase) (XS.secret_parent target) level
       | ExpandStep representative -> ideal (8*level+phase) (fst (Dep.parents representative)) level)
  = if phase = 0 then ()
    else if phase = 1 then ()
    else if phase = 2 then ()
    else if phase = 3 then ()
    else if phase = 4 then ()
    else if phase = 5 then ()
    else if phase = 6 then ()
    else ()

let selected_is_real (level:nat) (phase:phase) (n:name) (l:nat)
  : Lemma (selected level phase n l ==> not (ideal (8*level+phase) n l))
  = phase_shape level phase n l;
    if n = PSK && l = 0 then
      (if phase = 0 then ()
       else if phase = 1 then ()
       else if phase = 2 then ()
       else if phase = 3 then ()
       else if phase = 4 then ()
       else if phase = 5 then ()
       else if phase = 6 then ()
       else ())

let initial_ideal (n:name) (level:nat)
  : Lemma (ideal 0 n level == (n = PSK && level = 0))
  = ()

let completed_ideal (max_level:nat) (n:name) (level:nat)
  : Lemma
      (requires level <= max_level /\ n <> DH /\ n <> ZERO_SALT /\ n <> ZERO_IKM /\ n <> BOT)
      (ensures ideal (8*(max_level+1)) n level)
  = match n with
    | ES | EEM | CET | BIND | ESALT | BINDER | HS | SHT | CHT | HSALT | AS | RM | CAT | SAT | EAM |
      PSK | DH | ZERO_SALT | ZERO_IKM | BOT -> ()
