module TLS.Dependencies

open TLS.Types
module L = FStar.List.Tot
module M = FStar.Math.Lemmas

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let parents (n:name) : name & name =
  match n with
  | ES -> (ZERO_SALT,PSK)
  | EEM | CET | ESALT | BIND -> (ES,BOT)
  | BINDER -> (BIND,BOT)
  | HS -> (ESALT,DH)
  | SHT | CHT | HSALT -> (HS,BOT)
  | AS -> (HSALT,ZERO_IKM)
  | CAT | SAT | RM | EAM -> (AS,BOT)
  | PSK -> (RM,BOT)
  | BOT | ZERO_SALT | DH | ZERO_IKM -> (BOT,BOT)

let tls_parents (n:tls_name) : option tls_name & option tls_name =
  match n with
  | T_ES -> (Some T_ZERO_SALT,Some T_PSK)
  | T_EEM | T_CET | T_BIND | T_ESALT -> (Some T_ES,None)
  | T_BINDER -> (Some T_BIND,None)
  | T_HS -> (Some T_ESALT,Some T_KEM)
  | T_SHT | T_CHT | T_HSALT -> (Some T_HS,None)
  | T_AS -> (Some T_HSALT,Some T_ZERO_IKM)
  | T_RM | T_CAT | T_SAT | T_EAM -> (Some T_AS,None)
  | T_PSK -> (Some T_RM,None)
  | T_ZERO_SALT | T_KEM | T_ZERO_IKM -> (None,None)

let optional_name (n:option tls_name) : name =
  match n with | None -> BOT | Some x -> from_tls x

let bertie_parents (n:name) : name & name =
  if n = BOT then (BOT,BOT)
  else let p = tls_parents (to_tls n) in (optional_name (fst p),optional_name (snd p))

let bertie_parents_correct (n:name) : Lemma (parents n == bertie_parents n) =
  match n with
  | BOT | ES | EEM | CET | BIND | BINDER | HS | SHT | CHT | HSALT
  | AS | RM | CAT | SAT | EAM | PSK | ZERO_SALT | ESALT | DH | ZERO_IKM -> ()

let extract_names = [ES; HS; AS]
let extract_parents = [ZERO_SALT; PSK; ESALT; DH; HSALT; ZERO_IKM]
let expand_names = [PSK; ESALT; EEM; CET; BIND; BINDER; SHT; CHT; HSALT; RM; CAT; SAT; EAM]
let expand_parents = [RM; ES; BIND; HS; AS]
let input_names = [RM; ES; BIND; HS; AS; ESALT; HSALT]
// Retained only to state the counterexample to the local Rocq transcription.
let source_output_names = [ES; EEM; CET; BIND; BINDER; HS; SHT; CHT; HSALT; AS; RM; CAT; SAT;
                           EAM; ZERO_SALT; ESALT; DH; ZERO_IKM]

let output_names = [CET; EEM; BINDER; CHT; SHT; CAT; SAT; EAM]

let is_output (n:name) : bool =
  match n with
  | CET | EEM | BINDER | CHT | SHT | CAT | SAT | EAM -> true
  | _ -> false

type output_name = n:name{is_output n}

let phase (n:name) : r:nat{r < 7} =
  match n with
  | BOT | PSK | ZERO_SALT | DH | ZERO_IKM -> 0
  | ES -> 1
  | EEM | CET | BIND | ESALT -> 2
  | BINDER | HS -> 3
  | SHT | CHT | HSALT -> 4
  | AS -> 5
  | RM | CAT | SAT | EAM -> 6

let rank (n:name) (level:nat) : nat = 7 * level + phase n

let parent_level (n:name) (level:nat{n <> PSK \/ level > 0}) : nat =
  if n = PSK then level-1 else level

#push-options "--fuel 24"
let output_membership (n:name) : Lemma (is_output n <==> L.mem n output_names) =
  assert_norm (is_output n <==> L.mem n output_names)

let outputs_are_leaves (n:output_name) (child:name)
  : Lemma (fst (parents child) <> n /\ snd (parents child) <> n)
  = match child with
    | BOT | ES | EEM | CET | BIND | BINDER | HS | SHT | CHT | HSALT
    | AS | RM | CAT | SAT | EAM | PSK | ZERO_SALT | ESALT | DH | ZERO_IKM -> ()

let output_internal_disjoint (n:name)
  : Lemma (L.mem n input_names ==> not (is_output n))
  = assert_norm (L.mem n input_names ==> not (is_output n))

let tls_like_key_schedule (n:name)
  : Lemma
      (parents ZERO_SALT == (BOT,BOT) /\ parents DH == (BOT,BOT) /\
       parents ZERO_IKM == (BOT,BOT) /\ parents ES == (ZERO_SALT,PSK) /\
       parents HS == (ESALT,DH) /\ parents AS == (HSALT,ZERO_IKM) /\
       (n <> BOT /\ not (L.mem n [ZERO_SALT; DH; ZERO_IKM; ES; HS; AS]) ==>
         fst (parents n) <> BOT /\ snd (parents n) == BOT))
  = match n with
    | BOT | ES | EEM | CET | BIND | BINDER | HS | SHT | CHT | HSALT
    | AS | RM | CAT | SAT | EAM | PSK | ZERO_SALT | ESALT | DH | ZERO_IKM -> ()

let extract_parent_membership (n:name)
  : Lemma (L.mem n extract_names ==>
      L.mem (fst (parents n)) extract_parents /\ L.mem (snd (parents n)) extract_parents)
  = assert_norm (L.mem n extract_names ==>
      L.mem (fst (parents n)) extract_parents /\ L.mem (snd (parents n)) extract_parents)

let expand_parent_membership (n:name)
  : Lemma (L.mem n expand_names ==>
      L.mem (fst (parents n)) expand_parents /\ snd (parents n) == BOT)
  = assert_norm (L.mem n expand_names ==>
      L.mem (fst (parents n)) expand_parents /\ snd (parents n) == BOT)
#pop-options

let parent_rank_decreases (n:name) (level:nat)
  : Lemma
      (requires n <> PSK \/ level > 0)
      (ensures
        (fst (parents n) <> BOT ==>
          rank (fst (parents n)) (parent_level n level) < rank n level) /\
        (snd (parents n) <> BOT ==>
          rank (snd (parents n)) (parent_level n level) < rank n level))
  = match n with
    | BOT | ES | EEM | CET | BIND | BINDER | HS | SHT | CHT | HSALT
    | AS | RM | CAT | SAT | EAM | PSK | ZERO_SALT | ESALT | DH | ZERO_IKM -> ()

let serialize (n:name) (level bound index:nat) : nat =
  encode n + 20 * level + index * 20 * (bound+1) + 100

let serialization_components (n:name) (level:nat) (bound:nat{level <= bound}) (index:nat)
  : Lemma
      ((serialize n level bound index - 100) % 20 == encode n /\
       ((serialize n level bound index - 100) / 20) % (bound+1) == level /\
       ((serialize n level bound index - 100) / 20) / (bound+1) == index)
  = M.lemma_div_mod_plus (encode n) (level + index * (bound+1)) 20;
    M.lemma_div_mod_plus level index (bound+1)

let serialization_injective (n1 n2:name) (bound:nat)
  (l1:nat{l1 <= bound}) (l2:nat{l2 <= bound}) (i1 i2:nat)
  : Lemma
      (serialize n1 l1 bound i1 == serialize n2 l2 bound i2 ==>
       n1 == n2 /\ l1 == l2 /\ i1 == i2)
  = serialization_components n1 l1 bound i1;
    serialization_components n2 l2 bound i2;
    encode_injective n1 n2

let base_identifiers_separate (n:name) (level bound index:nat)
  : Lemma (serialize n level bound index >= 100) = ()
