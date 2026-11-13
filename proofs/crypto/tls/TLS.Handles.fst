module TLS.Handles

open TLS.Types
module Dep = TLS.Dependencies

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

// Handles contain public derivation data, never stored secret values.
type raw =
  | ApplicationPSK : identifier:nat -> hash_algorithm -> raw
  | DiffieHellman : low:nat -> high:nat{low <= high} -> raw
  | NoPSK : hash_algorithm -> raw
  | NoDH : hash_algorithm -> raw
  | ZeroSalt : raw
  | ZeroIKM : hash_algorithm -> raw
  | Extract : name -> raw -> raw -> raw
  | Expand : name -> label:bytes -> raw -> arguments:bytes -> raw

let name_of (h:raw) : name =
  match h with
  | ApplicationPSK _ _ | NoPSK _ -> PSK
  | DiffieHellman _ _ | NoDH _ -> DH
  | ZeroSalt -> ZERO_SALT
  | ZeroIKM _ -> ZERO_IKM
  | Extract n _ _ | Expand n _ _ _ -> n

let rec algorithm (h:raw) : Tot (option hash_algorithm) (decreases h) =
  match h with
  | ApplicationPSK _ a | NoPSK a | ZeroIKM a -> Some a
  | DiffieHellman _ _ | NoDH _ | ZeroSalt -> None
  | Extract _ left right ->
    (match algorithm left with | None -> algorithm right | Some a -> Some a)
  | Expand _ _ parent _ -> algorithm parent

let rec level (h:raw) : Tot nat (decreases h) =
  match h with
  | ApplicationPSK _ _ | NoPSK _ | NoDH _ | ZeroIKM _ | DiffieHellman _ _ | ZeroSalt -> 0
  | Extract _ left right ->
    if level left >= level right then level left else level right
  | Expand n _ parent _ -> level parent + (if n = PSK then 1 else 0)

let compatible (left right:option hash_algorithm) : bool =
  match left,right with
  | Some a,Some b -> a = b
  | _ -> true

let is_extract (n:name) : bool =
  match n with | ES | HS | AS -> true | _ -> false

let rec valid (h:raw) : Tot bool (decreases h) =
  match h with
  | ApplicationPSK _ _ | NoPSK _ | NoDH _ | ZeroIKM _ | DiffieHellman _ _ | ZeroSalt -> true
  | Extract n left right ->
    is_extract n && valid left && valid right &&
    name_of left = fst (Dep.parents n) && name_of right = snd (Dep.parents n) &&
    compatible (algorithm left) (algorithm right)
  | Expand n _ parent _ ->
    valid parent && name_of parent = fst (Dep.parents n) &&
    fst (Dep.parents n) <> BOT && snd (Dep.parents n) = BOT

type handle = h:raw{valid h}
type output_handle = h:handle{Dep.is_output (name_of h)}

let dh_untagged (h:handle)
  : Lemma (name_of h == DH ==> algorithm h == None)
  = match h with
    | Extract n _ _ | Expand n _ _ _ -> (match n with | DH -> () | _ -> ())
    | _ -> ()

let public_level (h:handle)
  : Lemma
      (name_of h = DH || name_of h = ZERO_SALT || name_of h = ZERO_IKM ==> level h == 0)
  = match h with
    | Extract n _ _ | Expand n _ _ _ ->
      (match n with | DH | ZERO_SALT | ZERO_IKM -> () | _ -> ())
    | _ -> ()

let rec algorithm_shape (h:handle)
  : Lemma
      (if name_of h = DH || name_of h = ZERO_SALT
       then algorithm h == None
       else Some? (algorithm h))
      (decreases h)
  = match h with
    | Extract n left right ->
      algorithm_shape left;
      algorithm_shape right;
      (match n with | ES | HS | AS -> () | _ -> ())
    | Expand n _ parent _ ->
      algorithm_shape parent;
      (match n with
       | EEM | CET | BIND | BINDER | SHT | CHT | HSALT | RM | CAT | SAT | EAM | PSK | ESALT -> ()
       | _ -> ())
    | _ -> ()

let dh_handle (x y:nat) : handle =
  if x <= y then DiffieHellman x y else DiffieHellman y x

let dh_symmetric (x y:nat) : Lemma (dh_handle x y == dh_handle y x) = ()

let measure (h:raw) : nat = Dep.rank (name_of h) (level h)

let rank_mono (n:name) (lower upper:nat)
  : Lemma (lower <= upper ==> Dep.rank n lower <= Dep.rank n upper)
  = ()

let parents_smaller (h:handle)
  : Lemma
      (match h with
       | Extract _ left right -> measure left < measure h /\ measure right < measure h
       | Expand _ _ parent _ -> measure parent < measure h
       | _ -> True)
  = match h with
    | Extract n left right ->
      Dep.parent_rank_decreases n (level h);
      rank_mono (name_of left) (level left) (level h);
      rank_mono (name_of right) (level right) (level h)
    | Expand n _ parent _ ->
      Dep.parent_rank_decreases n (level h)
    | _ -> ()

let expansion_identity (n1 n2:name) (l1 l2:bytes) (p1 p2:raw) (a1 a2:bytes)
  : Lemma
      (Expand n1 l1 p1 a1 == Expand n2 l2 p2 a2 <==>
       n1 == n2 /\ l1 == l2 /\ p1 == p2 /\ a1 == a2)
  = ()

let extraction_identity (n1 n2:name) (left1 right1 left2 right2:raw)
  : Lemma
      (Extract n1 left1 right1 == Extract n2 left2 right2 <==>
       n1 == n2 /\ left1 == left2 /\ right1 == right2)
  = ()

let output_cannot_be_parent (h:output_handle) (child:handle)
  : Lemma
      (match child with
       | Extract _ left right -> left <> h /\ right <> h
       | Expand _ _ parent _ -> parent <> h
       | _ -> True)
  = match child with
    | Extract n _ _ | Expand n _ _ _ -> Dep.outputs_are_leaves (name_of h) n
    | _ -> ()
