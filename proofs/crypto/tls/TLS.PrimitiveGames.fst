module TLS.PrimitiveGames

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module Dep = TLS.Dependencies
module Log = TLS.Log
module K = TLS.Store
module C = TLS.Crypto
module B = TLS.Components
module Core = TLS.Core
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let is_expand (n:name) : bool =
  fst (Dep.parents n) <> BOT && snd (Dep.parents n) = BOT

type expand_name = n:name{is_expand n}

let child (representative:expand_name) (n:name) : bool =
  is_expand n && fst (Dep.parents n) = fst (Dep.parents representative)

let destination_level (representative:expand_name) (level:nat) : nat =
  if representative = PSK then level+1 else level

let xp_names (representative:expand_name) (n:name) : bool =
  n = fst (Dep.parents representative) || child representative n

let xp_policy (representative:expand_name) (level:nat) (bit:bool) : B.policy = {
  ideal=(fun n l ->
    (n = fst (Dep.parents representative) && l = level) ||
    (bit && child representative n && l = destination_level representative level));
  pattern=(fun n -> if n = ESALT then Log.R else Log.D);
  mapping=(fun n -> if n = PSK then Log.Once else Log.NoMap);
  reject_collision=(fun kind -> kind = C.Hash)
}

type xp_request =
  | RegisterParent : H.handle -> bool -> K.tagged -> xp_request
  | ExpandChild : expand_name -> H.handle -> bool -> bytes -> xp_request
  | ReadChild : H.handle -> xp_request
  | Hash : hash_algorithm -> bytes -> xp_request
  | Query : name -> H.handle -> xp_request
  | Unique : n:name -> Log.named_handle n -> bool -> secret -> xp_request

unfold let xp_response (q:xp_request) : Type0 =
  match q with
  | RegisterParent _ _ _ | ExpandChild _ _ _ _ | Unique _ _ _ _ -> H.handle
  | ReadChild _ -> K.tagged & bool
  | Hash _ _ -> secret
  | Query _ _ -> option H.handle

let xp_implementation (representative:expand_name) (level:nat) (q:xp_request)
  : O.code B.request B.response (xp_response q) =
  match q as q' returns O.code B.request B.response (xp_response q') with
  | RegisterParent h honest key ->
    O.invoke (B.Set (fst (Dep.parents representative)) (Some level) h honest key)
  | ExpandChild n parent resuming args ->
    if child representative n && H.level parent = level
    then Core.expand (level+1) n parent resuming args
    else O.Fail
  | ReadChild h ->
    if child representative (H.name_of h) && H.level h = destination_level representative level
    then O.invoke (B.Get (H.name_of h) h)
    else O.Fail
  | Hash a args -> O.invoke (B.Eval (C.HashInput a args))
  | Query n h ->
    if xp_names representative n then O.invoke (B.QueryLog n h) else O.Fail
  | Unique n h honest key ->
    if xp_names representative n then O.invoke (B.Unique n h honest key) else O.Fail

let xp_observe (p:C.primitives) (representative:expand_name) (level:nat) (bit:bool)
  (adversary:O.code xp_request xp_response bool) (on_win:bool) : D.dist bool =
  E.observe (O.link adversary (xp_implementation representative level))
    (B.step p (xp_policy representative level bit)) (D.Return B.initial) on_win

type extract_name = n:name{H.is_extract n}

let xt_names (target:extract_name) (n:name) : bool =
  n = target || n = fst (Dep.parents target) || n = snd (Dep.parents target)

let xt_policy (target:extract_name) (level:nat) (bit:bool) : B.policy = {
  ideal=(fun n l ->
    l = level &&
    ((target = ES && n = PSK) || (target = HS && n = ESALT) ||
     (target = AS && n = HSALT) || (bit && n = target)));
  pattern=(fun n -> if n = ESALT then Log.R else if n = DH then Log.Z else Log.D);
  mapping=(fun n -> if n = PSK then Log.Once else if n = DH then Log.Unlimited else Log.NoMap);
  reject_collision=(fun _ -> false)
}

type xt_request =
  | RegisterInput : name -> H.handle -> bool -> K.tagged -> xt_request
  | Extract : H.handle -> H.handle -> xt_request
  | Read : name -> nat -> H.handle -> xt_request
  | QueryXT : name -> H.handle -> xt_request
  | UniqueXT : n:name -> Log.named_handle n -> bool -> secret -> xt_request

unfold let xt_response (q:xt_request) : Type0 =
  match q with
  | RegisterInput _ _ _ _ | Extract _ _ | UniqueXT _ _ _ _ -> H.handle
  | Read _ _ _ -> K.tagged & bool
  | QueryXT _ _ -> option H.handle

let xt_implementation (target:extract_name) (level:nat) (q:xt_request)
  : O.code B.request B.response (xt_response q) =
  match q as q' returns O.code B.request B.response (xt_response q') with
  | RegisterInput n h honest key ->
    if (target = ES && n = PSK) || (target = HS && (n = ESALT || n = DH)) ||
       (target = AS && n = HSALT)
    then O.invoke (B.Set n (if n = DH then None else Some level) h honest key)
    else O.Fail
  | Extract left right ->
    let h = H.Extract target left right in
    if H.level h = level then Core.extract (target = HS) level target left right else O.Fail
  | Read n l h ->
    if (n = target && l = level && H.level h = level) ||
       (l <> level && n = snd (Dep.parents target) && target <> ES) ||
       (l <> level && target = ES && n = ZERO_SALT)
    then O.invoke (B.Get n h)
    else O.Fail
  | QueryXT n h ->
    if xt_names target n then O.invoke (B.QueryLog n h) else O.Fail
  | UniqueXT n h honest key ->
    if xt_names target n then O.invoke (B.Unique n h honest key) else O.Fail

let xt_observe (p:C.primitives) (target:extract_name) (level:nat) (bit:bool)
  (adversary:O.code xt_request xt_response bool) (on_win:bool) : D.dist bool =
  E.observe (O.link adversary (xt_implementation target level))
    (B.step p (xt_policy target level bit)) (D.Return B.initial) on_win

let xp_parent_not_exported (representative:expand_name) (level:nat) (parent:H.handle)
  : Lemma
      (requires H.name_of parent == fst (Dep.parents representative))
      (ensures xp_implementation representative level (ReadChild parent) == O.Fail)
  = match representative with
    | EEM | CET | BIND | BINDER | SHT | CHT | HSALT | RM | CAT | SAT | EAM | PSK | ESALT -> ()

let xp_honest_parent_sampled (representative:expand_name) (level:nat) (bit:bool)
  : Lemma ((xp_policy representative level bit).ideal (fst (Dep.parents representative)) level)
  = ()

type sodh_request =
  | GenerateDH : nat -> sodh_request
  | CombineDH : nat -> nat -> sodh_request
  | RegisterSalt : H.handle -> bool -> K.tagged -> sodh_request
  | ExtractHS : H.handle -> H.handle -> sodh_request
  | ReadHS : H.handle -> sodh_request

unfold let sodh_response (q:sodh_request) : Type0 =
  match q with
  | GenerateDH _ -> nat
  | ReadHS _ -> K.tagged & bool
  | _ -> H.handle

let sodh_policy : B.policy = {
  ideal=(fun _ _ -> false);
  pattern=(fun n -> if n = ESALT then Log.R else if n = DH then Log.Z else Log.D);
  mapping=(fun n -> if n = DH then Log.Unlimited else Log.NoMap);
  reject_collision=(fun _ -> false)
}

let sodh_implementation (dh:Core.dh) (max_level:nat) (bit:bool) (q:sodh_request)
  : O.code B.request B.response (sodh_response q) =
  match q as q' returns O.code B.request B.response (sodh_response q') with
  | GenerateDH group -> Core.implementation dh bit max_level (Core.Generate group)
  | CombineDH x y -> Core.implementation dh bit max_level (Core.Combine x y)
  | RegisterSalt h honest key ->
    if H.level h <= max_level
    then O.invoke (B.Set ESALT (Some (H.level h)) h honest key)
    else O.Fail
  | ExtractHS left right -> Core.extract bit max_level HS left right
  | ReadHS h ->
    if H.level h <= max_level then O.invoke (B.Get HS h) else O.Fail

let sodh_observe (p:C.primitives) (dh:Core.dh) (max_level:nat) (bit:bool)
  (adversary:O.code sodh_request sodh_response bool) (on_win:bool) : D.dist bool =
  E.observe (O.link adversary (sodh_implementation dh max_level bit))
    (B.step p sodh_policy) (D.Return B.initial) on_win

type pi_family = | EarlySalt | Outputs

let pi_parent (family:pi_family) (n:name) : bool =
  match family with
  | EarlySalt -> n = ES
  | Outputs -> n = ES || n = BIND || n = HS || n = AS

let pi_child (family:pi_family) (n:name) : bool =
  is_expand n && pi_parent family (fst (Dep.parents n))

let pi_root (family:pi_family) (n:name) : bool =
  pi_parent family n && not (pi_child family n && not (Dep.is_output n))

let pi_policy (family:pi_family) (strong:bool) : B.policy = {
  ideal=(fun _ _ -> true);
  pattern=(fun n ->
    if not strong then Log.D
    else match family with
         | EarlySalt -> if pi_child EarlySalt n then Log.R else Log.D
         | Outputs -> if Dep.is_output n then Log.F else Log.D);
  mapping=(fun _ -> Log.NoMap);
  reject_collision=(fun kind -> kind = C.Hash)
}

let pi_implementation (family:pi_family) (max_level:nat) (q:xp_request)
  : O.code B.request B.response (xp_response q) =
  match q as q' returns O.code B.request B.response (xp_response q') with
  | RegisterParent h honest key ->
    if pi_root family (H.name_of h) && H.level h <= max_level
    then O.invoke (B.Set (H.name_of h) (Some (H.level h)) h honest key)
    else O.Fail
  | ExpandChild n parent resuming args ->
    if pi_child family n then Core.expand max_level n parent resuming args else O.Fail
  | ReadChild h ->
    if pi_child family (H.name_of h) && not (pi_parent family (H.name_of h)) &&
       H.level h <= max_level
    then O.invoke (B.Get (H.name_of h) h)
    else O.Fail
  | Hash a args -> O.invoke (B.Eval (C.HashInput a args))
  | Query _ _ | Unique _ _ _ _ -> O.Fail

let pi_observe (p:C.primitives) (family:pi_family) (max_level:nat) (strong:bool)
  (adversary:O.code xp_request xp_response bool) (on_win:bool) : D.dist bool =
  E.observe (O.link adversary (pi_implementation family max_level))
    (B.step p (pi_policy family strong)) (D.Return B.initial) on_win
