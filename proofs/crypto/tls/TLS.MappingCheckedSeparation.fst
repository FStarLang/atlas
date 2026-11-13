module TLS.MappingCheckedSeparation

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module I = TLS.StoreInvariant
module Dep = TLS.Dependencies
module Log = TLS.Log
module Map = TLS.Mapping
module Check = TLS.Check
module Sep = TLS.MappingSeparation
module Unique = TLS.OutputUnique

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let binder_check (parse:Check.transcript) (m:Map.table) (s:B.state) (parent:H.handle) (args:bytes) : bool =
  match Check.early_secret parent,parse.binder args with
  | Some root,Some (prefix,value) ->
    (match m (Check.binder_handle root prefix) with
     | None -> false
     | Some target ->
       (match (s.stores BINDER).keys target with | None -> false | Some stored -> stored.value = value))
  | _ -> false

let shares_check (parse:Check.transcript) (parent:H.handle) (args:bytes) : bool =
  match Check.dh_handle parent,parse.shares args with
  | Some expected,Some actual -> expected = actual
  | _ -> false

let root_check (parse:Check.transcript) (m:Map.table) (s:B.state) (parent:H.handle) (args:bytes) : bool =
  match parse.mode args with
  | Some (Check.WithoutPSK a) -> Check.early_secret parent = Some (Check.no_psk_root a)
  | Some Check.WithPSK -> Check.uses_psk parent && binder_check parse m s parent args
  | None -> false

let check (parse:Check.transcript) (m:Map.table) (s:B.state) (n:name) (parent:H.handle) (args:bytes) : bool =
  root_check parse m s parent args && (Check.early n || shares_check parse parent args)

let binders (parse:Check.transcript) (m:Map.table) (s:B.state) (left right:H.handle) (args:bytes)
  : Lemma
      (requires I.backed (s.stores BINDER) /\ Unique.log_unique (s.stores BINDER).log /\ Sep.injective m BINDER /\
        binder_check parse m s left args /\ binder_check parse m s right args)
      (ensures Check.early_secret left == Check.early_secret right)
  = match Check.early_secret left,Check.early_secret right,parse.binder args with
    | Some root,Some root',Some (prefix,value) ->
      (match m (Check.binder_handle root prefix),m (Check.binder_handle root' prefix) with
       | Some target,Some target' ->
         (match (s.stores BINDER).keys target,(s.stores BINDER).keys target' with
          | Some {K.value=_; K.honest=honest_left},Some {K.value=_; K.honest=honest_right} ->
            Unique.keys_unique (s.stores BINDER) target target' value honest_left honest_right
          | _ -> ())
       | _ -> ())
    | _ -> ()

let roots (parse:Check.transcript) (m:Map.table) (s:B.state) (left right:H.handle) (args:bytes)
  : Lemma
      (requires I.backed (s.stores BINDER) /\ Unique.log_unique (s.stores BINDER).log /\ Sep.injective m BINDER /\
        root_check parse m s left args /\ root_check parse m s right args)
      (ensures Check.early_secret left == Check.early_secret right)
  = match parse.mode args with
    | Some Check.WithPSK -> binders parse m s left right args
    | Some (Check.WithoutPSK _) | None -> ()

let shares (parse:Check.transcript) (left right:H.handle) (args:bytes)
  : Lemma
      (requires shares_check parse left args /\ shares_check parse right args)
      (ensures Check.dh_handle left == Check.dh_handle right)
  = match Check.dh_handle left,Check.dh_handle right,parse.shares args with
    | Some _,Some _,Some _ -> ()
    | _ -> ()

let parent_shape (n:name)
  : Lemma
      (requires Check.separation n /\ n <> BIND)
      (ensures Sep.internal (fst (Dep.parents n)) /\ (Check.early n ==> fst (Dep.parents n) == ES))
  = match n with
    | CET | EEM | CHT | SHT | CAT | SAT | EAM | RM -> ()
    | _ -> ()

let parents (parse:Check.transcript) (m:Map.table) (s:B.state)
  (n:name{Check.separation n /\ n <> BIND})
  (left right:Log.named_handle (fst (Dep.parents n))) (target:Log.named_handle (fst (Dep.parents n))) (args:bytes)
  : Lemma
      (requires I.backed (s.stores BINDER) /\ Unique.log_unique (s.stores BINDER).log /\ Sep.injective m BINDER /\
        Sep.homomorphic m /\ m left == Some target /\ m right == Some target /\
        check parse m s n left args /\ check parse m s n right args)
      (ensures left == right)
  = parent_shape n;
    roots parse m s left right args;
    if Check.early n then (Sep.early_no_dh left; Sep.early_no_dh right) else shares parse left right args;
    Sep.internal_separation m (fst (Dep.parents n)) left right target

let checked (parse:Check.transcript) (m:Map.table) (s:B.state) (h:H.handle) : bool =
  match h with
  | H.Expand n _ parent args -> if Check.separation n && n <> BIND then check parse m s n parent args else true
  | _ -> true

let separate (parse:Check.transcript) (m:Map.table) (s:B.state)
  (n:name{Check.separation n /\ n <> BIND}) (left right:Log.named_handle n) (target:Log.named_handle n)
  : Lemma
      (requires I.backed (s.stores BINDER) /\ Unique.log_unique (s.stores BINDER).log /\ Sep.injective m BINDER /\
        Sep.homomorphic m /\ m left == Some target /\ m right == Some target /\
        checked parse m s left /\ checked parse m s right)
      (ensures left == right)
  = match left,right with
    | H.Expand _ _ parent args,H.Expand _ _ parent' _ ->
      (match m parent,m parent' with
       | Some parent_target,Some _ -> parents parse m s n parent parent' parent_target args
       | _ -> ())
    | _ -> ()
