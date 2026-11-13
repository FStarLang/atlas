module TLS.MappingInjective

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module Dep = TLS.Dependencies
module Check = TLS.Check
module Map = TLS.Mapping
module MC = TLS.MappingCorrespondence
module Log = TLS.Log
module Sep = TLS.MappingSeparation
module Checked = TLS.MappingCheckedSeparation
module Evidence = TLS.MappingEvidence
module Part = TLS.OncePartition
module Unique = TLS.OutputUnique
module I = TLS.StoreInvariant

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let invariant (parse:Check.transcript) (m:Map.table) (s:B.state) : prop =
  MC.algorithms m /\ MC.recorded m s /\ Part.partition (s.stores PSK).log /\
  Sep.homomorphic m /\ Evidence.invariant parse m s /\
  I.backed (s.stores BINDER) /\ Unique.log_unique (s.stores BINDER).log

let selected (n:name) : bool =
  n = PSK || n = ES || n = BIND || n = BINDER || Check.separation n

let phase (n:name) : nat =
  if n = PSK then 0 else if n = ES then 1 else if n = BIND then 2 else if n = BINDER then 3 else 4

// Binder checks precede protected outputs, including early traffic outputs.
let measure (h:H.handle) : nat = 5 * H.level h + phase (H.name_of h)

let rec early_level (h:H.handle)
  : Lemma
      (match Check.early_secret h with | None -> True | Some root -> H.level root <= H.level h)
      (decreases h)
  = match h with
    | H.Extract n left _ -> if n <> ES then early_level left
    | H.Expand _ _ parent _ -> early_level parent
    | _ -> ()

let binder_measure (root:H.handle{H.name_of root == ES}) (prefix:bytes)
  : Lemma (measure (Check.binder_handle root prefix) == 5 * H.level root + 3)
  = assert (measure (Check.binder_handle root prefix) == 5 * H.level root + 3) by (
      FStar.Tactics.norm [delta_only [`%measure; `%Check.binder_handle; `%H.level; `%H.name_of; `%phase]; iota; zeta];
      FStar.Tactics.smt ())

let binder_smaller (h:H.handle) (root:H.handle{H.name_of root == ES}) (prefix:bytes)
  : Lemma
      (requires phase (H.name_of h) == 4 /\ H.level root <= H.level h)
      (ensures measure (Check.binder_handle root prefix) < measure h)
  = binder_measure root prefix

let rec separate (parse:Check.transcript) (m:Map.table) (s:B.state) (n:name{selected n})
  (left right:Log.named_handle n) (target:Log.named_handle n)
  : Lemma
      (requires invariant parse m s /\ m left == Some target /\ m right == Some target /\
        ((n == PSK \/ n == ES) ==> (H.level left == 0) == (H.level right == 0)))
      (ensures left == right)
      (decreases measure left)
  = if n = PSK then (
      Sep.psk_translations m s left right target;
      match left,right with
      | H.Expand _ _ parent _,H.Expand _ _ parent' _ ->
        (match m parent,m parent' with
         | Some parent_target,Some _ -> separate parse m s RM parent parent' parent_target
         | _ -> ())
      | _ -> ()
    ) else if n = ES then (
      match left,right with
      | H.Extract _ salt key,H.Extract _ salt' key' ->
        (match salt,salt' with
         | H.ZeroSalt,H.ZeroSalt ->
           (match m key,m key' with
            | Some key_target,Some _ -> separate parse m s PSK key key' key_target
            | _ -> ())
         | _ -> ())
      | _ -> ()
    ) else if n = BIND then (
      Evidence.binder_labels parse m s;
      match left,right with
      | H.Expand _ _ parent _,H.Expand _ _ parent' _ ->
        Sep.labels_separate (H.level parent) (H.level parent');
        (match m parent,m parent' with
         | Some parent_target,Some _ -> separate parse m s ES parent parent' parent_target
         | _ -> ())
      | _ -> ()
    ) else if n = BINDER then (
      match left,right with
      | H.Expand _ _ parent _,H.Expand _ _ parent' _ ->
        (match m parent,m parent' with
         | Some parent_target,Some _ -> separate parse m s BIND parent parent' parent_target
         | _ -> ())
      | _ -> ()
    ) else (
      Checked.parent_shape n;
      match left,right with
      | H.Expand _ _ parent args,H.Expand _ _ parent' _ ->
        early_level parent;
        (match m parent,m parent' with
         | Some parent_target,Some _ ->
           (match parse.mode args with
            | Some (Check.WithoutPSK _) ->
              assert (Check.early_secret parent == Check.early_secret parent');
              if Check.early n then (Sep.early_no_dh parent; Sep.early_no_dh parent')
              else Checked.shares parse parent parent' args;
              Sep.internal_separation m (H.name_of parent) parent parent' parent_target
            | None -> ()
            | Some Check.WithPSK ->
           (match Check.early_secret parent,Check.early_secret parent',parse.binder args with
            | Some root,Some root',Some (prefix,value) ->
              (match m (Check.binder_handle root prefix),m (Check.binder_handle root' prefix) with
               | Some binder_target,Some binder_target' ->
                 (match (s.stores BINDER).keys binder_target,(s.stores BINDER).keys binder_target' with
                  | Some {K.value=_; K.honest=honest},Some {K.value=_; K.honest=honest'} ->
                    Unique.keys_unique (s.stores BINDER) binder_target binder_target' value honest honest';
                    assert (H.level root <= H.level left);
                    assert (phase (H.name_of left) == 4);
                    binder_smaller left root prefix;
                    separate parse m s BINDER (Check.binder_handle root prefix) (Check.binder_handle root' prefix) binder_target;
                    if Check.early n then (Sep.early_no_dh parent; Sep.early_no_dh parent')
                    else Checked.shares parse parent parent' args;
                    Sep.internal_separation m (H.name_of parent) parent parent' parent_target
                  | _ -> ()))
               | _ -> ())
            | _ -> ())
         | _ -> ())
      | _ -> ()
    )

let injective (parse:Check.transcript) (m:Map.table) (s:B.state) (n:name)
  : Lemma
      (requires invariant parse m s /\ (n == BIND \/ n == BINDER \/ Check.separation n))
      (ensures Sep.injective m n)
  = let per_pair (left right:Log.named_handle n) (target:Log.named_handle n) : Lemma
      (m left == Some target /\ m right == Some target ==> left == right)
      = if m left = Some target && m right = Some target then separate parse m s n left right target in
    FStar.Classical.forall_intro (fun left ->
      FStar.Classical.forall_intro (fun right -> FStar.Classical.forall_intro (per_pair left right)))
