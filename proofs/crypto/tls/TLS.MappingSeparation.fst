module TLS.MappingSeparation

open TLS.Types
module H = TLS.Handles
module B = TLS.Components
module Log = TLS.Log
module Map = TLS.Mapping
module MC = TLS.MappingCorrespondence
module Part = TLS.OncePartition
module Labels = TLS.KeySchedule
module Check = TLS.Check

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let injective (m:Map.table) (n:name) : prop =
  forall (left right target:Log.named_handle n).
    m left == Some target /\ m right == Some target ==> left == right

let direct (m:Map.table) (n:name) : prop =
  forall (h:Log.named_handle n) target. m h == Some target ==> MC.translate m h == Some target

let psk_root (m:Map.table) (h:Log.named_handle PSK)
  : Lemma
      (match MC.translate m h with
       | None -> True
       | Some translated -> (H.level translated == 0) == (H.level h == 0))
  = match h with
    | H.Expand _ _ parent _ -> (match m parent with | None | Some _ -> ())
    | _ -> ()

let psk_sources (m:Map.table) (left right:Log.named_handle PSK)
  : Lemma
      (requires injective m RM /\ Some? (MC.translate m left) /\ MC.translate m left == MC.translate m right)
      (ensures left == right)
  = match left,right with
    | H.Expand _ _ parent _,H.Expand _ _ parent' _ ->
      (match m parent,m parent' with | Some _,Some _ -> () | _ -> ())
    | _ -> ()

let psk_translations (m:Map.table) (s:B.state) (left right:Log.named_handle PSK) (target:Log.named_handle PSK)
  : Lemma
      (requires MC.algorithms m /\ MC.recorded m s /\ Part.partition (s.stores PSK).log /\
        m left == Some target /\ m right == Some target /\ (H.level left == 0) == (H.level right == 0))
      (ensures Some? (MC.translate m left) /\ MC.translate m left == MC.translate m right)
  = MC.shape m left;
    MC.shape m right;
    psk_root m left;
    psk_root m right;
    match MC.translate m left,MC.translate m right with
    | Some left',Some right' ->
      Log.lookup_member left' (s.stores PSK).log.entries;
      Log.lookup_member right' (s.stores PSK).log.entries;
      (match Log.lookup left' (s.stores PSK).log.entries,Log.lookup right' (s.stores PSK).log.entries with
       | Some _,Some _ -> ()
       | _ -> ())
    | _ -> ()

let psk (m:Map.table) (s:B.state) (left right:Log.named_handle PSK) (target:Log.named_handle PSK)
  : Lemma
      (requires MC.algorithms m /\ MC.recorded m s /\ Part.partition (s.stores PSK).log /\ injective m RM /\
        m left == Some target /\ m right == Some target /\ (H.level left == 0) == (H.level right == 0))
      (ensures left == right)
  = psk_translations m s left right target;
    psk_sources m left right

let early (m:Map.table) (s:B.state) (left right:Log.named_handle ES) (target:Log.named_handle ES)
  : Lemma
      (requires MC.algorithms m /\ MC.recorded m s /\ Part.partition (s.stores PSK).log /\ injective m RM /\
        direct m ES /\ m left == Some target /\ m right == Some target /\
        (H.level left == 0) == (H.level right == 0))
      (ensures left == right)
  = match left,right with
    | H.Extract _ salt key,H.Extract _ salt' key' ->
      (match salt,salt' with
       | H.ZeroSalt,H.ZeroSalt ->
         (match m key,m key' with
          | Some key_target,Some _ -> psk m s key key' key_target
          | _ -> ())
       | _ -> ())
    | _ -> ()

let binder_labels (m:Map.table) : prop =
  forall (h:Log.named_handle BIND). Some? (m h) ==>
    (match h with
     | H.Expand _ label parent _ ->
       label == Labels.label_bytes (if H.level parent > 0 then Labels.ResumptionBinder else Labels.ExternalBinder)
     | _ -> False)

let labels_separate (left right:nat)
  : Lemma
      (requires
        Labels.label_bytes (if left > 0 then Labels.ResumptionBinder else Labels.ExternalBinder) ==
        Labels.label_bytes (if right > 0 then Labels.ResumptionBinder else Labels.ExternalBinder))
      (ensures (left == 0) == (right == 0))
  = if left > 0 then (if right > 0 then () else ()) else (if right > 0 then () else ())

let bind (m:Map.table) (s:B.state) (left right:Log.named_handle BIND) (target:Log.named_handle BIND)
  : Lemma
      (requires MC.algorithms m /\ MC.recorded m s /\ Part.partition (s.stores PSK).log /\ injective m RM /\
        direct m ES /\ direct m BIND /\ binder_labels m /\ m left == Some target /\ m right == Some target)
      (ensures left == right)
  = match left,right with
    | H.Expand _ _ parent _,H.Expand _ _ parent' _ ->
      labels_separate (H.level parent) (H.level parent');
      (match m parent,m parent' with
       | Some parent_target,Some _ -> early m s parent parent' parent_target
       | _ -> ())
    | _ -> ()

let binder (m:Map.table) (left right:Log.named_handle BINDER) (target:Log.named_handle BINDER)
  : Lemma
      (requires injective m BIND /\ direct m BINDER /\ m left == Some target /\ m right == Some target)
      (ensures left == right)
  = match left,right with
    | H.Expand _ _ parent _,H.Expand _ _ parent' _ ->
      (match m parent,m parent' with | Some _,Some _ -> () | _ -> ())
    | _ -> ()

let homomorphic (m:Map.table) : prop =
  forall n. n <> PSK /\ n <> DH ==> direct m n

let internal (n:name) : bool =
  n = ES || n = ESALT || n = HS || n = HSALT || n = AS

let rec early_no_dh (h:H.handle)
  : Lemma
      (requires H.name_of h == ES \/ H.name_of h == ESALT)
      (ensures Check.dh_handle h == None)
      (decreases h)
  = match h with
    | H.Extract _ salt _ -> (match salt with | H.ZeroSalt -> () | _ -> ())
    | H.Expand _ _ parent _ -> early_no_dh parent
    | _ -> ()

let rec internal_separation (m:Map.table) (n:name{internal n})
  (left right:Log.named_handle n) (target:Log.named_handle n)
  : Lemma
      (requires homomorphic m /\ m left == Some target /\ m right == Some target /\
        Check.early_secret left == Check.early_secret right /\ Check.dh_handle left == Check.dh_handle right)
      (ensures left == right)
      (decreases left)
  = match left,right with
    | H.Extract _ parent key,H.Extract _ parent' key' ->
      if n = ES then ()
      else (
        if n = HS then (early_no_dh parent; early_no_dh parent');
        match m parent,m parent',m key,m key' with
        | Some parent_target,Some _,Some _,Some _ ->
          internal_separation m (H.name_of parent) parent parent' parent_target
        | _ -> ()
      )
    | H.Expand _ _ parent _,H.Expand _ _ parent' _ ->
      (match m parent,m parent' with
       | Some parent_target,Some _ -> internal_separation m (H.name_of parent) parent parent' parent_target
       | _ -> ())
    | _ -> ()
