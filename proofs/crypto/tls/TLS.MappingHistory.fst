module TLS.MappingHistory

open TLS.Types
module H = TLS.Handles
module B = TLS.Components
module Log = TLS.Log
module I = TLS.StoreInvariant
module M = TLS.StoreMetadata
module S = TLS.StateInvariant
module Map = TLS.Mapping
module MC = TLS.MappingCorrespondence
module LE = TLS.LogExtension
module SE = TLS.StateExtension
module Checked = TLS.MappingCheckedSeparation
module Check = TLS.Check

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let extends (before after:Map.table) : prop =
  forall h target. before h == Some target ==> after h == Some target

let invariant (m:Map.table) (s:B.state) : prop = MC.algorithms m /\ MC.recorded m s

let translate (before after:Map.table) (h:H.handle) (translated:H.raw)
  : Lemma
      (requires extends before after /\ MC.translate before h == Some translated)
      (ensures MC.translate after h == Some translated)
  = match h with
    | H.Extract _ left right ->
      (match before left,before right with | Some _,Some _ -> () | _ -> ())
    | H.Expand _ _ parent _ -> (match before parent with | None | Some _ -> ())
    | _ -> ()

let put_extends (m:Map.table) (h:H.handle) (target:H.handle{H.name_of target == H.name_of h})
  : Lemma
      (requires m h == None \/ m h == Some target)
      (ensures extends m (Map.put m h target))
  = let per_handle (other:H.handle) : Lemma
      (forall old. m other == Some old ==> (Map.put m h target) other == Some old)
      = if other <> h then Map.lookup_frame m h target other in
    FStar.Classical.forall_intro per_handle

let frame (m:Map.table) (before after:B.state)
  : Lemma
      (requires invariant m before /\ LE.extends before after)
      (ensures invariant m after)
  = let per_handle (h:H.handle) : Lemma
      (match m h with
       | None -> True
       | Some target -> exists translated. MC.translate m h == Some translated /\
           Log.query translated (after.stores (H.name_of h)).log == Some target)
      = match m h,MC.translate m h with
        | Some target,Some translated -> LE.query before after (H.name_of h) translated target
        | _ -> () in
    FStar.Classical.forall_intro per_handle

let advance (limit:nat) (m:Map.table) (before after:B.state) (h:H.handle) (translated:H.raw)
  (target:H.handle{H.name_of target == H.name_of h})
  : Lemma
      (requires invariant m before /\ S.invariant limit after /\ LE.extends before after /\
        MC.translate m h == Some translated /\ Log.query translated (after.stores (H.name_of h)).log == Some target)
      (ensures invariant (Map.put m h target) after /\ extends m (Map.put m h target))
  = MC.shape m h;
    S.store limit after (H.name_of h);
    M.query_algorithm limit translated target (after.stores (H.name_of h));
    (match m h with
     | None -> ()
     | Some old -> LE.query before after (H.name_of h) translated old);
    put_extends m h target;
    let per_algorithm (other:H.handle) : Lemma
      (match (Map.put m h target) other with | None -> True | Some mapped -> H.algorithm mapped == H.algorithm other)
      = if other <> h then Map.lookup_frame m h target other in
    FStar.Classical.forall_intro per_algorithm;
    assert (MC.algorithms (Map.put m h target));
    let per_handle (other:H.handle) : Lemma
      (match (Map.put m h target) other with
       | None -> True
       | Some mapped -> exists raw. MC.translate (Map.put m h target) other == Some raw /\
           Log.query raw (after.stores (H.name_of other)).log == Some mapped)
      = if other = h then translate m (Map.put m h target) h translated
        else (
          Map.lookup_frame m h target other;
          match m other,MC.translate m other with
          | Some mapped,Some raw ->
            translate m (Map.put m h target) other raw;
            LE.query before after (H.name_of other) raw mapped
          | _ -> ()
        ) in
    FStar.Classical.forall_intro per_handle;
    assert (MC.recorded (Map.put m h target) after)

let available (limit:nat) (m:Map.table) (s:B.state)
  : Lemma
      (requires invariant m s /\ S.invariant limit s)
      (ensures MC.available m s)
  = let per_handle (h:H.handle) : Lemma
      (match m h with | None -> True | Some target -> S.available target s)
      = S.store limit s (H.name_of h);
        match m h,MC.translate m h with
        | Some target,Some translated ->
          Log.lookup_member translated (s.stores (H.name_of h)).log.entries;
          (match Log.lookup translated (s.stores (H.name_of h)).log.entries with
           | None -> ()
           | Some entry -> assert (I.entry_consistent (s.stores (H.name_of h)) entry))
        | _ -> () in
    FStar.Classical.forall_intro per_handle

let binder_frame (parse:Check.transcript) (m m':Map.table) (before after:B.state) (parent:H.handle) (args:bytes)
  : Lemma
      (requires extends m m' /\ SE.extends before after /\ Checked.binder_check parse m before parent args)
      (ensures Checked.binder_check parse m' after parent args)
  = match Check.early_secret parent,parse.binder args with
    | Some root,Some (prefix,_) ->
      (match m (Check.binder_handle root prefix) with
       | None -> ()
       | Some target ->
         (match (before.stores BINDER).keys target with
          | None -> ()
          | Some value -> SE.lookup before after BINDER target value))
    | _ -> ()

let checked_frame (parse:Check.transcript) (m m':Map.table) (before after:B.state) (h:H.handle)
  : Lemma
      (requires extends m m' /\ SE.extends before after /\ Checked.checked parse m before h)
      (ensures Checked.checked parse m' after h)
  = match h with
    | H.Expand n _ parent args ->
      if Check.separation n && n <> BIND then
        (match parse.mode args with
         | Some Check.WithPSK -> binder_frame parse m m' before after parent args
         | Some (Check.WithoutPSK _) | None -> ())
    | _ -> ()

let initial () : Lemma (invariant Map.initial B.initial) = MC.initial ()
