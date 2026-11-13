module TLS.RegistrationCollision

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module Log = TLS.Log
module K = TLS.Store
module B = TLS.Components
module M = TLS.StoreMetadata
module Map = TLS.Mapping
module J = TLS.MappingCorrespondence
module Once = TLS.OnceMapping
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let collision (#n:name) (key:secret) (entries:list (Log.entry n)) : prop =
  exists (old:Log.entry n).
    L.mem old entries /\ H.level old.source == 0 /\ not old.honest /\ old.value == key

let transport (#n:name) (key:secret) (left right:list (Log.entry n))
  (law:(old:Log.entry n{L.mem old left /\ H.level old.source == 0 /\
      not old.honest /\ old.value == key} -> Lemma (collision key right)))
  : Lemma (collision key left ==> collision key right)
  = let per_entry (old:Log.entry n) : Lemma
      (L.mem old left /\ H.level old.source == 0 /\ not old.honest /\ old.value == key ==>
        collision key right)
      = if L.mem old left && H.level old.source = 0 && not old.honest && old.value = key then law old in
    FStar.Classical.forall_intro per_entry

let correspondence (m:Map.table) (original canonical:B.state) (limit:nat) (key:secret)
  : Lemma
      (requires J.relation m original canonical /\
        M.invariant limit (original.stores PSK) /\ M.invariant limit (canonical.stores PSK))
      (ensures (collision key (original.stores PSK).log.entries <==>
        collision key (canonical.stores PSK).log.entries))
  = let forward (old:Log.entry PSK{L.mem old (original.stores PSK).log.entries /\
        H.level old.source == 0 /\ not old.honest /\ old.value == key})
      : Lemma (collision key (canonical.stores PSK).log.entries)
      = J.psk_zero_root old.source;
        J.original_root_entry m original canonical limit PSK old;
        Log.lookup_member old.source (canonical.stores PSK).log.entries;
        match Log.lookup old.source (canonical.stores PSK).log.entries with | None | Some _ -> () in
    let backward (mapped:Log.entry PSK{L.mem mapped (canonical.stores PSK).log.entries /\
        H.level mapped.source == 0 /\ not mapped.honest /\ mapped.value == key})
      : Lemma (collision key (original.stores PSK).log.entries)
      = J.psk_zero_root mapped.source;
        J.root_entry m original canonical limit PSK mapped;
        Log.lookup_member mapped.source (original.stores PSK).log.entries;
        match Log.lookup mapped.source (original.stores PSK).log.entries with | None | Some _ -> () in
    transport key (original.stores PSK).log.entries (canonical.stores PSK).log.entries forward;
    transport key (canonical.stores PSK).log.entries (original.stores PSK).log.entries backward

let rec action (#n:name) (honest:bool) (key:secret) (entries:list (Log.entry n))
  : Lemma
      (Log.collision_action Log.A 0 honest key entries <> Log.Win /\
       (Log.collision_action Log.A 0 honest key entries == Log.Abort <==>
        not honest /\ collision key entries))
  = match entries with
    | [] -> ()
    | old::rest ->
      action honest key rest;
      if old.value = key && not honest && not old.honest && H.level old.source = 0 then (
        assert (collision key entries)
      )

let rec no_mapping (#n:name) (level:nat) (honest:bool) (key:secret) (used:bool)
  (entries:list (Log.entry n))
  : Lemma (Log.find_mapping Log.NoMap level honest key used entries == None)
  = match entries with | [] -> () | _::rest -> no_mapping level honest key used rest

let no_map_rejects (#n:name) (s:Log.log n) (h:Log.named_handle n) (honest:bool) (key:secret)
  : Lemma
      (requires H.level h == 0)
      (ensures (Log.unq Log.A Log.NoMap h honest key s == Log.Rejected <==>
        not honest /\ collision key s.entries))
  = no_mapping 0 honest key (L.mem key s.mapped) s.entries;
    action honest key s.entries;
    match Log.collision_action Log.A 0 honest key s.entries with | Log.Allow | Log.Abort | Log.Win -> ()

let once_rejects (#n:name) (s:Log.log n) (h:Log.named_handle n) (honest:bool) (key:secret)
  : Lemma
      (requires Once.invariant s /\ H.level h == 0)
      (ensures (Log.unq Log.A Log.Once h honest key s == Log.Rejected <==>
        not honest /\ collision key s.entries))
  = match Log.find_mapping Log.Once 0 honest key (L.mem key s.mapped) s.entries with
    | None ->
      action honest key s.entries;
      (match Log.collision_action Log.A 0 honest key s.entries with | Log.Allow | Log.Abort | Log.Win -> ())
    | Some _ ->
      Log.mapping_witness Log.Once 0 honest key (L.mem key s.mapped) s.entries;
      let no_collision (old:Log.entry n) : Lemma
        (L.mem old s.entries /\ H.level old.source == 0 /\ not old.honest /\ old.value == key ==> False)
        = if L.mem old s.entries && H.level old.source = 0 && not old.honest && old.value = key then
            Once.mapping_cannot_hide_root_collision s h key old in
      FStar.Classical.forall_intro no_collision

let rejects_equally (m:Map.table) (original canonical:B.state) (limit:nat)
  (h:Log.named_handle PSK) (honest:bool) (key:secret)
  : Lemma
      (requires J.relation m original canonical /\
        M.invariant limit (original.stores PSK) /\ M.invariant limit (canonical.stores PSK) /\
        Once.state_invariant canonical /\ H.level h == 0)
      (ensures (Log.unq Log.A Log.NoMap h honest key (original.stores PSK).log == Log.Rejected <==>
        Log.unq Log.A Log.Once h honest key (canonical.stores PSK).log == Log.Rejected))
  = correspondence m original canonical limit key;
    no_map_rejects (original.stores PSK).log h honest key;
    once_rejects (canonical.stores PSK).log h honest key
