module TLS.ExpandState

open TLS.Types
module H = TLS.Handles
module Dep = TLS.Dependencies
module PG = TLS.PrimitiveGames
module Split = TLS.SplitState

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let remote_slot (representative:PG.expand_name) (level:nat) (n:name) (h:H.raw) : bool =
  (n = fst (Dep.parents representative) && H.level h = level) ||
  (PG.child representative n && H.level h = PG.destination_level representative level)

let remote_slot_named (representative:PG.expand_name) (level:nat) (n:name) (h:H.raw)
  : Lemma (remote_slot representative level n h ==> PG.xp_names representative n)
  = ()

let layout (representative:PG.expand_name) (level:nat) : Split.layout = {
  shared=PG.xp_names representative;
  owned=(fun n h -> remote_slot_named representative level n h; remote_slot representative level n h);
  remote_exponents=false
}

unfold let store representative level = Split.store (layout representative level)
unfold let join representative level = Split.join (layout representative level)

let stores_eta representative level = Split.stores_eta (layout representative level)
let key_lookup representative level = Split.key_lookup (layout representative level)
let log_lookup representative level = Split.log_lookup (layout representative level)
let initial_lookup representative level = Split.initial_lookup (layout representative level)
let get_lookup representative level = Split.get_lookup (layout representative level)
let remote_crypto representative level = Split.remote_crypto (layout representative level)
let local_exponents representative level = Split.local_exponents (layout representative level)
let replace_remote representative level = Split.replace_remote (layout representative level)
let replace_local representative level = Split.replace_local (layout representative level)
let store_remote_log representative level = Split.store_remote_log (layout representative level)
let remote_log representative level = Split.remote_log (layout representative level)
let local_log representative level = Split.local_log (layout representative level)
let store_keys_eta representative level = Split.store_keys_eta (layout representative level)
let store_remote_write representative level = Split.store_remote_write (layout representative level)
let store_local_write representative level = Split.store_local_write (layout representative level)
let initial_keys_eta = Split.initial_keys_eta
let initial_store_join representative level = Split.initial_store_join (layout representative level)
let initial_join representative level = Split.initial_join (layout representative level)
let local_write representative level = Split.local_write (layout representative level)
let store_remote_install representative level = Split.store_remote_install (layout representative level)
let remote_install representative level = Split.remote_install (layout representative level)
