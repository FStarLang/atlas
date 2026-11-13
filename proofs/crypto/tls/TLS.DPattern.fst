module TLS.DPattern

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Map = TLS.Mapping
module P = TLS.Provenance
module T = TLS.DerivationTrace
module History = TLS.CryptoHistory
module GD = TLS.GuardedDerivation
module Once = TLS.OnceMapping
module Roots = TLS.OnceRoots
module DS = TLS.MappingDerivedStore
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let invariant (p:C.primitives) (s:B.state) : prop =
  P.invariant p s /\ T.invariant p s /\ History.invariant p GD.all_guard s /\
  GD.unique_parents s /\ Once.aliases (s.stores PSK).log /\ Roots.invariant (s.stores PSK).log

let root_level (h:H.handle)
  : Lemma (not (P.derived h) ==> H.level h == 0)
  = match h with
    | H.Extract _ _ _ | H.Expand _ _ _ _ -> ()
    | _ -> ()

let root_name (h root:H.handle)
  : Lemma
      (requires P.derived h /\ not (P.derived root) /\ H.name_of h == H.name_of root)
      (ensures H.name_of h == PSK)
  = match root with
    | H.ApplicationPSK _ _ | H.NoPSK _ -> ()
    | _ ->
      (match h with
       | H.Extract n _ _ | H.Expand n _ _ _ ->
         (match n with | DH | ZERO_SALT | ZERO_IKM -> () | _ -> ())
       | _ -> ())

let fresh_derived_entry (p:C.primitives) (s:B.state) (h:H.handle) (value:secret)
  (entry:Log.entry (H.name_of h))
  : Lemma
      (requires invariant p s /\ P.derived h /\ T.traced p s h /\
        P.expected p s h == Some {K.value=value; K.honest=false} /\
        Log.query h (s.stores (H.name_of h)).log == None /\
        L.mem entry (s.stores (H.name_of h)).log.entries /\
        P.derived entry.source /\ not entry.honest /\ entry.value == value)
      (ensures False)
  = P.entry p s (H.name_of h) entry;
    GD.derived_unique p s h entry.source value;
    Log.query_none h (s.stores (H.name_of h)).log;
    Roots.absent_source h (s.stores (H.name_of h)).log.entries entry

let fresh_used_flag (p:C.primitives) (s:B.state) (h:Log.named_handle PSK) (value:secret)
  : Lemma
      (requires invariant p s /\ P.derived h /\ T.traced p s h /\
        P.expected p s h == Some {K.value=value; K.honest=false} /\
        Log.query h (s.stores PSK).log == None /\ L.mem value (s.stores PSK).log.mapped)
      (ensures False)
  = assert (Roots.level_witness false (s.stores PSK).log value);
    let per_entry (entry:Log.entry PSK) : Lemma
      (L.mem entry (s.stores PSK).log.entries /\ H.level entry.source > 0 /\
        not entry.honest /\ entry.value == value ==> False)
      = if L.mem entry (s.stores PSK).log.entries && H.level entry.source > 0 &&
           not entry.honest && entry.value = value then (
          root_level entry.source;
          fresh_derived_entry p s h value entry
        ) in
    FStar.Classical.forall_intro per_entry

let fresh_unmapped (p:C.primitives) (s:B.state) (h:H.handle) (value:secret)
  (entry:Log.entry (H.name_of h))
  : Lemma
      (requires invariant p s /\ P.derived h /\ T.traced p s h /\
        P.expected p s h == Some {K.value=value; K.honest=false} /\
        Log.query h (s.stores (H.name_of h)).log == None /\
        Log.find_mapping (Map.canonical_policy.mapping (H.name_of h)) (H.level h) false value
          (L.mem value (s.stores (H.name_of h)).log.mapped) (s.stores (H.name_of h)).log.entries == None /\
        L.mem entry (s.stores (H.name_of h)).log.entries /\ not entry.honest /\ entry.value == value)
      (ensures False)
  = if P.derived entry.source then fresh_derived_entry p s h value entry
    else (
      root_name h entry.source;
      root_level entry.source;
      DS.derived_shape h;
      if L.mem value (s.stores PSK).log.mapped then fresh_used_flag p s h value
      else Once.no_unused_crossing (s.stores PSK).log h false value entry
    )

let rec d_allows (#n:name) (level:nat) (honest:bool) (value:secret) (entries:list (Log.entry n))
  : Lemma
      (requires forall (entry:Log.entry n).
        L.mem entry entries /\ not honest /\ not entry.honest /\ entry.value == value ==> False)
      (ensures Log.collision_action Log.D level honest value entries == Log.Allow)
  = match entries with
    | [] -> ()
    | _::rest -> d_allows level honest value rest

let derived_patterns (p:C.primitives) (s:B.state) (h:H.handle) (honest:bool) (value:secret)
  : Lemma
      (requires invariant p s /\ P.derived h /\ T.traced p s h /\ P.value p s h honest value /\
        Log.query h (s.stores (H.name_of h)).log == None)
      (ensures
        Log.unq (Map.canonical_policy.pattern (H.name_of h)) (Map.canonical_policy.mapping (H.name_of h))
          h honest value (s.stores (H.name_of h)).log ==
        Log.unq Log.D (Map.canonical_policy.mapping (H.name_of h))
          h honest value (s.stores (H.name_of h)).log)
  = let log = (s.stores (H.name_of h)).log in
    match Log.find_mapping (Map.canonical_policy.mapping (H.name_of h)) (H.level h) honest value
      (L.mem value log.mapped) log.entries with
    | Some _ -> ()
    | None ->
      let per_entry (entry:Log.entry (H.name_of h)) : Lemma
        (L.mem entry log.entries /\ not honest /\ not entry.honest /\ entry.value == value ==> False)
        = if L.mem entry log.entries && not honest && not entry.honest && entry.value = value then
            fresh_unmapped p s h value entry in
      FStar.Classical.forall_intro per_entry;
      d_allows (H.level h) honest value log.entries;
      DS.allows h honest value log.entries
