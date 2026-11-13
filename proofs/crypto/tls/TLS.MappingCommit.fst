module TLS.MappingCommit

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module I = TLS.StoreInvariant
module M = TLS.StoreMetadata
module SE = TLS.StoreExtension
module X = TLS.StateExtension
module S = TLS.StateInvariant
module B = TLS.Components
module Map = TLS.Mapping
module J = TLS.MappingCorrespondence
module U = TLS.MappingUpdate
module D = SSProve.Distribution
module E = SSProve.Stopped

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let get_key (#n:name) (s:K.state n) (target:H.handle) (key:K.stored)
  : Lemma
      (requires K.get target s == D.Return ({K.algorithm=H.algorithm target; K.value=key.value},key.honest))
      (ensures H.name_of target == n /\ s.keys target == Some key)
  = if H.name_of target <> n then ()
    else match s.keys target with | None | Some _ -> ()

let fresh (m:Map.table) (original canonical:B.state) (limit:nat) (n:name)
  (source translated:Log.named_handle n) (target:Log.named_handle n)
  (left_pattern right_pattern:Log.pattern) (mapping:Log.mapping) (key:K.stored)
  (left_log right_log:Log.log n)
  : Lemma
      (requires J.relation m original canonical /\ m source == None /\
        J.translate m source == Some translated /\
        S.invariant limit original /\ S.invariant limit canonical /\
        H.level translated <= limit /\ K.acceptable translated {K.algorithm=H.algorithm translated; K.value=key.value} /\
        Log.query source (original.stores n).log == None /\
        Log.query translated (canonical.stores n).log == None /\
        Log.unq left_pattern Log.NoMap source key.honest key.value (original.stores n).log ==
          Log.Logged source left_log /\
        Log.unq right_pattern mapping translated key.honest key.value (canonical.stores n).log ==
          Log.Logged target right_log)
      (ensures J.relation (Map.put m source target)
        (B.replace original n (K.install (original.stores n) source source key.honest key.value left_log))
        (B.replace canonical n (K.install (canonical.stores n) translated target key.honest key.value right_log)))
  = S.store limit original n;
    S.store limit canonical n;
    J.shape m source;
    let left = K.install (original.stores n) source source key.honest key.value left_log in
    let right = K.install (canonical.stores n) translated target key.honest key.value right_log in
    SE.commit_query left_pattern Log.NoMap source key.honest key.value (original.stores n);
    SE.commit_query right_pattern mapping translated key.honest key.value (canonical.stores n);
    SE.commit_log right_pattern mapping translated key.honest key.value (canonical.stores n);
    M.commit_functional left_pattern Log.NoMap source key.honest key.value (original.stores n);
    M.set_algorithm limit false right_pattern mapping None translated key.honest
      {K.algorithm=H.algorithm translated; K.value=key.value} (canonical.stores n);
    I.commit_consistent right_pattern mapping translated key.honest key.value (canonical.stores n);
    get_key right target key;
    I.fresh_has_no_key (canonical.stores n) translated;
    SE.install (canonical.stores n) translated target key.honest key.value right_log;
    X.replace canonical n right;
    U.install_keys original n source key left_log;
    U.replace_queries original n left source source;
    U.replace_queries canonical n right translated target;
    U.replace_persistent canonical n right;
    U.functional_replace original n left;
    U.fresh m original canonical (B.replace original n left) (B.replace canonical n right)
      source translated target key

let cached (m:Map.table) (original canonical:B.state) (limit:nat) (n:name)
  (source translated:Log.named_handle n) (target:Log.named_handle n)
  (pattern:Log.pattern) (key:K.stored) (log:Log.log n)
  : Lemma
      (requires J.relation m original canonical /\ m source == None /\
        J.translate m source == Some translated /\
        S.invariant limit original /\ S.invariant limit canonical /\
        Log.unq pattern Log.NoMap source key.honest key.value (original.stores n).log ==
          Log.Logged source log /\
        Log.query translated (canonical.stores n).log == Some target /\
        (canonical.stores n).keys target == Some key)
      (ensures J.relation (Map.put m source target)
        (B.replace original n (K.install (original.stores n) source source key.honest key.value log))
        canonical)
  = S.store limit original n;
    S.store limit canonical n;
    J.shape m source;
    let left = K.install (original.stores n) source source key.honest key.value log in
    SE.commit_query pattern Log.NoMap source key.honest key.value (original.stores n);
    M.commit_functional pattern Log.NoMap source key.honest key.value (original.stores n);
    M.query_algorithm limit translated target (canonical.stores n);
    X.reflexive canonical;
    U.install_keys original n source key log;
    U.replace_queries original n left source source;
    U.functional_replace original n left;
    U.fresh m original canonical (B.replace original n left) canonical source translated target key
