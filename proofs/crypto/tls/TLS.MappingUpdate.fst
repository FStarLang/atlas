module TLS.MappingUpdate

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module Map = TLS.Mapping
module J = TLS.MappingCorrespondence
module P = TLS.Provenance
module S = TLS.StateInvariant
module X = TLS.StateExtension
module SE = TLS.StoreExtension
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let keys (before after:B.state) (h:H.handle) (key:K.stored) : prop =
  forall n other. (after.stores n).keys other ==
    (if n = H.name_of h && other = h then Some key else (before.stores n).keys other)

let queries (before after:B.state) (h target:H.handle) : prop =
  forall n other. Log.query other (after.stores n).log ==
    (if n = H.name_of h && other = h then Some target else Log.query other (before.stores n).log)

let persistent_queries (before after:B.state) : prop =
  forall n other target. Log.query other (before.stores n).log == Some target ==>
    Log.query other (after.stores n).log == Some target

let replace_queries (s:B.state) (n:name) (next:K.state n) (h:Log.named_handle n) (target:H.handle)
  : Lemma
      (requires SE.query_update h target (s.stores n) next)
      (ensures queries s (B.replace s n next) h target)
  = let per_query (other:name) (raw:H.raw) : Lemma
      (Log.query raw ((B.replace s n next).stores other).log ==
        (if other = H.name_of h && raw = h then Some target else Log.query raw (s.stores other).log))
      = if other = n then () else B.replace_frame s n other next raw in
    FStar.Classical.forall_intro (fun other -> FStar.Classical.forall_intro (per_query other))

let replace_persistent (s:B.state) (n:name) (next:K.state n)
  : Lemma
      (requires SE.log_extends (s.stores n) next)
      (ensures persistent_queries s (B.replace s n next))
  = let per_query (other:name) (raw:H.raw) (target:H.handle) : Lemma
      (Log.query raw (s.stores other).log == Some target ==>
        Log.query raw ((B.replace s n next).stores other).log == Some target)
      = if other = n then (
          if Log.query raw (s.stores other).log = Some target then
            SE.log_query (s.stores n) next raw target
        ) else B.replace_frame s n other next raw in
    FStar.Classical.forall_intro (fun other ->
      FStar.Classical.forall_intro (fun raw -> FStar.Classical.forall_intro (per_query other raw)))

let install_keys (s:B.state) (n:name) (h:Log.named_handle n) (key:K.stored) (log:Log.log n)
  : Lemma (keys s (B.replace s n (K.install (s.stores n) h h key.honest key.value log)) h key)
  = let per_key (other:name) (raw:H.raw) : Lemma
      (((B.replace s n (K.install (s.stores n) h h key.honest key.value log)).stores other).keys raw ==
        (if other = H.name_of h && raw = h then Some key else (s.stores other).keys raw))
      = if other = n then ()
        else B.replace_frame s n other (K.install (s.stores n) h h key.honest key.value log) raw in
    FStar.Classical.forall_intro (fun other -> FStar.Classical.forall_intro (per_key other))

let functional_replace (s:B.state) (n:name) (next:K.state n)
  : Lemma
      (requires (forall other. Log.functional (s.stores other).log) /\ Log.functional next.log)
      (ensures forall other. Log.functional ((B.replace s n next).stores other).log)
  = FStar.Classical.forall_intro (fun other ->
      if other = n then () else B.replace_frame s n other next H.ZeroSalt)

let translate_fresh (m:Map.table) (h:H.handle) (target:H.handle{H.name_of target == H.name_of h})
  (source:H.handle) (translated:H.raw)
  : Lemma
      (requires m h == None /\ J.translate m source == Some translated)
      (ensures J.translate (Map.put m h target) source == Some translated)
  = match source with
    | H.Extract _ left right ->
      (match m left,m right with
       | Some _,Some _ ->
         Map.lookup_frame m h target left;
         Map.lookup_frame m h target right
       | _ -> ())
    | H.Expand _ _ parent _ ->
      (match m parent with
       | None -> ()
       | Some _ -> Map.lookup_frame m h target parent)
    | _ -> ()

let direct (before after:B.state) (h:H.handle)
  : Lemma
      (requires J.direct before /\ queries before after h h /\
        (forall n. Log.functional (after.stores n).log))
      (ensures J.direct after)
  = let per_entry (n:name) (e:Log.entry n) : Lemma
      (L.mem e (after.stores n).log.entries ==> e.source == e.target)
      = if L.mem e (after.stores n).log.entries then (
          assert (Log.lookup e.source (after.stores n).log.entries == Some e);
          assert (Log.query e.source (after.stores n).log == Some e.target);
          if n = H.name_of h && e.source = h then ()
          else (
            Log.lookup_member e.source (before.stores n).log.entries;
            match Log.lookup e.source (before.stores n).log.entries with | None | Some _ -> ()
          )
        ) in
    FStar.Classical.forall_intro (fun n -> FStar.Classical.forall_intro (per_entry n))

let point (m:Map.table) (original canonical:B.state) (h:H.handle) : prop =
  (Some? (m h) <==> Some? ((original.stores (H.name_of h)).keys h)) /\
  (match m h with
   | None -> True
   | Some target ->
     H.algorithm target == H.algorithm h /\ S.available target canonical /\
     (original.stores (H.name_of h)).keys h == (canonical.stores (H.name_of target)).keys target)

let values (m:Map.table) (original canonical original' canonical':B.state)
  (h:H.handle) (target:H.handle{H.name_of target == H.name_of h}) (key:K.stored)
  : Lemma
      (requires J.relation m original canonical /\ m h == None /\
        keys original original' h key /\ X.extends canonical canonical' /\
        (canonical'.stores (H.name_of h)).keys target == Some key /\
        H.algorithm target == H.algorithm h)
      (ensures J.algorithms (Map.put m h target) /\ J.values (Map.put m h target) original' canonical' /\
        J.available (Map.put m h target) canonical' /\ J.domain (Map.put m h target) original')
  = let per_handle (other:H.handle) : Lemma (point (Map.put m h target) original' canonical' other)
      = if other = h then Map.lookup_put m h target
        else (
          Map.lookup_frame m h target other;
          match m other with
          | None -> ()
          | Some old_target ->
            match (canonical.stores (H.name_of old_target)).keys old_target with
            | None -> ()
            | Some old_key -> X.lookup canonical canonical' (H.name_of old_target) old_target old_key
        ) in
    FStar.Classical.forall_intro per_handle

let recorded (m:Map.table) (canonical canonical':B.state)
  (h translated:H.handle) (target:H.handle{H.name_of target == H.name_of h})
  : Lemma
      (requires J.algorithms m /\ J.recorded m canonical /\ m h == None /\
        J.translate m h == Some translated /\ queries canonical canonical' translated target /\
        persistent_queries canonical canonical')
      (ensures J.recorded (Map.put m h target) canonical')
  = J.shape m h;
    let per_handle (other:H.handle) : Lemma
      (match (Map.put m h target) other with
       | None -> True
       | Some mapped ->
         exists raw. J.translate (Map.put m h target) other == Some raw /\
           Log.query raw (canonical'.stores (H.name_of other)).log == Some mapped)
      = if other = h then (
          Map.lookup_put m h target;
          translate_fresh m h target h translated;
          assert (Log.query translated (canonical'.stores (H.name_of h)).log == Some target)
        ) else (
          Map.lookup_frame m h target other;
          match m other with
          | None -> ()
          | Some _ ->
            match J.translate m other with
            | None -> ()
            | Some raw -> translate_fresh m h target other raw
        ) in
    FStar.Classical.forall_intro per_handle

let root_domain (m:Map.table) (canonical canonical':B.state)
  (h translated:H.handle) (target:H.handle{H.name_of target == H.name_of h})
  : Lemma
      (requires J.algorithms m /\ J.root_domain m canonical /\ m h == None /\
        J.translate m h == Some translated /\ queries canonical canonical' translated target)
      (ensures J.root_domain (Map.put m h target) canonical')
  = J.shape m h;
    let per_handle (other:H.handle) : Lemma
      (not (P.derived other) ==>
        (Some? (Log.query other (canonical'.stores (H.name_of other)).log) <==>
         Some? ((Map.put m h target) other)))
      = if not (P.derived other) then (
          if other = h then (
            J.translate_root m h;
            Map.lookup_put m h target
          ) else (
            if translated = other then J.translate_root m h;
            Map.lookup_frame m h target other
          )
        ) in
    FStar.Classical.forall_intro per_handle

let fresh (m:Map.table) (original canonical original' canonical':B.state)
  (h translated:H.handle) (target:H.handle{H.name_of target == H.name_of h}) (key:K.stored)
  : Lemma
      (requires J.relation m original canonical /\ m h == None /\
        J.translate m h == Some translated /\ H.algorithm target == H.algorithm h /\
        keys original original' h key /\ queries original original' h h /\
        (forall n. Log.functional (original'.stores n).log) /\
        X.extends canonical canonical' /\ persistent_queries canonical canonical' /\
        queries canonical canonical' translated target /\
        (canonical'.stores (H.name_of h)).keys target == Some key /\
        original'.exponents == canonical'.exponents)
      (ensures J.relation (Map.put m h target) original' canonical')
  = values m original canonical original' canonical' h target key;
    direct original original' h;
    recorded m canonical canonical' h translated target;
    root_domain m canonical canonical' h translated target

let translate_equal (left right:Map.table) (h:H.handle)
  : Lemma
      (requires forall other. left other == right other)
      (ensures J.translate left h == J.translate right h)
  = match h with
    | H.Extract _ first second ->
      (match left first,left second with | Some _,Some _ -> () | _ -> ())
    | H.Expand _ _ parent _ -> (match left parent with | None | Some _ -> ())
    | _ -> ()

let table_equal (left right:Map.table) (original canonical:B.state)
  : Lemma
      (requires J.relation left original canonical /\ (forall h. left h == right h))
      (ensures J.relation right original canonical)
  = FStar.Classical.forall_intro (fun h -> translate_equal left right h)

let known (m:Map.table) (original canonical:B.state)
  (h:H.handle) (target:H.handle{H.name_of target == H.name_of h})
  : Lemma
      (requires J.relation m original canonical /\ m h == Some target)
      (ensures J.relation (Map.put m h target) original canonical)
  = let per_handle (other:H.handle) : Lemma ((Map.put m h target) other == m other)
      = if other = h then Map.lookup_put m h target else Map.lookup_frame m h target other in
    FStar.Classical.forall_intro per_handle;
    table_equal m (Map.put m h target) original canonical

let frame (m:Map.table) (original canonical original' canonical':B.state)
  : Lemma
      (requires J.relation m original canonical /\
        (forall n. original'.stores n == original.stores n /\ canonical'.stores n == canonical.stores n) /\
        original'.exponents == canonical'.exponents)
      (ensures J.relation m original' canonical')
  = ()

let replace_self (m:Map.table) (original canonical:B.state) (n:name)
  : Lemma
      (requires J.relation m original canonical)
      (ensures J.relation m
        (B.replace original n (original.stores n)) (B.replace canonical n (canonical.stores n)))
  = let per_store (other:name) : Lemma
      ((B.replace original n (original.stores n)).stores other == original.stores other /\
       (B.replace canonical n (canonical.stores n)).stores other == canonical.stores other)
      = if other = n then () else (
          B.replace_frame original n other (original.stores n) H.ZeroSalt;
          B.replace_frame canonical n other (canonical.stores n) H.ZeroSalt
        ) in
    FStar.Classical.forall_intro per_store;
    frame m original canonical (B.replace original n (original.stores n)) (B.replace canonical n (canonical.stores n))
