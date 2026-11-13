module TLS.MappingCorrespondence

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module Map = TLS.Mapping
module S = TLS.StateInvariant
module I = TLS.StoreInvariant
module P = TLS.Provenance
module B = TLS.Components
module C = TLS.Crypto
module F = SSProve.Function
module M = TLS.StoreMetadata
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let algorithms (m:Map.table) : prop =
  forall h. match m h with | None -> True | Some target -> H.algorithm target == H.algorithm h

let values (m:Map.table) (original canonical:B.state) : prop =
  forall h. match m h with
  | None -> True
  | Some target ->
    (original.stores (H.name_of h)).keys h == (canonical.stores (H.name_of target)).keys target

let available (m:Map.table) (canonical:B.state) : prop =
  forall h. match m h with | None -> True | Some target -> S.available target canonical

let translate (m:Map.table) (h:H.handle) : option H.raw =
  match h with
  | H.Extract n left right ->
    (match m left,m right with
     | Some left',Some right' -> Some (H.Extract n left' right')
     | _ -> None)
  | H.Expand n label parent args ->
    (match m parent with
     | Some parent' -> Some (H.Expand n label parent' args)
     | None -> None)
  | _ -> Some h

let shape (m:Map.table) (h:H.handle)
  : Lemma
      (requires algorithms m)
      (ensures (match translate m h with
       | None -> True
       | Some target -> H.valid target /\ H.name_of target == H.name_of h /\
           H.algorithm target == H.algorithm h /\ P.derived target == P.derived h))
  = match h with
    | H.Extract _ left right ->
      (match m left,m right with | Some _,Some _ -> () | _ -> ())
    | H.Expand _ _ parent _ -> (match m parent with | None | Some _ -> ())
    | _ -> ()

let bounded (m:Map.table) (limit:nat) (canonical:B.state) (h:H.handle)
  : Lemma
      (requires S.invariant limit canonical /\ available m canonical)
      (ensures (match translate m h with | None -> True | Some target -> H.level target <= limit+1))
  = match h with
    | H.Extract _ left right ->
      (match m left,m right with
       | Some left',Some right' ->
         S.available_bounded limit left' canonical;
         S.available_bounded limit right' canonical
       | _ -> ())
    | H.Expand _ _ parent _ ->
      (match m parent with
       | None -> ()
       | Some parent' -> S.available_bounded limit parent' canonical)
    | _ -> ()

let expected (p:C.primitives) (m:Map.table) (original canonical:B.state) (h:H.handle)
  : Lemma
      (requires algorithms m /\ values m original canonical)
      (ensures (match translate m h with
       | None -> True
       | Some target -> P.expected p original h == P.expected p canonical target))
  = shape m h;
    match h with
    | H.Extract _ left right ->
      (match m left,m right with
       | Some left',Some right' ->
         (match H.algorithm h, (original.stores (H.name_of left)).keys left,
             (original.stores (H.name_of right)).keys right with
          | Some _,Some _,Some _ -> ()
          | _ -> ())
       | _ -> ())
    | H.Expand _ _ parent _ ->
      (match m parent with
       | None -> ()
       | Some parent' ->
         match H.algorithm h, (original.stores (H.name_of parent)).keys parent with
         | Some _,Some _ -> ()
         | _ -> ())
    | _ -> ()

let cached_value (p:C.primitives) (m:Map.table) (original canonical:B.state)
  (source:H.handle) (translated:H.handle) (target:H.handle) (key:K.stored)
  : Lemma
      (requires algorithms m /\ values m original canonical /\ P.invariant p canonical /\
        I.consistent (canonical.stores (H.name_of translated)) /\
        P.derived source /\ translate m source == Some translated /\
        P.expected p original source == Some key /\
        Log.query translated (canonical.stores (H.name_of translated)).log == Some target)
      (ensures (canonical.stores (H.name_of translated)).keys target == Some key)
  = shape m source;
    expected p m original canonical source;
    P.query p canonical (H.name_of translated) translated target

let domain (m:Map.table) (original:B.state) : prop =
  forall h. Some? (m h) <==> Some? ((original.stores (H.name_of h)).keys h)

let recorded (m:Map.table) (canonical:B.state) : prop =
  forall h. match m h with
  | None -> True
  | Some target ->
    exists translated.
      translate m h == Some translated /\
      Log.query translated (canonical.stores (H.name_of h)).log == Some target

let direct (original:B.state) : prop =
  forall n (e:Log.entry n). L.mem e (original.stores n).log.entries ==> e.source == e.target

let root_domain (m:Map.table) (canonical:B.state) : prop =
  forall h. not (P.derived h) ==>
    (Some? (Log.query h (canonical.stores (H.name_of h)).log) <==> Some? (m h))

let relation (m:Map.table) (original canonical:B.state) : prop =
  algorithms m /\ values m original canonical /\ available m canonical /\
  domain m original /\ recorded m canonical /\ original.exponents == canonical.exponents /\
  direct original /\ root_domain m canonical

let seed_lookup (#n:name) (s:K.state n) (h:Log.named_handle n) (key:secret) (other:H.handle)
  : Lemma
      ((Some? ((B.seed h key s).keys other) <==> other == h \/ Some? (s.keys other)) /\
       Log.query other (B.seed h key s).log == (if other = h then Some h else Log.query other s.log))
  = if other = h then
      Log.lookup_put {Log.source=h; Log.target=h; Log.honest=false; Log.value=key} s.log
    else I.seed_query_frame h other key s

let seed_three_lookup (#n:name) (h1 h2 h3:Log.named_handle n)
  (k1 k2 k3:secret) (other:H.handle)
  : Lemma
      (let s = B.seed h1 k1 (B.seed h2 k2 (B.seed h3 k3 (K.empty n))) in
       (Some? (s.keys other) <==> other == h1 \/ other == h2 \/ other == h3) /\
       Log.query other s.log ==
         (if other = h1 || other = h2 || other = h3 then Some other else None))
  = seed_lookup (K.empty n) h3 k3 other;
    seed_lookup (B.seed h3 k3 (K.empty n)) h2 k2 other;
    seed_lookup (B.seed h2 k2 (B.seed h3 k3 (K.empty n))) h1 k1 other

let initial_lookup (h:H.handle)
  : Lemma
      (match Map.initial h with
       | None -> (B.initial.stores (H.name_of h)).keys h == None /\
           Log.query h (B.initial.stores (H.name_of h)).log == None
       | Some target ->
         target == h /\ Some? ((B.initial.stores (H.name_of h)).keys h) /\
         translate Map.initial h == Some h /\
         Log.query h (B.initial.stores (H.name_of h)).log == Some h)
  = match H.name_of h with
    | PSK ->
      seed_three_lookup #PSK (H.NoPSK SHA256) (H.NoPSK SHA384) (H.NoPSK SHA512)
        (zeros 256) (zeros 384) (zeros 512) h;
      (match h with
       | H.NoPSK a -> (match a with | SHA256 | SHA384 | SHA512 -> ())
       | _ -> ())
    | DH ->
      seed_three_lookup #DH (H.NoDH SHA256) (H.NoDH SHA384) (H.NoDH SHA512)
        (zeros 256) (zeros 384) (zeros 512) h;
      (match h with
       | H.NoDH a -> (match a with | SHA256 | SHA384 | SHA512 -> ())
       | _ -> ())
    | ZERO_IKM ->
      seed_three_lookup #ZERO_IKM (H.ZeroIKM SHA256) (H.ZeroIKM SHA384) (H.ZeroIKM SHA512)
        (zeros 256) (zeros 384) (zeros 512) h;
      (match h with
       | H.ZeroIKM a -> (match a with | SHA256 | SHA384 | SHA512 -> ())
       | _ -> ())
    | ZERO_SALT ->
      seed_lookup (K.empty ZERO_SALT) H.ZeroSalt [false] h;
      (match h with | H.ZeroSalt -> () | _ -> ())
    | _ ->
      (match h with
       | H.ApplicationPSK _ _ | H.DiffieHellman _ _ | H.NoPSK _ | H.NoDH _ | H.ZeroIKM _ |
         H.ZeroSalt | H.Extract _ _ _ | H.Expand _ _ _ _ -> ())

let initial_direct () : Lemma (direct B.initial) =
  let per_entry (n:name) (e:Log.entry n) : Lemma
    (L.mem e (B.initial.stores n).log.entries ==> e.source == e.target)
    = M.initial_functional n;
      initial_lookup e.source;
      if L.mem e (B.initial.stores n).log.entries then (
        assert (Log.lookup e.source (B.initial.stores n).log.entries == Some e);
        match Map.initial e.source with | None | Some _ -> ()
      ) in
  FStar.Classical.forall_intro (fun n -> FStar.Classical.forall_intro (per_entry n))

let initial () : Lemma (relation Map.initial B.initial B.initial) =
  initial_direct ();
  FStar.Classical.forall_intro initial_lookup

let write_exponent (s:B.state) (share exponent:nat) : B.state =
  {s with exponents=(fun other -> if other = share then Some exponent else s.exponents other)}

let write_exponent_relation (m:Map.table) (original canonical:B.state) (share exponent:nat)
  : Lemma
      (requires relation m original canonical)
      (ensures relation m (write_exponent original share exponent) (write_exponent canonical share exponent))
  = F.abstract_ext
      (fun other -> if other = share then Some exponent else original.exponents other)
      (fun other -> if other = share then Some exponent else canonical.exponents other)

let translate_root (m:Map.table) (h:H.handle)
  : Lemma (requires not (P.derived h)) (ensures translate m h == Some h)
  = match h with
    | H.ApplicationPSK _ _ | H.DiffieHellman _ _ | H.NoPSK _ | H.NoDH _ | H.ZeroIKM _ |
      H.ZeroSalt | H.Extract _ _ _ | H.Expand _ _ _ _ -> ()

let root_freshness (m:Map.table) (original canonical:B.state) (h:H.handle)
  : Lemma
      (requires relation m original canonical /\ not (P.derived h))
      (ensures ((original.stores (H.name_of h)).keys h == None <==>
        Log.query h (canonical.stores (H.name_of h)).log == None))
  = ()

let psk_zero_root (h:Log.named_handle PSK)
  : Lemma (requires H.level h == 0) (ensures not (P.derived h))
  = match h with
    | H.Extract n _ _ -> (match n with | PSK -> () | _ -> ())
    | H.Expand _ _ _ _ | H.ApplicationPSK _ _ | H.DiffieHellman _ _ | H.NoPSK _ | H.NoDH _ |
      H.ZeroIKM _ | H.ZeroSalt -> ()

let root_entry (m:Map.table) (original canonical:B.state) (limit:nat) (n:name) (e:Log.entry n)
  : Lemma
      (requires relation m original canonical /\
        M.invariant limit (original.stores n) /\ M.invariant limit (canonical.stores n) /\
        L.mem e (canonical.stores n).log.entries /\ not (P.derived e.source))
      (ensures exists (old:Log.entry n).
        Log.lookup e.source (original.stores n).log.entries == Some old /\
        old.source == e.source /\ old.target == e.source /\ old.value == e.value /\ old.honest == e.honest)
  = assert (Log.lookup e.source (canonical.stores n).log.entries == Some e);
    translate_root m e.source;
    match m e.source with
    | None -> ()
    | Some target ->
      assert (target == e.target);
      assert ((canonical.stores n).keys target == Some {K.value=e.value; K.honest=e.honest});
      assert ((original.stores n).keys e.source == Some {K.value=e.value; K.honest=e.honest})

let original_root_entry (m:Map.table) (original canonical:B.state) (limit:nat) (n:name) (e:Log.entry n)
  : Lemma
      (requires relation m original canonical /\
        M.invariant limit (original.stores n) /\ M.invariant limit (canonical.stores n) /\
        L.mem e (original.stores n).log.entries /\ not (P.derived e.source))
      (ensures exists (mapped:Log.entry n).
        Log.lookup e.source (canonical.stores n).log.entries == Some mapped /\
        mapped.source == e.source /\ mapped.value == e.value /\ mapped.honest == e.honest)
  = assert (e.source == e.target);
    assert ((original.stores n).keys e.source == Some {K.value=e.value; K.honest=e.honest});
    translate_root m e.source;
    match m e.source with
    | None -> ()
    | Some target ->
      assert (Log.query e.source (canonical.stores n).log == Some target);
      Log.lookup_member e.source (canonical.stores n).log.entries;
      match Log.lookup e.source (canonical.stores n).log.entries with
      | None -> ()
      | Some mapped ->
        assert ((canonical.stores n).keys target == Some {K.value=mapped.value; K.honest=mapped.honest});
        assert ((canonical.stores n).keys target == Some {K.value=e.value; K.honest=e.honest})

let original_query (m:Map.table) (original canonical:B.state) (limit:nat) (h:H.handle)
  : Lemma
      (requires relation m original canonical /\ M.invariant limit (original.stores (H.name_of h)))
      (ensures Log.query h (original.stores (H.name_of h)).log ==
        (if Some? (m h) then Some h else None))
  = let s = original.stores (H.name_of h) in
    Log.lookup_member h s.log.entries;
    match Log.lookup h s.log.entries with
    | Some entry ->
      assert (entry.source == h /\ entry.target == h);
      assert (Some? (s.keys h))
    | None ->
      match s.keys h with
      | None -> ()
      | Some _ -> ()
