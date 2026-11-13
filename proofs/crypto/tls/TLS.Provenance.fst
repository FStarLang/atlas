module TLS.Provenance

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module I = TLS.StoreInvariant
module SE = TLS.StoreExtension
module X = TLS.StateExtension
module B = TLS.Components
module C = TLS.Crypto
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let derived (h:H.raw) : bool =
  match h with | H.Extract _ _ _ | H.Expand _ _ _ _ -> true | _ -> false

let context (p:C.primitives) (n:name) (a:hash_algorithm) (args:bytes) : C.context =
  if n = PSK then C.Raw args else C.Digest (C.evaluate p (C.HashInput a args))

let expected (p:C.primitives) (s:B.state) (h:H.raw) : option K.stored =
  match h with
  | H.Extract _ left right ->
    (match H.algorithm h, (s.stores (H.name_of left)).keys left, (s.stores (H.name_of right)).keys right with
     | Some a, Some (k1:K.stored), Some (k2:K.stored) ->
       Some {K.value=C.evaluate p (C.ExtractInput a k1.K.value k2.K.value); K.honest=k1.K.honest || k2.K.honest}
     | _ -> None)
  | H.Expand n label parent args ->
    (match H.algorithm h, (s.stores (H.name_of parent)).keys parent with
     | Some a, Some (key:K.stored) ->
       Some {K.value=C.evaluate p (C.ExpandInput a key.K.value label (context p n a args)); K.honest=key.K.honest}
     | _ -> None)
  | _ -> None

let value (p:C.primitives) (s:B.state) (h:H.raw) (honest:bool) (key:secret) : prop =
  derived h ==> expected p s h == Some {K.value=key; K.honest=honest}

let expected_same_stores (p:C.primitives) (before after:B.state) (h:H.raw)
  : Lemma
      (requires before.stores == after.stores)
      (ensures expected p before h == expected p after h)
  = match h with
    | H.Extract _ _ _ | H.Expand _ _ _ _ -> ()
    | _ -> ()

let expected_acceptable (p:C.primitives) (s:B.state) (h:H.handle) (key:K.stored)
  : Lemma
      (requires expected p s h == Some key)
      (ensures K.acceptable h {K.algorithm=H.algorithm h; K.value=key.value})
  = match h with
    | H.Extract _ left right ->
      (match H.algorithm h,(s.stores (H.name_of left)).keys left,(s.stores (H.name_of right)).keys right with
       | Some _,Some _,Some _ -> () | _ -> ())
    | H.Expand _ _ parent _ ->
      (match H.algorithm h,(s.stores (H.name_of parent)).keys parent with
       | Some _,Some _ -> () | _ -> ())
    | _ -> ()

// Source entries include aliases that have no key row of their own.
let invariant (p:C.primitives) (s:B.state) : prop =
  forall n (e:Log.entry n). L.mem e (s.stores n).log.entries ==> value p s e.source e.honest e.value

let entry (p:C.primitives) (s:B.state) (n:name) (e:Log.entry n)
  : Lemma
      (requires invariant p s /\ L.mem e (s.stores n).log.entries)
      (ensures value p s e.source e.honest e.value)
  = ()

let expected_extension (p:C.primitives) (before after:B.state) (h:H.raw) (key:K.stored)
  : Lemma
      (requires X.extends before after /\ expected p before h == Some key)
      (ensures expected p after h == Some key)
  = match h with
    | H.Extract _ left right ->
      (match H.algorithm h, (before.stores (H.name_of left)).keys left,
          (before.stores (H.name_of right)).keys right with
       | Some _, Some k1, Some k2 ->
         X.lookup before after (H.name_of left) left k1;
         X.lookup before after (H.name_of right) right k2
       | _ -> ())
    | H.Expand _ _ parent _ ->
      (match H.algorithm h, (before.stores (H.name_of parent)).keys parent with
       | Some _, Some key -> X.lookup before after (H.name_of parent) parent key
       | _ -> ())
    | _ -> ()

let value_extension (p:C.primitives) (before after:B.state) (h:H.raw) (honest:bool) (key:secret)
  : Lemma
      (requires X.extends before after /\ value p before h honest key)
      (ensures value p after h honest key)
  = if derived h then expected_extension p before after h {K.value=key; K.honest=honest}

let same_stores (p:C.primitives) (before after:B.state)
  : Lemma
      (requires invariant p before /\ before.stores == after.stores)
      (ensures invariant p after)
  = X.same_stores before after;
    let per_entry (n:name) (e:Log.entry n) : Lemma
      (L.mem e (after.stores n).log.entries ==> value p after e.source e.honest e.value)
      = if L.mem e (after.stores n).log.entries then (
          entry p before n e;
          value_extension p before after e.source e.honest e.value
        ) in
    FStar.Classical.forall_intro (fun n -> FStar.Classical.forall_intro (per_entry n))

let replace (p:C.primitives) (s:B.state) (n:name) (next:K.state n)
  : Lemma
      (requires invariant p s /\ SE.extends (s.stores n) next /\
        (forall (e:Log.entry n). L.mem e next.log.entries ==> value p s e.source e.honest e.value))
      (ensures invariant p (B.replace s n next))
  = X.replace s n next;
    let per_entry (other:name) (e:Log.entry other) : Lemma
      (L.mem e ((B.replace s n next).stores other).log.entries ==>
        value p (B.replace s n next) e.source e.honest e.value)
      = if L.mem e ((B.replace s n next).stores other).log.entries then (
          if other <> n then (
            B.replace_frame s n other next e.source;
            entry p s other e
          );
          value_extension p s (B.replace s n next) e.source e.honest e.value
        ) in
    FStar.Classical.forall_intro (fun other -> FStar.Classical.forall_intro (per_entry other))

let put (p:C.primitives) (s:B.state) (n:name) (e:Log.entry n)
  : Lemma
      (requires invariant p s /\ value p s e.source e.honest e.value)
      (ensures forall (other:Log.entry n).
        L.mem other (Log.put e (s.stores n).log).entries ==> value p s other.source other.honest other.value)
  = let per_entry (other:Log.entry n) : Lemma
      (L.mem other (Log.put e (s.stores n).log).entries ==> value p s other.source other.honest other.value)
      = Log.put_membership e other (s.stores n).log;
        if L.mem other (s.stores n).log.entries then entry p s n other in
    FStar.Classical.forall_intro per_entry

let commit (p:C.primitives) (pattern:Log.pattern) (mapping:Log.mapping)
  (s:B.state) (n:name) (h:Log.named_handle n) (honest:bool) (key:secret)
  : Lemma
      (requires invariant p s /\ I.backed (s.stores n) /\
        Log.query h (s.stores n).log == None /\ value p s h honest key)
      (ensures D.supported (K.commit pattern mapping h honest key (s.stores n))
        (Hoare.outcome #H.handle (fun _ next -> invariant p (B.replace s n next))))
  = I.fresh_has_no_key (s.stores n) h;
    Log.unq_entry_update pattern mapping h honest key (s.stores n).log;
    match Log.unq pattern mapping h honest key (s.stores n).log with
    | Log.Rejected | Log.Won -> ()
    | Log.Logged target log ->
      put p s n {Log.source=h; Log.target=target; Log.honest=honest; Log.value=key};
      SE.install (s.stores n) h target honest key log;
      replace p s n (K.install (s.stores n) h target honest key log)

let set (p:C.primitives) (policy:B.policy) (n:name) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:B.state)
  : Lemma
      (requires invariant p s /\ I.backed (s.stores n) /\ value p s h honest key.value /\
        (derived h ==> not (policy.ideal n (H.level h) && honest)))
      (ensures D.supported (B.step p policy (B.Set n level h honest key) s)
        (Hoare.outcome #H.handle (fun _ next -> invariant p next)))
  = let ideal = policy.ideal n (H.level h) in
    let pattern = policy.pattern n in
    let mapping = policy.mapping n in
    let d = K.set ideal pattern mapping level h honest key (s.stores n) in
    let local () : Lemma
      (D.supported d (Hoare.outcome #H.handle (fun _ next -> invariant p (B.replace s n next))))
      = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l)
    then ()
    else (
      match Log.query h (s.stores n).log with
      | Some _ ->
        SE.reflexive (s.stores n);
        replace p s n (s.stores n)
      | None ->
        if ideal && honest then (
          K.set_fresh ideal pattern mapping level h honest key (s.stores n);
          let per_key (fresh:secret) : Lemma
            (D.supported (K.commit pattern mapping h honest fresh (s.stores n))
              (Hoare.outcome #H.handle (fun _ next -> invariant p (B.replace s n next))))
            = commit p pattern mapping s n h honest fresh in
          FStar.Classical.forall_intro per_key;
          D.supported_all (uniform (L.length key.value))
            (fun fresh -> D.supported (K.commit pattern mapping h honest fresh (s.stores n))
              (Hoare.outcome #H.handle (fun _ next -> invariant p (B.replace s n next))));
          D.supported_bind (uniform (L.length key.value))
            (fun fresh -> K.commit pattern mapping h honest fresh (s.stores n))
            (Hoare.outcome #H.handle (fun _ next -> invariant p (B.replace s n next)))
        ) else commit p pattern mapping s n h honest key.value
    ) in
    local ();
    D.supported_mono d
      (Hoare.outcome #H.handle (fun _ next -> invariant p (B.replace s n next)))
      (fun x -> Hoare.outcome #H.handle (fun _ next -> invariant p next) (B.lift_store s n x));
    D.supported_map d (B.lift_store s n) (Hoare.outcome #H.handle (fun _ next -> invariant p next));
    B.set_step p policy n level h honest key s

let query (p:C.primitives) (s:B.state) (n:name) (h target:H.handle)
  : Lemma
      (requires invariant p s /\ I.consistent (s.stores n) /\
        derived h /\ Log.query h (s.stores n).log == Some target)
      (ensures expected p s h == (s.stores n).keys target /\ Some? (expected p s h))
  = Log.lookup_member h (s.stores n).log.entries;
    match Log.lookup h (s.stores n).log.entries with
    | None -> ()
    | Some e ->
      entry p s n e;
      assert (I.entry_consistent (s.stores n) e)

let set_value (p:C.primitives) (pattern:Log.pattern) (mapping:Log.mapping)
  (s:B.state) (n:name) (level:option nat) (h:H.handle) (honest:bool) (key:K.tagged)
  : Lemma
      (requires invariant p s /\ I.consistent (s.stores n) /\
        derived h /\ value p s h honest key.value)
      (ensures D.supported (K.set false pattern mapping level h honest key (s.stores n))
        (fun outcome -> match outcome with
         | E.Win -> True
         | E.Normal (target,next) -> K.get target next ==
             D.Return ({K.algorithm=H.algorithm target; K.value=key.value},honest)))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l)
    then ()
    else match Log.query h (s.stores n).log with
    | Some target ->
      query p s n h target;
      Log.lookup_member h (s.stores n).log.entries;
      (match Log.lookup h (s.stores n).log.entries with | None | Some _ -> ())
    | None -> I.commit_consistent pattern mapping h honest key.value (s.stores n)

let roots (#n:name) (s:K.state n) : prop =
  forall (e:Log.entry n). L.mem e s.log.entries ==> not (derived e.source)

let seed_roots (#n:name) (s:K.state n) (h:Log.named_handle n) (key:secret)
  : Lemma
      (requires roots s /\ not (derived h))
      (ensures roots (B.seed h key s))
  = let new_entry = {Log.source=h; Log.target=h; Log.honest=false; Log.value=key} in
    let per_entry (e:Log.entry n) : Lemma
      (L.mem e (B.seed h key s).log.entries ==> not (derived e.source))
      = Log.put_membership new_entry e s.log in
    FStar.Classical.forall_intro per_entry

let initial_roots (n:name) : Lemma (roots (B.initial_store n)) =
  match n with
  | PSK ->
    seed_roots (K.empty n) (H.NoPSK SHA512) (zeros 512);
    seed_roots (B.seed (H.NoPSK SHA512) (zeros 512) (K.empty n)) (H.NoPSK SHA384) (zeros 384);
    seed_roots (B.seed (H.NoPSK SHA384) (zeros 384)
      (B.seed (H.NoPSK SHA512) (zeros 512) (K.empty n))) (H.NoPSK SHA256) (zeros 256)
  | DH ->
    seed_roots (K.empty n) (H.NoDH SHA512) (zeros 512);
    seed_roots (B.seed (H.NoDH SHA512) (zeros 512) (K.empty n)) (H.NoDH SHA384) (zeros 384);
    seed_roots (B.seed (H.NoDH SHA384) (zeros 384)
      (B.seed (H.NoDH SHA512) (zeros 512) (K.empty n))) (H.NoDH SHA256) (zeros 256)
  | ZERO_IKM ->
    seed_roots (K.empty n) (H.ZeroIKM SHA512) (zeros 512);
    seed_roots (B.seed (H.ZeroIKM SHA512) (zeros 512) (K.empty n)) (H.ZeroIKM SHA384) (zeros 384);
    seed_roots (B.seed (H.ZeroIKM SHA384) (zeros 384)
      (B.seed (H.ZeroIKM SHA512) (zeros 512) (K.empty n))) (H.ZeroIKM SHA256) (zeros 256)
  | ZERO_SALT -> seed_roots (K.empty n) H.ZeroSalt [false]
  | _ -> ()

let initial (p:C.primitives) : Lemma (invariant p B.initial) =
  let per_store (n:name) : Lemma
    (forall (e:Log.entry n). L.mem e (B.initial.stores n).log.entries ==>
      value p B.initial e.source e.honest e.value)
    = initial_roots n in
  FStar.Classical.forall_intro per_store
