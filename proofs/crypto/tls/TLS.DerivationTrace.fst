module TLS.DerivationTrace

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
module P = TLS.Provenance
module History = TLS.CryptoHistory
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let traced (p:C.primitives) (s:B.state) (h:H.raw) : prop =
  match h with
  | H.Extract _ left right ->
    (match H.algorithm h, (s.stores (H.name_of left)).keys left, (s.stores (H.name_of right)).keys right with
     | Some a, Some k1, Some k2 -> C.seen (C.ExtractInput a k1.K.value k2.K.value) s.crypto
     | _ -> False)
  | H.Expand n label parent args ->
    (match H.algorithm h, (s.stores (H.name_of parent)).keys parent with
     | Some a, Some key ->
       C.seen (C.ExpandInput a key.K.value label (P.context p n a args)) s.crypto /\
       (n <> PSK ==> C.seen (C.HashInput a args) s.crypto)
     | _ -> False)
  | _ -> True

let invariant (p:C.primitives) (s:B.state) : prop =
  forall n (entry:Log.entry n). L.mem entry (s.stores n).log.entries ==> traced p s entry.source

let extension (p:C.primitives) (before after:B.state) (h:H.raw)
  : Lemma
      (requires X.extends before after /\ History.extends before.crypto after.crypto /\ traced p before h)
      (ensures traced p after h)
  = match h with
    | H.Extract _ left right ->
      (match H.algorithm h, (before.stores (H.name_of left)).keys left, (before.stores (H.name_of right)).keys right with
       | Some a, Some k1, Some k2 ->
         X.lookup before after (H.name_of left) left k1;
         X.lookup before after (H.name_of right) right k2;
         History.seen_extension before.crypto after.crypto (C.ExtractInput a k1.K.value k2.K.value)
       | _ -> ())
    | H.Expand n label parent args ->
      (match H.algorithm h, (before.stores (H.name_of parent)).keys parent with
       | Some a, Some key ->
         X.lookup before after (H.name_of parent) parent key;
         History.seen_extension before.crypto after.crypto (C.ExpandInput a key.K.value label (P.context p n a args));
         if n <> PSK then History.seen_extension before.crypto after.crypto (C.HashInput a args)
       | _ -> ())
    | _ -> ()

let same_stores (p:C.primitives) (before after:B.state)
  : Lemma
      (requires invariant p before /\ before.stores == after.stores /\ History.extends before.crypto after.crypto)
      (ensures invariant p after)
  = X.same_stores before after;
    let per_entry (n:name) (entry:Log.entry n) : Lemma
      (L.mem entry (after.stores n).log.entries ==> traced p after entry.source)
      = if L.mem entry (after.stores n).log.entries then extension p before after entry.source in
    FStar.Classical.forall_intro (fun n -> FStar.Classical.forall_intro (per_entry n))

let replace (p:C.primitives) (s:B.state) (n:name) (next:K.state n)
  : Lemma
      (requires invariant p s /\ SE.extends (s.stores n) next /\
        (forall (entry:Log.entry n). L.mem entry next.log.entries ==> traced p s entry.source))
      (ensures invariant p (B.replace s n next))
  = X.replace s n next;
    let per_entry (other:name) (entry:Log.entry other) : Lemma
      (L.mem entry ((B.replace s n next).stores other).log.entries ==> traced p (B.replace s n next) entry.source)
      = if L.mem entry ((B.replace s n next).stores other).log.entries then (
          if other <> n then B.replace_frame s n other next entry.source;
          extension p s (B.replace s n next) entry.source
        ) in
    FStar.Classical.forall_intro (fun other -> FStar.Classical.forall_intro (per_entry other))

let put (p:C.primitives) (s:B.state) (n:name) (entry:Log.entry n)
  : Lemma
      (requires invariant p s /\ traced p s entry.source)
      (ensures forall (other:Log.entry n).
        L.mem other (Log.put entry (s.stores n).log).entries ==> traced p s other.source)
  = let per_entry (other:Log.entry n) : Lemma
      (L.mem other (Log.put entry (s.stores n).log).entries ==> traced p s other.source)
      = Log.put_membership entry other (s.stores n).log in
    FStar.Classical.forall_intro per_entry

let commit (p:C.primitives) (pattern:Log.pattern) (mapping:Log.mapping)
  (s:B.state) (n:name) (h:Log.named_handle n) (honest:bool) (value:secret)
  : Lemma
      (requires invariant p s /\ I.backed (s.stores n) /\
        Log.query h (s.stores n).log == None /\ traced p s h)
      (ensures D.supported (K.commit pattern mapping h honest value (s.stores n))
        (Hoare.outcome #H.handle (fun _ next -> invariant p (B.replace s n next))))
  = I.fresh_has_no_key (s.stores n) h;
    Log.unq_entry_update pattern mapping h honest value (s.stores n).log;
    match Log.unq pattern mapping h honest value (s.stores n).log with
    | Log.Rejected | Log.Won -> ()
    | Log.Logged target log ->
      put p s n {Log.source=h; Log.target=target; Log.honest=honest; Log.value=value};
      SE.install (s.stores n) h target honest value log;
      replace p s n (K.install (s.stores n) h target honest value log)

let set (p:C.primitives) (policy:B.policy) (n:name) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:B.state)
  : Lemma
      (requires invariant p s /\ I.backed (s.stores n) /\ traced p s h)
      (ensures D.supported (B.step p policy (B.Set n level h honest key) s)
        (Hoare.outcome #H.handle (fun _ next -> invariant p next)))
  = let ideal = policy.ideal n (H.level h) in
    let pattern = policy.pattern n in
    let mapping = policy.mapping n in
    let d = K.set ideal pattern mapping level h honest key (s.stores n) in
    let local () : Lemma
      (D.supported d (Hoare.outcome #H.handle (fun _ next -> invariant p (B.replace s n next))))
      = if H.name_of h <> n || not (K.acceptable h key) ||
           (match level with | None -> false | Some l -> H.level h <> l) then ()
        else match Log.query h (s.stores n).log with
        | Some _ ->
          SE.reflexive (s.stores n);
          replace p s n (s.stores n)
        | None ->
          if ideal && honest then (
            K.set_fresh ideal pattern mapping level h honest key (s.stores n);
            let per_value (fresh:secret) : Lemma
              (D.supported (K.commit pattern mapping h honest fresh (s.stores n))
                (Hoare.outcome #H.handle (fun _ next -> invariant p (B.replace s n next))))
              = commit p pattern mapping s n h honest fresh in
            FStar.Classical.forall_intro per_value;
            D.supported_all (uniform (L.length key.value)) (fun fresh ->
              D.supported (K.commit pattern mapping h honest fresh (s.stores n))
                (Hoare.outcome #H.handle (fun _ next -> invariant p (B.replace s n next))));
            D.supported_bind (uniform (L.length key.value)) (fun fresh -> K.commit pattern mapping h honest fresh (s.stores n))
              (Hoare.outcome #H.handle (fun _ next -> invariant p (B.replace s n next)))
          ) else commit p pattern mapping s n h honest key.value in
    local ();
    D.supported_mono d
      (Hoare.outcome #H.handle (fun _ next -> invariant p (B.replace s n next)))
      (fun x -> Hoare.outcome #H.handle (fun _ next -> invariant p next) (B.lift_store s n x));
    D.supported_map d (B.lift_store s n) (Hoare.outcome #H.handle (fun _ next -> invariant p next));
    B.set_step p policy n level h honest key s

let initial (p:C.primitives) : Lemma (invariant p B.initial) =
  let per_store (n:name) : Lemma
    (forall (entry:Log.entry n). L.mem entry (B.initial.stores n).log.entries ==> traced p B.initial entry.source)
    = P.initial_roots n in
  FStar.Classical.forall_intro per_store
