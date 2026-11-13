module TLS.CoreTrace

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module CP = TLS.CoreProvenance
module P = TLS.Provenance
module T = TLS.DerivationTrace
module History = TLS.CryptoHistory
module S = TLS.StateInvariant
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let invariant (p:C.primitives) (limit:nat) (s:B.state) : prop =
  S.invariant limit s /\ T.invariant p s

let same_stores (p:C.primitives) (limit:nat) (before after:B.state)
  : Lemma
      (requires invariant p limit before /\ before.stores == after.stores /\
        History.extends before.crypto after.crypto)
      (ensures invariant p limit after)
  = S.same_stores limit before after;
    T.same_stores p before after

let set (p:C.primitives) (policy:B.policy) (limit:nat) (n:name) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:B.state)
  : Lemma
      (requires invariant p limit s /\ H.level h <= limit /\ H.name_of h == n /\ T.traced p s h)
      (ensures D.supported (B.step p policy (B.Set n level h honest key) s)
        (Hoare.outcome #H.handle (fun _ next -> invariant p limit next)))
  = S.store limit s n;
    S.set p policy limit n level h honest key s;
    T.set p policy n level h honest key s;
    D.supported_conj (B.step p policy (B.Set n level h honest key) s)
      (Hoare.outcome (S.set_post limit h))
      (Hoare.outcome #H.handle (fun _ next -> T.invariant p next));
    D.supported_mono (B.step p policy (B.Set n level h honest key) s)
      (fun x -> Hoare.outcome (S.set_post limit h) x /\
        Hoare.outcome #H.handle (fun _ next -> T.invariant p next) x)
      (Hoare.outcome #H.handle (fun _ next -> invariant p limit next))

let invoke_set (p:C.primitives) (policy:B.policy) (limit:nat) (n:name) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:B.state)
  : Lemma
      (requires invariant p limit s /\ H.level h <= limit /\ H.name_of h == n /\ T.traced p s h)
      (ensures Hoare.wp (O.invoke (B.Set n level h honest key)) (B.step p policy)
        (fun _ next -> invariant p limit next) s)
  = set p policy limit n level h honest key s;
    Hoare.invoke (B.Set n level h honest key) (B.step p policy) (fun _ next -> invariant p limit next) s

let evaluated (p:C.primitives) (limit:nat) (input:C.input) (before:B.state) (value:secret) (after:B.state) : prop =
  invariant p limit after /\ after.stores == before.stores /\ History.extends before.crypto after.crypto /\
  value == C.evaluate p input /\ C.seen input after.crypto

let eval (p:C.primitives) (policy:B.policy) (limit:nat) (input:C.input) (s:B.state)
  : Lemma
      (requires invariant p limit s)
      (ensures D.supported (B.step p policy (B.Eval input) s)
        (Hoare.outcome #secret (evaluated p limit input s)))
  = if policy.reject_collision (C.kind_of input) && C.collision input (C.evaluate p input) s.crypto then ()
    else (
      History.record_extends input (C.evaluate p input) s.crypto;
      History.record_seen input (C.evaluate p input) s.crypto;
      same_stores p limit s {s with crypto=C.record input (C.evaluate p input) s.crypto}
    )

let root_step (p:C.primitives) (policy:B.policy) (limit:nat) (q:B.request) (s:B.state)
  : Lemma
      (requires invariant p limit s /\ CP.root_allowed limit q)
      (ensures D.supported (B.step p policy q s)
        (Hoare.outcome #(B.response q) (fun _ next -> invariant p limit next)))
  = match q with
    | B.Set n level h honest key ->
      assert (T.traced p s h);
      set p policy limit n level h honest key s;
      D.supported_mono (B.step p policy q s)
        (Hoare.outcome #H.handle (fun _ next -> invariant p limit next))
        (Hoare.outcome #(B.response q) (fun _ next -> invariant p limit next))
    | B.Get n h ->
      S.get p policy limit n h s;
      D.supported_mono (B.step p policy q s)
        (Hoare.outcome (fun value next -> next == s /\ S.stored limit n h s value))
        (Hoare.outcome (fun _ next -> invariant p limit next))
    | B.QueryLog _ _ | B.ReadExponent _ | B.Unique _ _ _ _ -> ()
    | B.Eval input ->
      eval p policy limit input s;
      D.supported_mono (B.step p policy q s)
        (Hoare.outcome #secret (evaluated p limit input s))
        (Hoare.outcome #(B.response q) (fun _ next -> invariant p limit next))
    | B.WriteExponent x e ->
      same_stores p limit s {s with exponents=(fun other -> if other = x then Some e else s.exponents other)};
      B.write_exponent_step p policy x e s

let root (p:C.primitives) (policy:B.policy) (dh:Core.dh) (limit:nat)
  (q:Core.request{CP.root_request q}) (s:B.state)
  : Lemma
      (requires invariant p limit s)
      (ensures Hoare.wp (Core.implementation dh false limit q) (B.step p policy)
        (fun _ next -> invariant p limit next) s)
  = CP.root_access dh limit q;
    Hoare.access_invariant (Core.implementation dh false limit q) (CP.root_allowed limit)
      (B.step p policy) (invariant p limit) (fun request state -> root_step p policy limit request state) s

let extract_body (p:C.primitives) (policy:B.policy) (limit:nat)
  (n:name) (a:hash_algorithm) (left right:H.handle)
  (h:H.handle{h == H.Extract n left right}) (s:B.state)
  : Lemma
      (requires invariant p limit s /\ H.level h <= limit /\ H.algorithm h == Some a)
      (ensures Hoare.wp (Core.extract_body false n a h left right) (B.step p policy)
        (fun _ next -> invariant p limit next) s)
  = assert (Core.extract_body false n a h left right ==
      O.Call #B.request #B.response #H.handle (B.Get (H.name_of left) left)
        (fun (stored1:K.tagged & bool) ->
          O.Call #B.request #B.response #H.handle (B.Get (H.name_of right) right) (fun (stored2:K.tagged & bool) ->
          O.Call #B.request #B.response #H.handle
            (B.Eval (C.ExtractInput a (fst stored1).value (fst stored2).value)) (fun computed ->
            O.invoke #B.request #B.response (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
              {K.algorithm=Some a; K.value=computed})))))
      by (FStar.Tactics.trefl ());
    S.get p policy limit (H.name_of left) left s;
    Hoare.call_rule #B.request #H.handle #B.state #B.response (B.Get (H.name_of left) left)
      (fun (stored1:K.tagged & bool) ->
        O.Call (B.Get (H.name_of right) right) (fun (stored2:K.tagged & bool) ->
        O.Call (B.Eval (C.ExtractInput a (fst stored1).value (fst stored2).value)) (fun computed ->
          O.invoke (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
            {K.algorithm=Some a; K.value=computed}))))
      (B.step p policy)
      (fun value next -> next == s /\ S.stored limit (H.name_of left) left s value)
      (fun _ next -> invariant p limit next)
      (fun stored1 s1 ->
        S.get p policy limit (H.name_of right) right s1;
        Hoare.call_rule #B.request #H.handle #B.state #B.response (B.Get (H.name_of right) right)
          (fun (stored2:K.tagged & bool) ->
            O.Call (B.Eval (C.ExtractInput a (fst stored1).value (fst stored2).value)) (fun computed ->
              O.invoke (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
                {K.algorithm=Some a; K.value=computed})))
          (B.step p policy)
          (fun value next -> next == s1 /\ S.stored limit (H.name_of right) right s1 value)
          (fun _ next -> invariant p limit next)
          (fun stored2 s2 ->
            let input = C.ExtractInput a (fst stored1).value (fst stored2).value in
            eval p policy limit input s2;
            Hoare.call_rule #B.request #H.handle #B.state #B.response (B.Eval input)
              (fun computed -> O.invoke (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
                {K.algorithm=Some a; K.value=computed}))
              (B.step p policy) (evaluated p limit input s2) (fun _ next -> invariant p limit next)
              (fun computed s3 ->
                assert (T.traced p s3 h);
                invoke_set p policy limit n (Some (H.level h)) h (snd stored1 || snd stored2)
                  {K.algorithm=Some a; K.value=computed} s3) s2) s1) s

let context_post (p:C.primitives) (limit:nat) (n:name) (a:hash_algorithm) (args:bytes)
  (before:B.state) (ctx:C.context) (after:B.state) : prop =
  invariant p limit after /\ after.stores == before.stores /\ ctx == P.context p n a args /\
  (n <> PSK ==> C.seen (C.HashInput a args) after.crypto)

let context (p:C.primitives) (policy:B.policy) (limit:nat)
  (n:name) (a:hash_algorithm) (args:bytes) (s:B.state)
  : Lemma
      (requires invariant p limit s)
      (ensures Hoare.wp
        (if n = PSK then O.Ret #B.request #B.response (C.Raw args)
         else O.Call (B.Eval (C.HashInput a args)) (fun digest -> O.Ret (C.Digest digest)))
        (B.step p policy) (context_post p limit n a args s) s)
  = if n = PSK then ()
    else (
      eval p policy limit (C.HashInput a args) s;
      Hoare.call_rule #B.request #C.context #B.state #B.response (B.Eval (C.HashInput a args))
        (fun digest -> O.Ret (C.Digest digest)) (B.step p policy)
        (evaluated p limit (C.HashInput a args) s) (context_post p limit n a args s) (fun _ _ -> ()) s
    )

let expand_body (p:C.primitives) (policy:B.policy) (limit:nat)
  (n:name) (a:hash_algorithm) (parent:H.handle) (label args:bytes)
  (h:H.handle{h == H.Expand n label parent args}) (s:B.state)
  : Lemma
      (requires invariant p limit s /\ H.level h <= limit /\ H.algorithm h == Some a)
      (ensures Hoare.wp (Core.expand_body n a h parent label args) (B.step p policy)
        (fun _ next -> invariant p limit next) s)
  = S.get p policy limit (H.name_of parent) parent s;
    Hoare.call_rule #B.request #H.handle #B.state #B.response (B.Get (H.name_of parent) parent)
      (fun (stored:K.tagged & bool) ->
        O.bind #B.request #B.response #C.context #H.handle
          (if n = PSK then O.Ret (C.Raw args)
           else O.Call (B.Eval (C.HashInput a args)) (fun digest -> O.Ret (C.Digest digest)))
          (fun ctx -> O.Call (B.Eval (C.ExpandInput a (fst stored).value label ctx)) (fun value ->
            O.invoke (B.Set n (Some (H.level h)) h (snd stored) {K.algorithm=Some a; K.value=value}))))
      (B.step p policy)
      (fun value next -> next == s /\ S.stored limit (H.name_of parent) parent s value)
      (fun _ next -> invariant p limit next)
      (fun stored s1 ->
        context p policy limit n a args s1;
        Hoare.bind_rule #B.request #C.context #H.handle #B.state #B.response
          (if n = PSK then O.Ret #B.request #B.response (C.Raw args)
           else O.Call (B.Eval (C.HashInput a args)) (fun digest -> O.Ret (C.Digest digest)))
          (fun ctx -> O.Call (B.Eval (C.ExpandInput a (fst stored).value label ctx)) (fun value ->
            O.invoke (B.Set n (Some (H.level h)) h (snd stored) {K.algorithm=Some a; K.value=value})))
          (B.step p policy) (context_post p limit n a args s1) (fun _ next -> invariant p limit next)
          (fun ctx s2 ->
            let input = C.ExpandInput a (fst stored).value label ctx in
            eval p policy limit input s2;
            Hoare.call_rule #B.request #H.handle #B.state #B.response (B.Eval input)
              (fun value -> O.invoke (B.Set n (Some (H.level h)) h (snd stored)
                {K.algorithm=Some a; K.value=value}))
              (B.step p policy) (evaluated p limit input s2) (fun _ next -> invariant p limit next)
              (fun value s3 ->
                if n <> PSK then History.seen_extension s2.crypto s3.crypto (C.HashInput a args);
                assert (T.traced p s3 h);
                invoke_set p policy limit n (Some (H.level h)) h (snd stored)
                  {K.algorithm=Some a; K.value=value} s3) s2) s1) s

let implementation (p:C.primitives) (policy:B.policy) (dh:Core.dh) (limit:nat)
  (q:Core.request) (s:B.state)
  : Lemma
      (requires invariant p limit s)
      (ensures Hoare.wp (Core.implementation dh false limit q) (B.step p policy)
        (fun _ next -> invariant p limit next) s)
  = (match q as q' returns
      (state:B.state{invariant p limit state} ->
        Lemma (Hoare.wp (Core.implementation dh false limit q') (B.step p policy)
          (fun _ next -> invariant p limit next) state)) with
    | Core.Extract n left right -> fun s ->
      let h = H.Extract n left right in
      if not (H.valid h) || H.level h > limit then ()
      else (match H.algorithm h with
        | None -> ()
        | Some a -> extract_body p policy limit n a left right h s)
    | Core.Expand n parent resuming args -> fun s ->
      (match Core.label n resuming with
       | None -> ()
       | Some label ->
         let h = H.Expand n label parent args in
         if not (H.valid h) || H.level h > limit then ()
         else match H.algorithm h with
           | None -> ()
           | Some a -> expand_body p policy limit n a parent label args h s)
    | _ -> fun s -> root p policy dh limit q s) s

let step (p:C.primitives) (policy:B.policy) (dh:Core.dh) (limit:nat)
  (q:Core.request) (s:B.state)
  : Lemma
      (requires invariant p limit s)
      (ensures D.supported (E.run (Core.implementation dh false limit q) (B.step p policy) s)
        (Hoare.outcome #(Core.response q) (fun _ next -> invariant p limit next)))
  = implementation p policy dh limit q s;
    Hoare.sound (Core.implementation dh false limit q) (B.step p policy) (fun _ next -> invariant p limit next) s

let initialized (#a:Type0) (p:C.primitives) (policy:B.policy) (dh:Core.dh) (limit:nat)
  (adversary:O.code Core.request Core.response a)
  : Lemma
      (D.supported (E.run adversary (fun q state -> E.run (Core.implementation dh false limit q)
        (B.step p policy) state) B.initial) (Hoare.outcome #a (fun _ next -> invariant p limit next)))
  = S.initial limit;
    T.initial p;
    let handler = fun q state -> E.run (Core.implementation dh false limit q) (B.step p policy) state in
    Hoare.invariant adversary handler (invariant p limit) (fun q state -> step p policy dh limit q state) B.initial;
    Hoare.sound adversary handler (fun _ next -> invariant p limit next) B.initial
