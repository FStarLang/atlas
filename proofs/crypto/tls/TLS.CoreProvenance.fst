module TLS.CoreProvenance

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module P = TLS.Provenance
module S = TLS.StateInvariant
module CA = TLS.CoreAccess
module Primitive = TLS.PrimitiveAccess
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Access = SSProve.Access
module Hoare = SSProve.Hoare

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let invariant (p:C.primitives) (limit:nat) (s:B.state) : prop =
  S.invariant limit s /\ P.invariant p s

let root_ideal (policy:B.policy) : prop =
  forall n level. policy.ideal n level ==> n == PSK /\ level == 0

let derived_not_ideal (policy:B.policy) (h:H.handle)
  : Lemma
      (requires root_ideal policy /\ P.derived h)
      (ensures not (policy.ideal (H.name_of h) (H.level h)))
  = match h with
    | H.Extract n _ _ -> (match n with | PSK -> () | _ -> ())
    | H.Expand _ _ _ _ -> ()
    | _ -> ()

let same_stores (p:C.primitives) (limit:nat) (before after:B.state)
  : Lemma
      (requires invariant p limit before /\ before.stores == after.stores)
      (ensures invariant p limit after)
  = S.same_stores limit before after;
    P.same_stores p before after

let set (p:C.primitives) (policy:B.policy) (limit:nat) (n:name) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:B.state)
  : Lemma
      (requires root_ideal policy /\ invariant p limit s /\ H.level h <= limit /\
        H.name_of h == n /\ P.value p s h honest key.value)
      (ensures D.supported (B.step p policy (B.Set n level h honest key) s)
        (Hoare.outcome #H.handle (fun _ next -> invariant p limit next)))
  = if P.derived h then derived_not_ideal policy h;
    S.store limit s n;
    S.set p policy limit n level h honest key s;
    P.set p policy n level h honest key s;
    D.supported_conj (B.step p policy (B.Set n level h honest key) s)
      (Hoare.outcome (S.set_post limit h))
      (Hoare.outcome #H.handle (fun _ next -> P.invariant p next));
    D.supported_mono (B.step p policy (B.Set n level h honest key) s)
      (fun x -> Hoare.outcome (S.set_post limit h) x /\
        Hoare.outcome #H.handle (fun _ next -> P.invariant p next) x)
      (Hoare.outcome #H.handle (fun _ next -> invariant p limit next))

let invoke_set (p:C.primitives) (policy:B.policy) (limit:nat) (n:name) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:B.state)
  : Lemma
      (requires root_ideal policy /\ invariant p limit s /\ H.level h <= limit /\
        H.name_of h == n /\ P.value p s h honest key.value)
      (ensures Hoare.wp (O.invoke (B.Set n level h honest key)) (B.step p policy)
        (fun _ next -> invariant p limit next) s)
  = set p policy limit n level h honest key s;
    Hoare.invoke (B.Set n level h honest key) (B.step p policy)
      (fun _ next -> invariant p limit next) s

let eval (p:C.primitives) (policy:B.policy) (limit:nat) (input:C.input) (s:B.state)
  : Lemma
      (requires invariant p limit s)
      (ensures D.supported (B.step p policy (B.Eval input) s)
        (Hoare.outcome #secret (fun value (next:B.state) ->
          invariant p limit next /\ next.stores == s.stores /\ value == C.evaluate p input)))
  = if policy.reject_collision (C.kind_of input) &&
       C.collision input (C.evaluate p input) s.crypto then ()
    else same_stores p limit s {s with crypto=C.record input (C.evaluate p input) s.crypto}

let root_allowed (limit:nat) (q:B.request) : bool =
  CA.allowed limit q &&
  (match q with | B.Set n _ h _ _ -> H.name_of h = n && not (P.derived h) | _ -> true)

let root_step (p:C.primitives) (policy:B.policy) (limit:nat) (q:B.request) (s:B.state)
  : Lemma
      (requires root_ideal policy /\ invariant p limit s /\ root_allowed limit q)
      (ensures D.supported (B.step p policy q s)
        (Hoare.outcome #(B.response q) (fun _ next -> invariant p limit next)))
  = match q with
    | B.Set n level h honest key ->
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
        (Hoare.outcome #secret (fun value (next:B.state) ->
          invariant p limit next /\ next.stores == s.stores /\ value == C.evaluate p input))
        (Hoare.outcome #(B.response q) (fun _ next -> invariant p limit next))
    | B.WriteExponent x e ->
      same_stores p limit s {s with exponents=(fun other -> if other = x then Some e else s.exponents other)};
      B.write_exponent_step p policy x e s

let root_request (q:Core.request) : bool =
  match q with | Core.Extract _ _ _ | Core.Expand _ _ _ _ -> false | _ -> true

let root_access (dh:Core.dh) (limit:nat) (q:Core.request{root_request q})
  : Lemma (Access.uses (Core.implementation dh false limit q) (root_allowed limit))
  = match q with
    | Core.Generate group -> Primitive.generate_access_generic (root_allowed limit) dh group
    | Core.Combine x y -> Primitive.combine_access_generic (root_allowed limit) dh x y
    | _ -> ()

let root (p:C.primitives) (policy:B.policy) (dh:Core.dh) (limit:nat)
  (q:Core.request{root_request q}) (s:B.state)
  : Lemma
      (requires root_ideal policy /\ invariant p limit s)
      (ensures Hoare.wp (Core.implementation dh false limit q) (B.step p policy)
        (fun _ next -> invariant p limit next) s)
  = root_access dh limit q;
    Hoare.access_invariant (Core.implementation dh false limit q) (root_allowed limit)
      (B.step p policy) (invariant p limit)
      (fun request state -> root_step p policy limit request state) s

let extract_body (p:C.primitives) (policy:B.policy) (limit:nat)
  (n:name) (a:hash_algorithm) (left right:H.handle)
  (h:H.handle{h == H.Extract n left right}) (s:B.state)
  : Lemma
      (requires root_ideal policy /\ invariant p limit s /\
        H.level h <= limit /\ H.algorithm h == Some a)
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
            eval p policy limit (C.ExtractInput a (fst stored1).value (fst stored2).value) s2;
            Hoare.call_rule #B.request #H.handle #B.state #B.response
              (B.Eval (C.ExtractInput a (fst stored1).value (fst stored2).value))
              (fun computed -> O.invoke (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
                {K.algorithm=Some a; K.value=computed}))
              (B.step p policy)
              (fun value (next:B.state) -> invariant p limit next /\ next.stores == s2.stores /\
                value == C.evaluate p (C.ExtractInput a (fst stored1).value (fst stored2).value))
              (fun _ next -> invariant p limit next)
              (fun computed s3 ->
                assert (P.value p s3 h (snd stored1 || snd stored2) computed);
                invoke_set p policy limit n (Some (H.level h)) h (snd stored1 || snd stored2)
                  {K.algorithm=Some a; K.value=computed} s3) s2) s1) s

let context (p:C.primitives) (policy:B.policy) (limit:nat)
  (n:name) (a:hash_algorithm) (args:bytes) (s:B.state)
  : Lemma
      (requires invariant p limit s)
      (ensures Hoare.wp
        (if n = PSK then O.Ret #B.request #B.response (C.Raw args)
         else O.Call (B.Eval (C.HashInput a args)) (fun digest -> O.Ret (C.Digest digest)))
        (B.step p policy) (fun ctx (next:B.state) ->
          invariant p limit next /\ next.stores == s.stores /\ ctx == P.context p n a args) s)
  = if n = PSK then ()
    else (
      eval p policy limit (C.HashInput a args) s;
      Hoare.call_rule #B.request #C.context #B.state #B.response (B.Eval (C.HashInput a args))
        (fun digest -> O.Ret (C.Digest digest)) (B.step p policy)
        (fun value (next:B.state) -> invariant p limit next /\ next.stores == s.stores /\
          value == C.evaluate p (C.HashInput a args))
        (fun ctx (next:B.state) -> invariant p limit next /\ next.stores == s.stores /\
          ctx == P.context p n a args)
        (fun _ _ -> ()) s
    )

let expand_body (p:C.primitives) (policy:B.policy) (limit:nat)
  (n:name) (a:hash_algorithm) (parent:H.handle) (label args:bytes)
  (h:H.handle{h == H.Expand n label parent args}) (s:B.state)
  : Lemma
      (requires root_ideal policy /\ invariant p limit s /\
        H.level h <= limit /\ H.algorithm h == Some a)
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
          (B.step p policy)
          (fun ctx (next:B.state) -> invariant p limit next /\ next.stores == s1.stores /\
            ctx == P.context p n a args)
          (fun _ next -> invariant p limit next)
          (fun ctx s2 ->
            eval p policy limit (C.ExpandInput a (fst stored).value label ctx) s2;
            Hoare.call_rule #B.request #H.handle #B.state #B.response
              (B.Eval (C.ExpandInput a (fst stored).value label ctx))
              (fun value -> O.invoke (B.Set n (Some (H.level h)) h (snd stored)
                {K.algorithm=Some a; K.value=value}))
              (B.step p policy)
              (fun value (next:B.state) -> invariant p limit next /\ next.stores == s2.stores /\
                value == C.evaluate p (C.ExpandInput a (fst stored).value label ctx))
              (fun _ next -> invariant p limit next)
              (fun value s3 ->
                assert (P.value p s3 h (snd stored) value);
                invoke_set p policy limit n (Some (H.level h)) h (snd stored)
                  {K.algorithm=Some a; K.value=value} s3) s2) s1) s

let implementation (p:C.primitives) (policy:B.policy) (dh:Core.dh) (limit:nat)
  (q:Core.request) (s:B.state)
  : Lemma
      (requires root_ideal policy /\ invariant p limit s)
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
      (requires root_ideal policy /\ invariant p limit s)
      (ensures D.supported
        (E.run (Core.implementation dh false limit q) (B.step p policy) s)
        (Hoare.outcome #(Core.response q) (fun _ next -> invariant p limit next)))
  = implementation p policy dh limit q s;
    Hoare.sound (Core.implementation dh false limit q) (B.step p policy)
      (fun _ next -> invariant p limit next) s

let run (#a:Type0) (p:C.primitives) (policy:B.policy) (dh:Core.dh) (limit:nat)
  (adversary:O.code Core.request Core.response a) (s:B.state)
  : Lemma
      (requires root_ideal policy /\ invariant p limit s)
      (ensures D.supported
        (E.run adversary (fun q state -> E.run (Core.implementation dh false limit q)
          (B.step p policy) state) s)
        (Hoare.outcome #a (fun _ next -> invariant p limit next)))
  = let handler = fun q state -> E.run (Core.implementation dh false limit q) (B.step p policy) state in
    Hoare.invariant adversary handler (invariant p limit)
      (fun request state -> step p policy dh limit request state) s;
    Hoare.sound adversary handler (fun _ next -> invariant p limit next) s

let initialized (#a:Type0) (p:C.primitives) (policy:B.policy) (dh:Core.dh) (limit:nat)
  (adversary:O.code Core.request Core.response a)
  : Lemma
      (requires root_ideal policy)
      (ensures D.supported
        (E.run adversary (fun q state -> E.run (Core.implementation dh false limit q)
          (B.step p policy) state) B.initial)
        (Hoare.outcome #a (fun _ next -> invariant p limit next)))
  = S.initial limit;
    P.initial p;
    run p policy dh limit adversary B.initial
