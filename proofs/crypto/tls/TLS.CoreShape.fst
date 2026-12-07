module TLS.CoreShape

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module S = TLS.StateInvariant
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let handle_post (limit:nat) (algorithm:option hash_algorithm) (h:H.handle) (s:B.state) : prop =
  S.invariant limit s /\ H.level h <= limit /\ H.algorithm h == algorithm /\ S.available h s

let set (p:C.primitives) (policy:B.policy) (limit:nat) (n:name) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:B.state)
  : Lemma
      (requires S.invariant limit s /\ H.level h <= limit)
      (ensures Hoare.wp (O.invoke (B.Set n level h honest key)) (B.step p policy) (handle_post limit (H.algorithm h)) s)
  = S.set p policy limit n level h honest key s;
    Hoare.invoke (B.Set n level h honest key) (B.step p policy) (S.set_post limit h) s;
    Hoare.consequence (O.invoke (B.Set n level h honest key)) (B.step p policy)
      (S.set_post limit h) (handle_post limit (H.algorithm h)) s

let sample_set (p:C.primitives) (policy:B.policy) (limit:nat)
  (n:name) (a:hash_algorithm) (h:H.handle) (honest:bool) (d:D.dist secret) (s:B.state)
  : Lemma
      (requires S.invariant limit s /\ H.level h <= limit)
      (ensures Hoare.wp
        (O.bind #B.request #B.response #secret #H.handle (O.sample d) (fun key ->
          O.invoke #B.request #B.response (B.Set n (Some (H.level h)) h honest {K.algorithm=Some a; K.value=key})))
        (B.step p policy) (handle_post limit (H.algorithm h)) s)
  = D.supported_all d (fun _ -> S.invariant limit s);
    Hoare.sample d (B.step p policy) (fun _ next -> S.invariant limit next) s;
    Hoare.bind_rule #B.request #secret #H.handle #B.state #B.response
      (O.sample #B.request #B.response d)
      (fun key -> O.invoke #B.request #B.response (B.Set n (Some (H.level h)) h honest {K.algorithm=Some a; K.value=key}))
      (B.step p policy) (fun _ next -> S.invariant limit next) (handle_post limit (H.algorithm h))
      (fun key next -> set p policy limit n (Some (H.level h)) h honest
        {K.algorithm=Some a; K.value=key} next) s

let extract_body (p:C.primitives) (policy:B.policy) (limit:nat)
  (randomize:bool) (n:name) (a:hash_algorithm) (left right:H.handle)
  (h:H.handle{h == H.Extract n left right}) (s:B.state)
  : Lemma
      (requires S.invariant limit s)
      (ensures Hoare.wp (Core.extract_body_with_randomization randomize n a h left right)
        (B.step p policy) (handle_post (limit+1) (H.algorithm h)) s)
  = S.get p policy limit (H.name_of left) left s;
    Hoare.call_rule #B.request #H.handle #B.state #B.response (B.Get (H.name_of left) left)
      (fun (stored1:K.tagged & bool) ->
        O.Call (B.Get (H.name_of right) right) (fun (stored2:K.tagged & bool) ->
        O.Call (B.Eval (C.ExtractInput a (fst stored1).value (fst stored2).value)) (fun computed ->
          O.bind #B.request #B.response #secret #H.handle
            (O.sample (if randomize && snd stored2 then uniform (width a) else D.Return computed))
            (fun key -> O.invoke #B.request #B.response (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
              {K.algorithm=Some a; K.value=key})))))
      (B.step p policy)
      (fun value next -> next == s /\ S.stored limit (H.name_of left) left s value)
      (handle_post (limit+1) (H.algorithm h))
      (fun stored1 s1 ->
        S.get p policy limit (H.name_of right) right s1;
        Hoare.call_rule #B.request #H.handle #B.state #B.response (B.Get (H.name_of right) right)
          (fun (stored2:K.tagged & bool) ->
            O.Call (B.Eval (C.ExtractInput a (fst stored1).value (fst stored2).value)) (fun computed ->
              O.bind #B.request #B.response #secret #H.handle
                (O.sample (if randomize && snd stored2 then uniform (width a) else D.Return computed))
                (fun key -> O.invoke #B.request #B.response (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
                  {K.algorithm=Some a; K.value=key}))))
          (B.step p policy)
          (fun value next -> next == s1 /\ S.stored limit (H.name_of right) right s1 value)
          (handle_post (limit+1) (H.algorithm h))
          (fun stored2 s2 ->
            assert (H.level h <= limit);
            S.eval p policy limit (C.ExtractInput a (fst stored1).value (fst stored2).value) s2;
            Hoare.call_rule #B.request #H.handle #B.state #B.response
              (B.Eval (C.ExtractInput a (fst stored1).value (fst stored2).value))
              (fun computed ->
                O.bind #B.request #B.response #secret #H.handle
                  (O.sample (if randomize && snd stored2 then uniform (width a) else D.Return computed))
                  (fun key -> O.invoke #B.request #B.response (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
                    {K.algorithm=Some a; K.value=key})))
              (B.step p policy)
              (fun value next -> S.invariant limit next /\
                value == C.evaluate p (C.ExtractInput a (fst stored1).value (fst stored2).value))
              (handle_post (limit+1) (H.algorithm h))
              (fun computed s3 ->
                S.monotone limit (limit+1) s3;
                sample_set p policy (limit+1) n a h (snd stored1 || snd stored2)
                  (if randomize && snd stored2 then uniform (width a) else D.Return computed) s3) s2)
          s1) s

let extract (p:C.primitives) (policy:B.policy) (limit:nat)
  (randomize_dh:bool) (max_level:nat) (n:name) (left right:H.handle) (s:B.state)
  : Lemma
      (requires S.invariant limit s)
      (ensures Hoare.wp (Core.extract randomize_dh max_level n left right)
        (B.step p policy) (handle_post (limit+1) (H.algorithm (H.Extract n left right))) s)
  = let h = H.Extract n left right in
    if not (H.valid h) || H.level h > max_level then ()
    else match H.algorithm h with
      | None -> ()
      | Some a -> extract_body p policy limit (randomize_dh && n = HS) n a left right h s

let context (p:C.primitives) (policy:B.policy) (limit:nat)
  (n:name) (a:hash_algorithm) (args:bytes) (s:B.state)
  : Lemma
      (requires S.invariant limit s)
      (ensures Hoare.wp
        (if n = PSK then O.Ret #B.request #B.response (C.Raw args)
         else O.Call (B.Eval (C.HashInput a args)) (fun digest -> O.Ret (C.Digest digest)))
        (B.step p policy) (fun _ next -> S.invariant limit next) s)
  = if n = PSK then ()
    else (
      S.eval p policy limit (C.HashInput a args) s;
      Hoare.call_rule #B.request #C.context #B.state #B.response
        (B.Eval (C.HashInput a args)) (fun digest -> O.Ret (C.Digest digest))
        (B.step p policy)
        (fun value next -> S.invariant limit next /\ value == C.evaluate p (C.HashInput a args))
        (fun _ next -> S.invariant limit next) (fun _ _ -> ()) s
    )

let expand_body (p:C.primitives) (policy:B.policy) (limit:nat)
  (n:name) (a:hash_algorithm) (parent:H.handle) (label args:bytes)
  (h:H.handle{h == H.Expand n label parent args}) (s:B.state)
  : Lemma
      (requires S.invariant limit s)
      (ensures Hoare.wp (Core.expand_body n a h parent label args)
        (B.step p policy) (handle_post (limit+1) (H.algorithm h)) s)
  = S.get p policy limit (H.name_of parent) parent s;
    Hoare.call_rule #B.request #H.handle #B.state #B.response (B.Get (H.name_of parent) parent)
      (fun (stored:K.tagged & bool) ->
        O.bind #B.request #B.response #C.context #H.handle
          (if n = PSK then O.Ret (C.Raw args)
                else O.Call (B.Eval (C.HashInput a args)) (fun digest -> O.Ret (C.Digest digest)))
          (fun ctx -> O.Call (B.Eval (C.ExpandInput a (fst stored).value label ctx)) (fun value ->
            O.invoke #B.request #B.response (B.Set n (Some (H.level h)) h (snd stored) {K.algorithm=Some a; K.value=value}))))
      (B.step p policy)
      (fun value next -> next == s /\ S.stored limit (H.name_of parent) parent s value)
      (handle_post (limit+1) (H.algorithm h))
      (fun stored s1 ->
        assert (H.level h <= limit+1);
        context p policy limit n a args s1;
        Hoare.bind_rule #B.request #C.context #H.handle #B.state #B.response
          (if n = PSK then O.Ret #B.request #B.response (C.Raw args)
           else O.Call (B.Eval (C.HashInput a args)) (fun digest -> O.Ret (C.Digest digest)))
          (fun ctx -> O.Call (B.Eval (C.ExpandInput a (fst stored).value label ctx)) (fun value ->
            O.invoke #B.request #B.response (B.Set n (Some (H.level h)) h (snd stored) {K.algorithm=Some a; K.value=value})))
          (B.step p policy) (fun _ next -> S.invariant limit next) (handle_post (limit+1) (H.algorithm h))
          (fun ctx s2 ->
            S.eval p policy limit (C.ExpandInput a (fst stored).value label ctx) s2;
            Hoare.call_rule #B.request #H.handle #B.state #B.response
              (B.Eval (C.ExpandInput a (fst stored).value label ctx))
              (fun value -> O.invoke #B.request #B.response (B.Set n (Some (H.level h)) h (snd stored)
                {K.algorithm=Some a; K.value=value}))
              (B.step p policy)
              (fun value next -> S.invariant limit next /\
                value == C.evaluate p (C.ExpandInput a (fst stored).value label ctx))
              (handle_post (limit+1) (H.algorithm h))
              (fun value s3 ->
                S.monotone limit (limit+1) s3;
                set p policy (limit+1) n (Some (H.level h)) h (snd stored)
                  {K.algorithm=Some a; K.value=value} s3) s2) s1) s

let expand (p:C.primitives) (policy:B.policy) (limit max_level:nat)
  (n:name) (parent:H.handle) (resuming:bool) (args:bytes) (s:B.state)
  : Lemma
      (requires S.invariant limit s)
      (ensures Hoare.wp (Core.expand max_level n parent resuming args)
        (B.step p policy) (handle_post (limit+1) (H.algorithm parent)) s)
  = match Core.label n resuming with
    | None -> ()
    | Some label ->
      let h = H.Expand n label parent args in
      if not (H.valid h) || H.level h > max_level then ()
      else match H.algorithm h with
        | None -> ()
        | Some a -> expand_body p policy limit n a parent label args h s

let generate (p:C.primitives) (policy:B.policy) (limit:nat)
  (dh:Core.dh) (group:nat) (s:B.state)
  : Lemma
      (requires S.invariant limit s)
      (ensures Hoare.wp (Core.generate dh group) (B.step p policy)
        (fun _ next -> S.invariant limit next) s)
  = D.supported_all (dh.sample_exponent group) (fun _ -> S.invariant limit s);
    Hoare.sample (dh.sample_exponent group) (B.step p policy) (fun _ next -> S.invariant limit next) s;
    Hoare.bind_rule #B.request #nat #nat #B.state #B.response
      (O.sample (dh.sample_exponent group))
      (fun exponent ->
        if dh.origin (dh.public_share group exponent) <> group then O.Fail
        else O.Call (B.WriteExponent (dh.public_share group exponent) exponent)
          (fun _ -> O.Ret (dh.public_share group exponent)))
      (B.step p policy) (fun _ next -> S.invariant limit next) (fun _ next -> S.invariant limit next)
      (fun exponent next ->
        if dh.origin (dh.public_share group exponent) <> group then ()
        else (
          S.write_exponent p policy limit (dh.public_share group exponent) exponent next;
          Hoare.call_rule #B.request #nat #B.state #B.response
            (B.WriteExponent (dh.public_share group exponent) exponent)
            (fun _ -> O.Ret (dh.public_share group exponent))
            (B.step p policy) (fun _ next -> S.invariant limit next)
            (fun _ next -> S.invariant limit next) (fun _ _ -> ()) next
        )) s

let combine (p:C.primitives) (policy:B.policy) (limit:nat)
  (dh:Core.dh) (x y:nat) (s:B.state)
  : Lemma
      (requires S.invariant limit s)
      (ensures Hoare.wp (Core.combine dh x y) (B.step p policy) (handle_post limit None) s)
  = if dh.group x <> dh.group y then ()
    else (
      S.read_exponent p policy limit x s;
      Hoare.call_rule #B.request #H.handle #B.state #B.response (B.ReadExponent x)
        (fun exponent -> match exponent with
          | None -> O.Fail
          | Some e ->
            O.Call (B.ReadExponent y) (fun other ->
              O.invoke (B.Set DH None (H.dh_handle x y) (Some? other && dh.trusted (dh.group x))
                {K.algorithm=None; K.value=dh.shared e y})))
        (B.step p policy) (fun _ next -> S.invariant limit next) (handle_post limit None)
        (fun exponent s1 ->
          match exponent with
          | None -> ()
          | Some e ->
            S.read_exponent p policy limit y s1;
            Hoare.call_rule #B.request #H.handle #B.state #B.response (B.ReadExponent y)
              (fun other -> O.invoke (B.Set DH None (H.dh_handle x y) (Some? other && dh.trusted (dh.group x))
                {K.algorithm=None; K.value=dh.shared e y}))
              (B.step p policy) (fun _ next -> S.invariant limit next) (handle_post limit None)
              (fun other s2 -> set p policy limit DH None (H.dh_handle x y) (Some? other && dh.trusted (dh.group x))
                {K.algorithm=None; K.value=dh.shared e y} s2) s1) s
    )

unfold let post (limit:nat) (q:Core.request) : Core.response q -> B.state -> prop =
  match q as q' returns (Core.response q' -> B.state -> prop) with
  | Core.Generate _ -> fun _ next -> S.invariant limit next
  | Core.GetOutput _ -> fun _ next -> S.invariant limit next
  | Core.Register _ a _ _ -> handle_post limit (Some a)
  | Core.Combine _ _ -> handle_post limit None
  | Core.Extract n left right -> handle_post limit (H.algorithm (H.Extract n left right))
  | Core.Expand _ parent _ _ -> handle_post limit (H.algorithm parent)

let implementation (p:C.primitives) (policy:B.policy) (limit:nat)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat) (q:Core.request) (s:B.state)
  : Lemma
      (requires S.invariant limit s)
      (ensures Hoare.wp (Core.implementation dh randomize_dh max_level q)
        (B.step p policy) (post (limit+1) q) s)
  = S.monotone limit (limit+1) s;
    (match q as q' returns
      (s:B.state{S.invariant limit s /\ S.invariant (limit+1) s} ->
        Lemma (Hoare.wp (Core.implementation dh randomize_dh max_level q')
          (B.step p policy) (post (limit+1) q') s)) with
    | Core.Register id a honest key -> fun s ->
      set p policy (limit+1) PSK (Some 0) (H.ApplicationPSK id a) honest
        {K.algorithm=Some a; K.value=key} s
    | Core.Generate group -> fun s -> generate p policy (limit+1) dh group s
    | Core.Combine x y -> fun s -> combine p policy (limit+1) dh x y s
    | Core.Extract n left right -> fun s -> extract p policy limit randomize_dh max_level n left right s
    | Core.Expand n parent resuming args -> fun s -> expand p policy limit max_level n parent resuming args s
    | Core.GetOutput h -> fun s ->
      S.get p policy (limit+1) (H.name_of h) h s;
      Hoare.invoke (B.Get (H.name_of h) h) (B.step p policy)
        (fun value next -> next == s /\ S.stored (limit+1) (H.name_of h) h s value) s;
      Hoare.consequence (O.invoke (B.Get (H.name_of h) h)) (B.step p policy)
        (fun value next -> next == s /\ S.stored (limit+1) (H.name_of h) h s value)
        (fun _ next -> S.invariant (limit+1) next) s) s

let step (p:C.primitives) (policy:B.policy) (limit:nat)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat) (q:Core.request) (s:B.state)
  : Lemma
      (requires S.invariant limit s)
      (ensures D.supported
        (E.run (Core.implementation dh randomize_dh max_level q) (B.step p policy) s)
        (Hoare.outcome (post (limit+1) q)))
  = implementation p policy limit dh randomize_dh max_level q s;
    Hoare.sound (Core.implementation dh randomize_dh max_level q)
      (B.step p policy) (post (limit+1) q) s

let post_invariant (limit:nat) (q:Core.request) (value:Core.response q) (s:B.state)
  : Lemma
      (requires post limit q value s)
      (ensures S.invariant limit s)
  = match q with
    | Core.Register _ _ _ _ | Core.Generate _ | Core.Combine _ _ |
      Core.Extract _ _ _ | Core.Expand _ _ _ _ | Core.GetOutput _ -> ()
