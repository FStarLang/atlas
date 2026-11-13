module TLS.MappingEvaluation

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module P = TLS.Provenance
module DS = TLS.MappingDerivedStore
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let unguarded (policy:B.policy) : prop = forall kind. not (policy.reject_collision kind)

let eval_state (p:C.primitives) (input:C.input) (s:B.state) : B.state =
  {s with crypto=C.record input (C.evaluate p input) s.crypto}

let after (p:C.primitives) (s:B.state) (h:H.handle) : B.state =
  match h,H.algorithm h with
  | H.Extract _ left right,Some a ->
    (match (s.stores (H.name_of left)).keys left,(s.stores (H.name_of right)).keys right with
    | Some (k1:K.stored),Some (k2:K.stored) -> eval_state p (C.ExtractInput a k1.K.value k2.K.value) s
    | _ -> s)
  | H.Expand n label parent args,Some a ->
    (match (s.stores (H.name_of parent)).keys parent with
    | Some (key:K.stored) ->
      let next = if n = PSK then s else eval_state p (C.HashInput a args) s in
      eval_state p (C.ExpandInput a key.K.value label (P.context p n a args)) next
    | None -> s)
  | _ -> s

let frame (p:C.primitives) (s:B.state) (h:H.handle)
  : Lemma ((after p s h).stores == s.stores /\ (after p s h).exponents == s.exponents)
  = match h,H.algorithm h with
    | H.Extract _ left right,Some _ ->
      (match (s.stores (H.name_of left)).keys left,(s.stores (H.name_of right)).keys right with
       | Some _,Some _ -> () | _ -> ())
    | H.Expand _ _ parent _,Some _ ->
      (match (s.stores (H.name_of parent)).keys parent with | None | Some _ -> ())
    | _ -> ()

let result (p:C.primitives) (policy:B.policy) (s:B.state) (h:H.handle)
  : D.dist (E.result (H.handle & B.state)) =
  match P.expected p s h with
  | None -> D.Abort
  | Some key -> DS.set p policy h key (after p s h)

let run_get (#a:Type0) (p:C.primitives) (policy:B.policy) (s:B.state) (h:H.handle)
  (k:(K.tagged & bool) -> O.code B.request B.response a)
  : Lemma
      (E.run (O.Call (B.Get (H.name_of h) h) k) (B.step p policy) s ==
       (match (s.stores (H.name_of h)).keys h with
       | None -> D.Abort
       | Some key -> E.run (k ({K.algorithm=H.algorithm h; K.value=key.value},key.honest)) (B.step p policy) s))
  = match (s.stores (H.name_of h)).keys h with
    | None -> ()
    | Some key -> E.call_normal #B.request #a #B.state #B.response (B.Get (H.name_of h) h)
        k (B.step p policy) s s ({K.algorithm=H.algorithm h; K.value=key.value},key.honest)

let run_eval (#a:Type0) (p:C.primitives) (policy:B.policy) (s:B.state) (input:C.input)
  (k:secret -> O.code B.request B.response a)
  : Lemma
      (requires not (policy.reject_collision (C.kind_of input)))
      (ensures E.run (O.Call (B.Eval input) k) (B.step p policy) s ==
        E.run (k (C.evaluate p input)) (B.step p policy) (eval_state p input s))
  = E.call_normal #B.request #a #B.state #B.response (B.Eval input) k (B.step p policy)
      s (eval_state p input s) (C.evaluate p input)

let extract_eval (n:name) (a:hash_algorithm) (h:H.handle) (stored1 stored2:K.tagged & bool)
  : O.code B.request B.response H.handle =
  O.Call (B.Eval (C.ExtractInput a (fst stored1).value (fst stored2).value)) (fun computed ->
    O.invoke (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2) {K.algorithm=Some a; K.value=computed}))

let extract_read (n:name) (a:hash_algorithm) (h right:H.handle) (stored1:K.tagged & bool)
  : O.code B.request B.response H.handle =
  O.Call (B.Get (H.name_of right) right) (extract_eval n a h stored1)

let extract_body (p:C.primitives) (policy:B.policy) (n:name) (a:hash_algorithm)
  (left right:H.handle) (h:H.handle{h == H.Extract n left right}) (s:B.state)
  : Lemma
      (requires unguarded policy /\ H.algorithm h == Some a)
      (ensures E.run (Core.extract_body false n a h left right) (B.step p policy) s == result p policy s h)
  = assert (Core.extract_body false n a h left right ==
      O.Call (B.Get (H.name_of left) left) (extract_read n a h right))
      by (FStar.Tactics.trefl ());
    run_get p policy s left (extract_read n a h right);
    match (s.stores (H.name_of left)).keys left with
    | None -> ()
    | Some key1 ->
      let stored1 = ({K.algorithm=H.algorithm left; K.value=key1.value},key1.honest) in
      run_get p policy s right (extract_eval n a h stored1);
      match (s.stores (H.name_of right)).keys right with
      | None -> ()
      | Some key2 ->
        let input = C.ExtractInput a key1.value key2.value in
        let value = C.evaluate p input in
        run_eval #H.handle p policy s input
          (fun computed -> O.invoke #B.request #B.response (B.Set n (Some (H.level h)) h
            (key1.honest || key2.honest) {K.algorithm=Some a; K.value=computed}));
        E.run_invoke (B.Set n (Some (H.level h)) h (key1.honest || key2.honest)
          {K.algorithm=Some a; K.value=value}) (B.step p policy) (eval_state p input s)

let expand_eval (n:name) (a:hash_algorithm) (h:H.handle) (label:bytes) (stored:K.tagged & bool) (ctx:C.context)
  : O.code B.request B.response H.handle =
  O.Call (B.Eval (C.ExpandInput a (fst stored).value label ctx)) (fun value ->
    O.invoke (B.Set n (Some (H.level h)) h (snd stored) {K.algorithm=Some a; K.value=value}))

let expand_body (p:C.primitives) (policy:B.policy) (n:name) (a:hash_algorithm)
  (parent:H.handle) (label args:bytes) (h:H.handle{h == H.Expand n label parent args}) (s:B.state)
  : Lemma
      (requires unguarded policy /\ H.algorithm h == Some a)
      (ensures E.run (Core.expand_body n a h parent label args) (B.step p policy) s == result p policy s h)
  = assert (Core.expand_body n a h parent label args ==
      O.Call #B.request #B.response #H.handle (B.Get (H.name_of parent) parent) (fun stored ->
        O.bind #B.request #B.response #C.context #H.handle (if n = PSK then O.Ret (C.Raw args)
          else O.Call (B.Eval (C.HashInput a args)) (fun digest -> O.Ret (C.Digest digest)))
          (expand_eval n a h label stored)))
      by (FStar.Tactics.trefl ());
    run_get #H.handle p policy s parent (fun stored ->
      O.bind #B.request #B.response #C.context #H.handle
        (if n = PSK then O.Ret (C.Raw args)
         else O.Call (B.Eval (C.HashInput a args)) (fun digest -> O.Ret (C.Digest digest)))
        (expand_eval n a h label stored));
    match (s.stores (H.name_of parent)).keys parent with
    | None -> ()
    | Some key ->
      let stored = ({K.algorithm=H.algorithm parent; K.value=key.value},key.honest) in
      let ctx = P.context p n a args in
      let next = if n = PSK then s else eval_state p (C.HashInput a args) s in
      if n = PSK then (
        assert (O.bind (O.Ret (C.Raw args)) (expand_eval n a h label stored) ==
          expand_eval n a h label stored (C.Raw args))
          by (FStar.Tactics.trefl ())
      ) else (
        assert (O.bind #B.request #B.response #C.context #H.handle
          (O.Call (B.Eval (C.HashInput a args)) (fun digest -> O.Ret (C.Digest digest)))
          (expand_eval n a h label stored) ==
          O.Call (B.Eval (C.HashInput a args)) (fun digest -> expand_eval n a h label stored (C.Digest digest)))
          by (FStar.Tactics.trefl ());
        run_eval #H.handle p policy s (C.HashInput a args)
          (fun digest -> expand_eval n a h label stored (C.Digest digest))
      );
      let input = C.ExpandInput a key.value label ctx in
      let value = C.evaluate p input in
      run_eval #H.handle p policy next input
        (fun value -> O.invoke #B.request #B.response (B.Set n (Some (H.level h)) h key.honest
          {K.algorithm=Some a; K.value=value}));
      E.run_invoke (B.Set n (Some (H.level h)) h key.honest {K.algorithm=Some a; K.value=value})
        (B.step p policy) (eval_state p input next)
