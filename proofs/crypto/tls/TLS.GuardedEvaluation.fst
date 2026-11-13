module TLS.GuardedEvaluation

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module P = TLS.Provenance
module ME = TLS.MappingEvaluation
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let rejects (p:C.primitives) (policy:B.policy) (s:B.state) (input:C.input) : bool =
  policy.reject_collision (C.kind_of input) && C.collision input (C.evaluate p input) s.crypto

let blocked (p:C.primitives) (policy:B.policy) (s:B.state) (h:H.handle) : bool =
  match h,H.algorithm h with
  | H.Extract _ left right,Some a ->
    (match (s.stores (H.name_of left)).keys left,(s.stores (H.name_of right)).keys right with
     | Some k1,Some k2 -> rejects p policy s (C.ExtractInput a k1.K.value k2.K.value)
     | _ -> false)
  | H.Expand n label parent args,Some a ->
    (match (s.stores (H.name_of parent)).keys parent with
     | None -> false
     | Some key ->
       (n <> PSK && rejects p policy s (C.HashInput a args)) ||
       rejects p policy (if n = PSK then s else ME.eval_state p (C.HashInput a args) s)
         (C.ExpandInput a key.K.value label (P.context p n a args)))
  | _ -> false

let result (p:C.primitives) (policy:B.policy) (s:B.state) (h:H.handle)
  : D.dist (E.result (H.handle & B.state)) =
  if blocked p policy s h then D.Abort else ME.result p policy s h

let run_eval (#a:Type0) (p:C.primitives) (policy:B.policy) (s:B.state) (input:C.input)
  (k:secret -> O.code B.request B.response a)
  : Lemma
      (E.run (O.Call (B.Eval input) k) (B.step p policy) s ==
        (if rejects p policy s input then D.Abort
         else E.run (k (C.evaluate p input)) (B.step p policy) (ME.eval_state p input s)))
  = if rejects p policy s input then ()
    else E.call_normal #B.request #a #B.state #B.response (B.Eval input) k (B.step p policy)
      s (ME.eval_state p input s) (C.evaluate p input)

let extract_body (p:C.primitives) (policy:B.policy) (n:name) (a:hash_algorithm)
  (left right:H.handle) (h:H.handle{h == H.Extract n left right}) (s:B.state)
  : Lemma
      (requires H.algorithm h == Some a)
      (ensures E.run (Core.extract_body false n a h left right) (B.step p policy) s == result p policy s h)
  = assert (Core.extract_body false n a h left right ==
      O.Call (B.Get (H.name_of left) left) (ME.extract_read n a h right))
      by (FStar.Tactics.trefl ());
    ME.run_get p policy s left (ME.extract_read n a h right);
    match (s.stores (H.name_of left)).keys left with
    | None -> ()
    | Some key1 ->
      let stored1 = ({K.algorithm=H.algorithm left; K.value=key1.value},key1.honest) in
      ME.run_get p policy s right (ME.extract_eval n a h stored1);
      match (s.stores (H.name_of right)).keys right with
      | None -> ()
      | Some key2 ->
        let input = C.ExtractInput a key1.value key2.value in
        let value = C.evaluate p input in
        run_eval #H.handle p policy s input
          (fun computed -> O.invoke #B.request #B.response (B.Set n (Some (H.level h)) h
            (key1.honest || key2.honest) {K.algorithm=Some a; K.value=computed}));
        if not (rejects p policy s input) then
          E.run_invoke (B.Set n (Some (H.level h)) h (key1.honest || key2.honest)
            {K.algorithm=Some a; K.value=value}) (B.step p policy) (ME.eval_state p input s)

let expand_body (p:C.primitives) (policy:B.policy) (n:name) (a:hash_algorithm)
  (parent:H.handle) (label args:bytes) (h:H.handle{h == H.Expand n label parent args}) (s:B.state)
  : Lemma
      (requires H.algorithm h == Some a)
      (ensures E.run (Core.expand_body n a h parent label args) (B.step p policy) s == result p policy s h)
  = assert (Core.expand_body n a h parent label args ==
      O.Call #B.request #B.response #H.handle (B.Get (H.name_of parent) parent) (fun stored ->
        O.bind #B.request #B.response #C.context #H.handle (if n = PSK then O.Ret (C.Raw args)
          else O.Call (B.Eval (C.HashInput a args)) (fun digest -> O.Ret (C.Digest digest)))
          (ME.expand_eval n a h label stored)))
      by (FStar.Tactics.trefl ());
    ME.run_get #H.handle p policy s parent (fun stored ->
      O.bind #B.request #B.response #C.context #H.handle
        (if n = PSK then O.Ret (C.Raw args)
         else O.Call (B.Eval (C.HashInput a args)) (fun digest -> O.Ret (C.Digest digest)))
        (ME.expand_eval n a h label stored));
    match (s.stores (H.name_of parent)).keys parent with
    | None -> ()
    | Some key ->
      let stored = ({K.algorithm=H.algorithm parent; K.value=key.value},key.honest) in
      let ctx = P.context p n a args in
      let next = if n = PSK then s else ME.eval_state p (C.HashInput a args) s in
      if n = PSK then (
        assert (O.bind (O.Ret (C.Raw args)) (ME.expand_eval n a h label stored) ==
          ME.expand_eval n a h label stored (C.Raw args))
          by (FStar.Tactics.trefl ())
      ) else (
        assert (O.bind #B.request #B.response #C.context #H.handle
          (O.Call (B.Eval (C.HashInput a args)) (fun digest -> O.Ret (C.Digest digest)))
          (ME.expand_eval n a h label stored) ==
          O.Call (B.Eval (C.HashInput a args)) (fun digest -> ME.expand_eval n a h label stored (C.Digest digest)))
          by (FStar.Tactics.trefl ());
        run_eval #H.handle p policy s (C.HashInput a args)
          (fun digest -> ME.expand_eval n a h label stored (C.Digest digest))
      );
      if n = PSK || not (rejects p policy s (C.HashInput a args)) then (
        let input = C.ExpandInput a key.value label ctx in
        let value = C.evaluate p input in
        run_eval #H.handle p policy next input
          (fun value -> O.invoke #B.request #B.response (B.Set n (Some (H.level h)) h key.honest
            {K.algorithm=Some a; K.value=value}));
        if not (rejects p policy next input) then
          E.run_invoke (B.Set n (Some (H.level h)) h key.honest {K.algorithm=Some a; K.value=value})
            (B.step p policy) (ME.eval_state p input next)
      )
