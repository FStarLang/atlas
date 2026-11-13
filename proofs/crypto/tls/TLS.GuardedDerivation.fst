module TLS.GuardedDerivation

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module I = TLS.StoreInvariant
module B = TLS.Components
module C = TLS.Crypto
module P = TLS.Provenance
module T = TLS.DerivationTrace
module History = TLS.CryptoHistory
module Co = TLS.Codependence

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let all_guard (_:C.kind) : bool = true

let unique_parents (s:B.state) : prop =
  forall n. I.backed (s.stores n) /\ Log.dishonest_unique (s.stores n).log

let equal_keys (s:B.state) (left right:H.handle) (value:secret)
  : Lemma
      (requires unique_parents s /\ H.name_of left == H.name_of right /\
        (s.stores (H.name_of left)).keys left == Some {K.value=value; K.honest=false} /\
        (s.stores (H.name_of right)).keys right == Some {K.value=value; K.honest=false})
      (ensures left == right)
  = I.dishonest_keys_unique (s.stores (H.name_of left)) left right value

let extract (p:C.primitives) (s:B.state) (n:name)
  (left1 right1 left2 right2:H.handle) (value:secret)
  : Lemma
      (requires unique_parents s /\ History.invariant p all_guard s /\
        H.valid (H.Extract n left1 right1) /\ H.valid (H.Extract n left2 right2) /\
        T.traced p s (H.Extract n left1 right1) /\ T.traced p s (H.Extract n left2 right2) /\
        P.expected p s (H.Extract n left1 right1) == Some {K.value=value; K.honest=false} /\
        P.expected p s (H.Extract n left2 right2) == Some {K.value=value; K.honest=false})
      (ensures H.Extract n left1 right1 == H.Extract n left2 right2)
  = match H.algorithm (H.Extract n left1 right1),
          (s.stores (H.name_of left1)).keys left1, (s.stores (H.name_of right1)).keys right1 with
    | Some a, Some salt1, Some ikm1 ->
      (match H.algorithm (H.Extract n left2 right2),
             (s.stores (H.name_of left2)).keys left2, (s.stores (H.name_of right2)).keys right2 with
       | Some b, Some salt2, Some ikm2 ->
         let input1 = C.ExtractInput a salt1.K.value ikm1.K.value in
         let input2 = C.ExtractInput b salt2.K.value ikm2.K.value in
         Co.equal_outputs_same_algorithm p input1 input2;
         History.recorded_equal p all_guard s.crypto input1 input2;
         equal_keys s left1 left2 salt1.K.value;
         equal_keys s right1 right2 ikm1.K.value
       | _ -> ())
    | _ -> ()

let expand (p:C.primitives) (s:B.state) (n:name)
  (parent1 parent2:H.handle) (label1 args1 label2 args2:bytes) (value:secret)
  : Lemma
      (requires unique_parents s /\ History.invariant p all_guard s /\
        H.valid (H.Expand n label1 parent1 args1) /\ H.valid (H.Expand n label2 parent2 args2) /\
        T.traced p s (H.Expand n label1 parent1 args1) /\ T.traced p s (H.Expand n label2 parent2 args2) /\
        P.expected p s (H.Expand n label1 parent1 args1) == Some {K.value=value; K.honest=false} /\
        P.expected p s (H.Expand n label2 parent2 args2) == Some {K.value=value; K.honest=false})
      (ensures H.Expand n label1 parent1 args1 == H.Expand n label2 parent2 args2)
  = match H.algorithm (H.Expand n label1 parent1 args1), (s.stores (H.name_of parent1)).keys parent1 with
    | Some a, Some key1 ->
      (match H.algorithm (H.Expand n label2 parent2 args2), (s.stores (H.name_of parent2)).keys parent2 with
       | Some b, Some key2 ->
         let input1 = C.ExpandInput a key1.K.value label1 (P.context p n a args1) in
         let input2 = C.ExpandInput b key2.K.value label2 (P.context p n b args2) in
         Co.equal_outputs_same_algorithm p input1 input2;
         History.recorded_equal p all_guard s.crypto input1 input2;
         equal_keys s parent1 parent2 key1.K.value;
         if n <> PSK then History.recorded_equal p all_guard s.crypto (C.HashInput a args1) (C.HashInput b args2)
       | _ -> ())
    | _ -> ()

let different_forms (n:name) (left right parent:H.raw) (label args:bytes)
  : Lemma
      (requires H.valid (H.Extract n left right))
      (ensures not (H.valid (H.Expand n label parent args)))
  = match n with
    | ES | HS | AS -> ()
    | _ -> ()

let derived_unique (p:C.primitives) (s:B.state) (left right:H.handle) (value:secret)
  : Lemma
      (requires unique_parents s /\ History.invariant p all_guard s /\
        H.name_of left == H.name_of right /\ P.derived left /\ P.derived right /\
        T.traced p s left /\ T.traced p s right /\
        P.expected p s left == Some {K.value=value; K.honest=false} /\
        P.expected p s right == Some {K.value=value; K.honest=false})
      (ensures left == right)
  = match left,right with
    | H.Extract n l1 r1,H.Extract _ l2 r2 -> extract p s n l1 r1 l2 r2 value
    | H.Expand n label1 parent1 args1,H.Expand _ label2 parent2 args2 ->
      expand p s n parent1 parent2 label1 args1 label2 args2 value
    | H.Extract n l r,H.Expand _ label parent args -> different_forms n l r parent label args
    | H.Expand n label parent args,H.Extract _ l r -> different_forms n l r parent label args
    | _ -> ()
