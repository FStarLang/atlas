module TLS.Codependence

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module C = TLS.Crypto
module K = TLS.Store
module I = TLS.StoreInvariant
module Log = TLS.Log

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold let collision_pair (p:C.primitives) (left right:C.input) : prop =
  left <> right /\ C.kind_of left == C.kind_of right /\
  C.algorithm_of left == C.algorithm_of right /\
  C.evaluate p left == C.evaluate p right

let equal_outputs_same_algorithm (p:C.primitives) (left right:C.input)
  : Lemma
      (requires C.evaluate p left == C.evaluate p right)
      (ensures C.algorithm_of left == C.algorithm_of right)
  = width_injective (C.algorithm_of left) (C.algorithm_of right)

unfold let parent_collision (left right:H.handle) (key_left key_right:secret) : prop =
  left <> right /\ H.name_of left == H.name_of right /\ key_left == key_right

let extract_collision (p:C.primitives) (n:name) (a b:hash_algorithm)
  (salt_left ikm_left salt_right ikm_right:H.handle)
  (salt1 ikm1 salt2 ikm2:secret)
  : Lemma
      (requires
        H.valid (H.Extract n salt_left ikm_left) /\
        H.valid (H.Extract n salt_right ikm_right) /\
        H.Extract n salt_left ikm_left <> H.Extract n salt_right ikm_right /\
        p.extract a salt1 ikm1 == p.extract b salt2 ikm2)
      (ensures
        parent_collision salt_left salt_right salt1 salt2 \/
        parent_collision ikm_left ikm_right ikm1 ikm2 \/
        collision_pair p (C.ExtractInput a salt1 ikm1) (C.ExtractInput b salt2 ikm2))
  = equal_outputs_same_algorithm p (C.ExtractInput a salt1 ikm1) (C.ExtractInput b salt2 ikm2);
    if C.ExtractInput a salt1 ikm1 = C.ExtractInput b salt2 ikm2 then (
      H.extraction_identity n n salt_left ikm_left salt_right ikm_right
    )

let expansion_input (p:C.primitives) (n:name) (a:hash_algorithm)
  (key:secret) (label args:bytes) : C.input =
  C.ExpandInput a key label (if n = PSK then C.Raw args else C.Digest (p.hash a args))

let expand_collision (p:C.primitives) (n:name) (a b:hash_algorithm)
  (parent_left parent_right:H.handle) (key_left key_right:secret)
  (label_left args_left label_right args_right:bytes)
  : Lemma
      (requires
        H.valid (H.Expand n label_left parent_left args_left) /\
        H.valid (H.Expand n label_right parent_right args_right) /\
        H.Expand n label_left parent_left args_left <>
          H.Expand n label_right parent_right args_right /\
        C.evaluate p (expansion_input p n a key_left label_left args_left) ==
          C.evaluate p (expansion_input p n b key_right label_right args_right))
      (ensures
        parent_collision parent_left parent_right key_left key_right \/
        collision_pair p
          (expansion_input p n a key_left label_left args_left)
          (expansion_input p n b key_right label_right args_right) \/
        (n <> PSK /\ collision_pair p (C.HashInput a args_left) (C.HashInput b args_right)))
  = equal_outputs_same_algorithm p
      (expansion_input p n a key_left label_left args_left)
      (expansion_input p n b key_right label_right args_right);
    if expansion_input p n a key_left label_left args_left =
       expansion_input p n b key_right label_right args_right then (
      H.expansion_identity n n label_left label_right parent_left parent_right args_left args_right;
      if parent_left = parent_right then (
        assert (label_left == label_right /\ args_left <> args_right);
        if n = PSK then () else (
          assert (p.hash a args_left == p.hash b args_right);
          assert (collision_pair p (C.HashInput a args_left) (C.HashInput b args_right))
        )
      )
    )

let pair_triggers_guard (p:C.primitives) (left right:C.input)
  : Lemma
      (requires collision_pair p left right)
      (ensures C.collision right (C.evaluate p right) [(left,C.evaluate p left)])
  = ()

let extract_from_unique_parents (p:C.primitives) (n:name) (a b:hash_algorithm)
  (salt_left ikm_left salt_right ikm_right:H.handle)
  (salt1 ikm1 salt2 ikm2:secret)
  (salts:K.state (H.name_of salt_left)) (ikms:K.state (H.name_of ikm_left))
  : Lemma
      (requires
        I.backed salts /\ Log.dishonest_unique salts.log /\
        I.backed ikms /\ Log.dishonest_unique ikms.log /\
        salts.keys salt_left == Some {K.value=salt1; K.honest=false} /\
        salts.keys salt_right == Some {K.value=salt2; K.honest=false} /\
        ikms.keys ikm_left == Some {K.value=ikm1; K.honest=false} /\
        ikms.keys ikm_right == Some {K.value=ikm2; K.honest=false} /\
        H.valid (H.Extract n salt_left ikm_left) /\
        H.valid (H.Extract n salt_right ikm_right) /\
        H.Extract n salt_left ikm_left <> H.Extract n salt_right ikm_right /\
        p.extract a salt1 ikm1 == p.extract b salt2 ikm2)
      (ensures collision_pair p (C.ExtractInput a salt1 ikm1) (C.ExtractInput b salt2 ikm2))
  = extract_collision p n a b salt_left ikm_left salt_right ikm_right salt1 ikm1 salt2 ikm2;
    if salt1 = salt2 then I.dishonest_keys_unique salts salt_left salt_right salt1;
    if ikm1 = ikm2 then I.dishonest_keys_unique ikms ikm_left ikm_right ikm1

let expand_from_unique_parent (p:C.primitives) (n:name) (a b:hash_algorithm)
  (parent_left parent_right:H.handle) (key_left key_right:secret)
  (label_left args_left label_right args_right:bytes)
  (parents:K.state (H.name_of parent_left))
  : Lemma
      (requires
        I.backed parents /\ Log.dishonest_unique parents.log /\
        parents.keys parent_left == Some {K.value=key_left; K.honest=false} /\
        parents.keys parent_right == Some {K.value=key_right; K.honest=false} /\
        H.valid (H.Expand n label_left parent_left args_left) /\
        H.valid (H.Expand n label_right parent_right args_right) /\
        H.Expand n label_left parent_left args_left <>
          H.Expand n label_right parent_right args_right /\
        C.evaluate p (expansion_input p n a key_left label_left args_left) ==
          C.evaluate p (expansion_input p n b key_right label_right args_right))
      (ensures
        collision_pair p
          (expansion_input p n a key_left label_left args_left)
          (expansion_input p n b key_right label_right args_right) \/
        (n <> PSK /\ collision_pair p (C.HashInput a args_left) (C.HashInput b args_right)))
  = expand_collision p n a b parent_left parent_right key_left key_right
      label_left args_left label_right args_right;
    if key_left = key_right then I.dishonest_keys_unique parents parent_left parent_right key_left
