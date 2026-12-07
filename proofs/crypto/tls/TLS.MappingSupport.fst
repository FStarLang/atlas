module TLS.MappingSupport

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Map = TLS.Mapping
module J = TLS.MappingCorrespondence
module S = TLS.StateInvariant
module P = TLS.Provenance
module MS = TLS.MappingSimulation
module MI = TLS.MappingInvariant
module MR = TLS.MappingRegistration
module DH = TLS.MappingDH
module EV = TLS.MappingEvaluation
module MD = TLS.MappingDerived
module DS = TLS.MappingDerivedStore
module ME = TLS.MappingExtract
module MX = TLS.MappingExpand
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare
module Support = SSProve.Support

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let register_commit (h:Log.named_handle PSK) (honest:bool) (value:secret)
  (m:Map.table) (original canonical:B.state) (left right:B.state -> prop)
  : Lemma
      (requires D.supported (MR.commit_left h honest value original) (Hoare.outcome (fun _ s -> left s)) /\
        D.supported (MR.commit_right h honest value m canonical) (Hoare.outcome (fun _ s -> right (snd s))))
      (ensures D.supported (MR.commit_joint h honest value m original canonical) (MI.states left right))
  = match Log.unq Log.A Log.NoMap h honest value (original.stores PSK).log,
          Log.unq Log.A Log.Once h honest value (canonical.stores PSK).log with
    | Log.Logged _ _,Log.Logged _ _ -> ()
    | _ -> ()

let register_sampled (h:Log.named_handle PSK) (honest:bool) (value:secret)
  (m:Map.table) (original canonical:B.state) (left right:B.state -> prop)
  : Lemma
      (requires D.supported (MR.sampled_base Log.NoMap h honest value original) (Hoare.outcome (fun _ s -> left s)) /\
        D.supported (MR.sampled_right h honest value m canonical) (Hoare.outcome (fun _ s -> right (snd s))))
      (ensures D.supported (MR.sampled_joint h honest value m original canonical) (MI.states left right))
  = assert (MR.sampled_base Log.NoMap h honest value original ==
      (if honest then D.bind (uniform (FStar.List.Tot.length value))
        (fun fresh -> MR.commit_left h honest fresh original)
       else MR.commit_left h honest value original)) by (FStar.Tactics.trefl ());
    if honest then (
      let per_key (fresh:secret{
          D.supported (MR.commit_left h honest fresh original) (Hoare.outcome (fun _ s -> left s)) /\
          D.supported (MR.commit_right h honest fresh m canonical) (Hoare.outcome (fun _ s -> right (snd s)))}) : Lemma
        (D.supported (MR.commit_joint h honest fresh m original canonical) (MI.states left right))
        = register_commit h honest fresh m original canonical left right in
      FStar.Classical.forall_intro per_key;
      Support.shared (uniform (FStar.List.Tot.length value))
        (fun fresh -> MR.commit_left h honest fresh original)
        (fun fresh -> MR.commit_right h honest fresh m canonical)
        (fun fresh -> MR.commit_joint h honest fresh m original canonical)
        (Hoare.outcome (fun _ s -> left s)) (Hoare.outcome (fun _ s -> right (snd s)));
      D.supported_mono
        (D.bind (uniform (FStar.List.Tot.length value)) (fun fresh -> MR.commit_joint h honest fresh m original canonical))
        (fun pair -> Hoare.outcome (fun _ s -> left s) (fst pair) /\
          Hoare.outcome (fun _ s -> right (snd s)) (snd pair))
        (MI.states left right)
    ) else register_commit h honest value m original canonical left right

let register (p:C.primitives) (dh:Core.dh) (original_limit canonical_limit index id:nat)
  (a:hash_algorithm) (honest:bool) (value:secret) (m:Map.table) (original canonical:B.state)
  (left right:B.state -> prop)
  : Lemma
      (requires J.relation m original canonical /\ S.invariant index original /\
        D.supported (MS.core_step p Core.real_policy dh original_limit (Core.Register id a honest value) original)
          (Hoare.outcome (fun _ s -> left s)) /\
        D.supported (MS.core_step p Map.canonical_policy dh canonical_limit (Core.Register id a honest value) canonical)
          (Hoare.outcome (fun _ s -> right s)))
      (ensures D.supported (MR.joint id a honest value m original canonical) (MI.states left right))
  = let h = H.ApplicationPSK id a in
    if K.acceptable h {K.algorithm=Some a; K.value=value} then (
      S.store index original PSK;
      J.original_query m original canonical index h;
      J.translate_root m h;
      J.root_freshness m original canonical h;
      match m h with
      | Some target ->
        assert (Log.query h (canonical.stores PSK).log == Some target);
        MR.cached_core p Core.real_policy dh original_limit id a honest value original h;
        MR.cached_core p Map.canonical_policy dh canonical_limit id a honest value canonical target
      | None ->
        MR.fresh_core p Core.real_policy dh original_limit id a honest value original;
        MR.fresh_core p Map.canonical_policy dh canonical_limit id a honest value canonical;
        MI.remember m h (MR.sampled_base Log.Once h honest value canonical) right;
        MR.sampled_remember h honest value m canonical;
        register_sampled h honest value m original canonical left right
    )

let combine (p:C.primitives) (dh:Core.dh) (original_limit canonical_limit index x y:nat)
  (m:Map.table) (original canonical:B.state) (left right:B.state -> prop)
  : Lemma
      (requires J.relation m original canonical /\ S.invariant index original /\
        D.supported (MS.core_step p Core.real_policy dh original_limit (Core.Combine x y) original)
          (Hoare.outcome (fun _ s -> left s)) /\
        D.supported (MS.core_step p Map.canonical_policy dh canonical_limit (Core.Combine x y) canonical)
          (Hoare.outcome (fun _ s -> right s)))
      (ensures D.supported (DH.joint dh x y m original canonical) (MI.states left right))
  = DH.core_result p Core.real_policy dh original_limit x y original;
    DH.core_result p Map.canonical_policy dh canonical_limit x y canonical;
    if dh.group x = dh.group y then (
      match original.exponents x with
      | None -> ()
      | Some e ->
        let h = H.dh_handle x y in
        let honest = Some? (original.exponents y) && dh.trusted (dh.group x) in
        let value = dh.shared e y in
        DH.dh_root h;
        S.store index original DH;
        J.original_query m original canonical index h;
        J.translate_root m h;
        J.root_freshness m original canonical h;
        match m h with
        | Some target ->
          assert (Log.query h (canonical.stores DH).log == Some target);
          DH.cached_set p Core.real_policy h honest value original h;
          DH.cached_set p Map.canonical_policy h honest value canonical target
        | None ->
          DH.fresh_set p Core.real_policy h honest value original;
          DH.fresh_set p Map.canonical_policy h honest value canonical;
          match Log.unq Log.Z Log.NoMap h honest value (original.stores DH).log,
                Log.unq Log.Z Log.Unlimited h honest value (canonical.stores DH).log with
          | Log.Logged _ _,Log.Logged _ _ -> ()
          | _ -> ()
    )

let derived (p:C.primitives) (source translated:H.handle) (m:Map.table) (original canonical:B.state)
  (left right:B.state -> prop)
  : Lemma
      (requires J.relation m original canonical /\ J.translate m source == Some translated /\
        D.supported (EV.result p Core.real_policy original source) (Hoare.outcome (fun _ s -> left s)) /\
        D.supported (EV.result p Map.canonical_policy canonical translated) (Hoare.outcome (fun _ s -> right s)))
      (ensures D.supported (MD.joint p source translated m original canonical) (MI.states left right))
  = J.expected p m original canonical source;
    match P.expected p original source with
    | None -> ()
    | Some key ->
      MI.remember m source (EV.result p Map.canonical_policy canonical translated) right;
      let original' = EV.after p original source in
      let canonical' = EV.after p canonical translated in
      Support.product (DS.set p Core.real_policy source key original')
        (D.bind (DS.set p Map.canonical_policy translated key canonical') (MS.remember_result m source))
        (Hoare.outcome (fun _ s -> left s)) (Hoare.outcome (fun _ s -> right (snd s)));
      D.supported_mono (DS.joint p source translated key m original' canonical')
        (fun pair -> Hoare.outcome (fun _ s -> left s) (fst pair) /\
          Hoare.outcome (fun _ s -> right (snd s)) (snd pair))
        (MI.states left right)

let extract_translation (n:name) (left right:H.handle) (h:H.handle{h == H.Extract n left right})
  (m:Map.table) (left':H.handle{H.name_of left' == H.name_of left})
  (right':H.handle{H.name_of right' == H.name_of right})
  : Lemma
      (requires m left == Some left' /\ m right == Some right')
      (ensures J.translate m h == Some (H.Extract n left' right'))
  = ()

let extract (p:C.primitives) (dh:Core.dh) (original_limit canonical_limit index:nat) (n:name)
  (left right:H.handle) (m:Map.table) (original canonical:B.state)
  : Lemma
      (requires MI.invariant p index original (m,canonical) /\ index+1 <= canonical_limit)
      (ensures D.supported (ME.joint p original_limit n left right m original canonical)
        (MI.states (S.invariant (index+1)) (MI.canonical p (index+1))))
  = let h = H.Extract n left right in
    if H.valid h && H.level h <= original_limit then (
      J.shape m h;
      J.bounded m index canonical h;
      match m left,m right with
      | Some left',Some right' ->
        let translated = H.Extract n left' right' in
        extract_translation n left right h m left' right';
        assert (H.valid translated /\ H.level translated <= index+1);
        assert (ME.joint p original_limit n left right m original canonical ==
          MD.joint p h translated m original canonical);
        MI.core_shape p Core.real_policy dh original_limit index (Core.Extract n left right) original;
        MI.core_canonical p dh canonical_limit index (Core.Extract n left' right') canonical;
        ME.core p Core.real_policy dh original_limit n left right h original;
        ME.core p Map.canonical_policy dh canonical_limit n left' right' translated canonical;
        derived p h translated m original canonical (S.invariant (index+1)) (MI.canonical p (index+1))
      | _ -> ()
    )

let expand (p:C.primitives) (dh:Core.dh) (original_limit canonical_limit index:nat) (n:name)
  (parent:H.handle) (resuming:bool) (args:bytes) (m:Map.table) (original canonical:B.state)
  : Lemma
      (requires MI.invariant p index original (m,canonical) /\ index+1 <= canonical_limit)
      (ensures D.supported (MX.joint p original_limit n parent resuming args m original canonical)
        (MI.states (S.invariant (index+1)) (MI.canonical p (index+1))))
  = match Core.label n resuming with
    | None -> ()
    | Some label ->
      let h = H.Expand n label parent args in
      if H.valid h && H.level h <= original_limit then (
        J.shape m h;
        J.bounded m index canonical h;
        match m parent with
        | None -> ()
        | Some parent' ->
          let translated = H.Expand n label parent' args in
          assert (J.translate m h == Some translated);
          assert (H.valid translated /\ H.level translated <= index+1);
          assert (MX.joint p original_limit n parent resuming args m original canonical ==
            MD.joint p h translated m original canonical);
          MI.core_shape p Core.real_policy dh original_limit index (Core.Expand n parent resuming args) original;
          MI.core_canonical p dh canonical_limit index (Core.Expand n parent' resuming args) canonical;
          MX.core p Core.real_policy dh original_limit n parent resuming label args h original;
          MX.core p Map.canonical_policy dh canonical_limit n parent' resuming label args translated canonical;
          derived p h translated m original canonical (S.invariant (index+1)) (MI.canonical p (index+1))
      )

#push-options "--fuel 1 --ifuel 0"
let get (p:C.primitives) (index:nat) (h:H.output_handle) (m:Map.table) (original canonical:B.state)
  : Lemma
      (requires MI.invariant p index original (m,canonical))
      (ensures D.supported (MS.get_joint m original canonical h)
        (MI.states (S.invariant (index+1)) (MI.canonical p (index+1))))
  = S.monotone index (index+1) original;
    S.monotone index (index+1) canonical;
    match (original.stores (H.name_of h)).keys h with | None | Some _ -> ()
#pop-options

let generate (p:C.primitives) (dh:Core.dh) (index group:nat) (m:Map.table) (original canonical:B.state)
  : Lemma
      (requires MI.invariant p index original (m,canonical))
      (ensures D.supported (MS.generate_joint dh group m original canonical)
        (MI.states (S.invariant (index+1)) (MI.canonical p (index+1))))
  = let post = MI.states (S.invariant (index+1)) (MI.canonical p (index+1)) in
    let per_exponent (exponent:nat) : Lemma
      (D.supported (MS.generate_pair dh group exponent m original canonical) post)
      = let share = dh.public_share group exponent in
        if dh.origin share = group then (
          S.same_stores index original (J.write_exponent original share exponent);
          MI.same_stores p index canonical (J.write_exponent canonical share exponent);
          S.monotone index (index+1) (J.write_exponent original share exponent);
          S.monotone index (index+1) (J.write_exponent canonical share exponent)
        ) in
    FStar.Classical.forall_intro per_exponent;
    D.supported_all (dh.sample_exponent group)
      (fun exponent -> D.supported (MS.generate_pair dh group exponent m original canonical) post);
    D.supported_bind (dh.sample_exponent group) (fun exponent -> MS.generate_pair dh group exponent m original canonical) post
