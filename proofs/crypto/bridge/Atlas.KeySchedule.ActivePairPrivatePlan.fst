module Atlas.KeySchedule.ActivePairPrivatePlan

open TLS.Types
module S = Atlas.KeySchedule.ActivePairPrivateSetup
module EHS = Atlas.KeySchedule.ActivePairPrivateExtract
module Cmd = Atlas.KeySchedule.ActivePairPrivateCommands
module Plan = Atlas.KeySchedule.Plan
module B = TLS.Components
module C = TLS.Crypto
module K = TLS.Store
module H = TLS.Handles
module Core = TLS.Core
module GE = TLS.GuardedEvaluation
module ME = TLS.MappingEvaluation
module P = TLS.Provenance
module E = SSProve.Stopped
module Ho = SSProve.Hoare
module D = SSProve.Distribution

#set-options "--z3rlimit 10"

let tag (s:B.state) (h:H.handle) (b:bool) =
  exists v. (s.stores (H.name_of h)).keys h == Some {K.value=v;honest=b}

let inputs (pr:C.primitives) (op:Plan.legal_operation) (s:B.state) (b:bool) : prop =
  let h = Plan.address op in
  s.stores (H.name_of h) == K.empty (H.name_of h) /\
  (match op with | Plan.ExtractNode HS _ right -> b /\ tag s right true
   | _ -> exists (k:K.stored). P.expected pr s h == Some k /\ k.honest == b)

let draws (pr:C.primitives) (dh:Core.dh) (limit:nat) (op:Plan.legal_operation) (s:B.state) :
  D.dist (E.result (H.handle & B.state)) =
  match op with | Plan.ExtractNode n x y -> Cmd.core pr dh limit (Core.Extract n x y) s
  | Plan.ExpandNode n p t -> Cmd.core pr dh limit (Core.Expand n p false t) s

let stored (s:B.state) (op:Plan.legal_operation) (b:bool) =
  let h = Plan.address op in S.saved s (H.name_of h) h b

private let guarded (pr:C.primitives) (policy:B.policy) (s:B.state) (h:H.handle)
  (k:K.stored{P.expected pr s h == Some k}) :
  Lemma (requires s.stores (H.name_of h) == K.empty (H.name_of h))
    (ensures D.supported (GE.result pr policy s h) (Ho.outcome (S.saved s (H.name_of h) h k.honest))) =
  if not (GE.blocked pr policy s h) then (
    ME.frame pr s h;
    let t = ME.after pr s h in let n = H.name_of h in let l = Some (H.level h) in
    let v:K.tagged = {algorithm=H.algorithm h;value=k.value} in
    assert (GE.result pr policy s h == ME.result pr policy s h);
    assert (ME.result pr policy s h == TLS.MappingDerivedStore.set pr policy h k t);
    assert (TLS.MappingDerivedStore.set pr policy h k t == B.step pr policy (B.Set n l h k.honest v) t);
    S.save pr policy n l h k.honest v t;
    D.supported_mono (B.step pr policy (B.Set n l h k.honest v) t)
      (Ho.outcome (S.saved t n h k.honest)) (Ho.outcome (S.saved s (H.name_of h) h k.honest)))

let canonical (pr:C.primitives) (dh:Core.dh) (limit:nat) (op:Plan.legal_operation) (s:B.state) (b:bool) :
  Lemma (requires inputs pr op s b)
    (ensures D.supported (draws pr dh limit op s) (Ho.outcome (stored s op b))) =
  let h = Plan.address op in let policy = TLS.EndpointPolicies.endpoint limit in
  match op with
  | Plan.ExtractNode n x y ->
    if n = HS then (
      match (s.stores (H.name_of y)).keys y with | None -> () | Some v ->
        EHS.run pr dh limit x y h s v;
        assert (draws pr dh limit op s == EHS.draws pr dh limit x y s);
        D.supported_mono (draws pr dh limit op s) (Ho.outcome (S.saved s HS h true)) (Ho.outcome (stored s op b)))
    else (
      Core.extract_randomization true false limit n x y;
      GE.extract_body pr policy n SHA256 x y h s;
      assert (Core.implementation dh true limit (Core.Extract n x y) == Core.extract_body false n SHA256 h x y);
      assert (draws pr dh limit op s == GE.result pr policy s h);
      match P.expected pr s h with | None -> () | Some k -> guarded pr policy s h k;
        D.supported_mono (draws pr dh limit op s) (Ho.outcome (S.saved s (H.name_of h) h k.honest)) (Ho.outcome (stored s op b)))
  | Plan.ExpandNode n p args ->
    let label = Atlas.KeySchedule.Encoding.from_bytes (Atlas.KeySchedule.Constants.label n) in
    Atlas.KeySchedule.Constants.labels n;
    GE.expand_body pr policy n SHA256 p label args h s;
    assert (Core.implementation dh true limit (Core.Expand n p false args) == Core.expand_body n SHA256 h p label args);
    assert (draws pr dh limit op s == GE.result pr policy s h);
    match P.expected pr s h with | None -> () | Some k -> guarded pr policy s h k;
      D.supported_mono (draws pr dh limit op s) (Ho.outcome (S.saved s (H.name_of h) h k.honest)) (Ho.outcome (stored s op b))
