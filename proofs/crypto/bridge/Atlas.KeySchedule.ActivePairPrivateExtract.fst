module Atlas.KeySchedule.ActivePairPrivateExtract

open TLS.Types
module S = Atlas.KeySchedule.ActivePairPrivateSetup
module R = Atlas.KeySchedule.ActivePairPrivateReduction
module B = TLS.Components
module Core = TLS.Core
module C = TLS.Crypto
module K = TLS.Store
module H = TLS.Handles
module Sim = TLS.OutputSimulator
module E = SSProve.Stopped
module D = SSProve.Distribution
module O = SSProve.Oracle
module Ho = SSProve.Hoare
module ME = TLS.MappingEvaluation
module GE = TLS.GuardedEvaluation
module F = TLS.OutputFunctionality

#set-options "--z3rlimit 10"

type secret = TLS.Secrets.secret
type answer = K.tagged & bool
type code = O.code B.request B.response H.handle

let write (a:hash_algorithm) (h:H.handle) (honest:bool) (key:secret) : code =
  O.invoke (B.Set HS (Some (H.level h)) h honest {K.algorithm=Some a;value=key})
let sample (a:hash_algorithm) (h:H.handle) (u v:answer) (computed:secret) : code =
  O.bind (O.sample (if snd v then TLS.Secrets.uniform (TLS.Secrets.width a) else D.Return computed))
    (write a h (snd u || snd v))
let evaluate (a:hash_algorithm) (h:H.handle) (u v:answer) : code =
  O.Call (B.Eval (C.ExtractInput a (fst u).value (fst v).value)) (sample a h u v)
let second (a:hash_algorithm) (h right:H.handle) (u:answer) : code =
  O.Call (B.Get (H.name_of right) right) (evaluate a h u)

private let sample_wp (a:hash_algorithm) (h:H.handle{H.name_of h == HS}) (pr:C.primitives) (policy:B.policy)
  (s:B.state{s.stores HS == K.empty HS}) (u v:answer) (computed:secret) :
  Lemma (Ho.wp (sample a h u v computed) (B.step pr policy) (S.saved s HS h (snd u || snd v)) s) =
  let d = if snd v then TLS.Secrets.uniform (TLS.Secrets.width a) else D.Return computed in
  let step = B.step pr policy in let post = S.saved s HS h (snd u || snd v) in
  let law (key:secret) (t:B.state{t == s}) :
    Lemma (Ho.wp (write a h (snd u || snd v) key) step post t) =
    let value:K.tagged = {algorithm=Some a;value=key} in
    S.save pr policy HS (Some (H.level h)) h (snd u || snd v) value t;
    Ho.invoke (B.Set HS (Some (H.level h)) h (snd u || snd v) value) (B.step pr policy)
      (S.saved t HS h (snd u || snd v)) t in
  D.supported_all d (fun _ -> s == s); Ho.sample d step (fun _ t -> t == s) s;
  Ho.bind_rule (O.sample d) (write a h (snd u || snd v)) step (fun _ t -> t == s) post law s

let run (pr:C.primitives) (dh:Core.dh) (limit:nat) (left right:H.handle)
  (h:H.handle{h == H.Extract HS left right /\ H.algorithm h == Some SHA256 /\ H.level h <= limit})
  (s:B.state{s.stores HS == K.empty HS}) (v:K.stored{v.honest /\ (s.stores (H.name_of right)).keys right == Some v}) :
  Lemma (let q = Core.Extract HS left right in let policy = TLS.EndpointPolicies.endpoint limit in
    D.supported (E.run (Core.implementation dh true limit q) (B.step pr policy) s) (Ho.outcome (S.saved s HS h true))) =
  let q = Core.Extract HS left right in let policy = TLS.EndpointPolicies.endpoint limit in let step = B.step pr policy in
  let body = Core.extract_body true HS SHA256 h left right in
  assert (Core.implementation dh true limit q == body);
  assert (Core.extract_body true HS SHA256 h left right ==
    O.Call (B.Get (H.name_of left) left) (second SHA256 h right)) by (FStar.Tactics.trefl ());
  ME.run_get pr policy s left (second SHA256 h right);
  match (s.stores (H.name_of left)).keys left with | None -> () | Some k ->
    let u:answer = {K.algorithm=H.algorithm left;value=k.value},k.honest in
    let w:answer = {K.algorithm=H.algorithm right;value=v.value},true in
    ME.run_get pr policy s right (evaluate SHA256 h u);
    let x = C.ExtractInput SHA256 k.value v.value in
    GE.run_eval pr policy s x (sample SHA256 h u w);
    if not (GE.rejects pr policy s x) then (
      let t = ME.eval_state pr x s in let computed = C.evaluate pr x in
      sample_wp SHA256 h pr policy t u w computed;
      Ho.sound (sample SHA256 h u w computed) step (S.saved t HS h true) t;
      D.supported_mono (E.run (sample SHA256 h u w computed) step t)
        (Ho.outcome (S.saved t HS h true)) (Ho.outcome (S.saved s HS h true)))

let draws (pr:C.primitives) (dh:Core.dh) (limit:nat) (left right:H.handle) (s:B.state) :
  D.dist (E.result (H.handle & B.state)) = E.run (Core.implementation dh true limit (Core.Extract HS left right))
    (B.step pr (TLS.EndpointPolicies.endpoint limit)) s

let canonical (pr:C.primitives) (dh:Core.dh) (limit:nat) (orig:Core.request) (left right:H.handle)
  (h:H.handle{h == H.Extract HS left right /\ H.algorithm h == Some SHA256 /\ H.level h <= limit})
  (s:B.state{s.stores HS == K.empty HS}) (v:K.stored{v.honest /\ (s.stores (H.name_of right)).keys right == Some v}) :
  Lemma (Sim.canonical pr dh limit orig (Core.Extract HS left right) s == O.sample (draws pr dh limit left right s) /\
    D.supported (draws pr dh limit left right s) (Ho.outcome (S.saved s HS h true))) =
  let q = Core.Extract HS left right in
  TLS.CoreWrites.parents_private h;
  TLS.PrimitiveAccess.extract_body_access_generic TLS.OutputPrivateSimulation.allowed true HS SHA256 h left right;
  R.canonical pr dh limit q orig s; run pr dh limit left right h s v
