module Atlas.KeySchedule.ActiveAppQueryCost

open TLS.Types
module O = SSProve.Oracle
module E = SSProve.Stopped
module Q = SSProve.QueryBound
module CT = SSProve.Context
module D = SSProve.Distribution
module C = TLS.Core
module B = TLS.Components
module K = TLS.Store
module H = TLS.Handles
module S = TLS.OutputSimulator
module F = TLS.OutputFunctionality
module M = TLS.Mapping
module MC = TLS.MappingCost
module P = TLS.Crypto
module Sec = TLS.Secrets
module TF = Atlas.KeySchedule.ActiveTrafficFinished

private let sampled (#q #a:Type0) (#r:q -> Type0) (d:D.dist a) (n:nat) :
  Lemma (Q.bounded (O.sample #q #r d) n) =
  TF.no_calls #q #r d; Q.monotone (O.sample #q #r d) 0 n

private let select (n:name) (a:hash_algorithm) (w:K.tagged & bool) (computed:Sec.secret) =
  if ((true && n = HS) && snd w) then Sec.uniform (Sec.width a) else D.Return computed
private let put (n:name) (a:hash_algorithm) (h:H.handle) (v w:K.tagged & bool) key =
  O.invoke #B.request #B.response (B.Set n (Some (H.level h)) h (snd v || snd w) {K.algorithm=Some a;value=key})
private let issue n a h v w z = O.bind (O.sample (select n a w z)) (put n a h v w)
private let eval n a h (v w:K.tagged & bool) : O.code B.request B.response H.handle =
  O.Call (B.Eval (P.ExtractInput a (fst v).value (fst w).value)) (issue n a h v w)
private let right n a h r v : O.code B.request B.response H.handle =
  O.Call (B.Get (H.name_of r) r) (eval n a h v)

private let extraction (n:name) (a:hash_algorithm) (h l r:H.handle) :
  Lemma (Q.bounded (C.extract_body true n a h l r) 4) =
  assert (C.extract_body true n a h l r == O.Call (B.Get (H.name_of l) l) (right n a h r)) by (FStar.Tactics.trefl ());
  let select = select n a in let put = put n a h in let issue = issue n a h in
  let eval = eval n a h in let right = right n a h r in
  let inner (v w:K.tagged & bool) (computed:Sec.secret) : Lemma (Q.bounded (issue v w computed) 1) =
    sampled #B.request #_ #B.response (select w computed) 0;
    FStar.Classical.forall_intro (fun key -> Q.invoke #B.request #B.response
      (B.Set n (Some (H.level h)) h (snd v || snd w) {K.algorithm=Some a;value=key}));
    Q.bind (O.sample (select w computed)) (put v w) 0 1 in
  let second v w : Lemma (Q.bounded (eval v w) 2) =
    FStar.Classical.forall_intro (inner v w);
    Q.call (B.Eval (P.ExtractInput a (fst v).value (fst w).value)) (issue v w) 1 in
  let first v : Lemma (Q.bounded (right v) 3) =
    FStar.Classical.forall_intro (second v); Q.call (B.Get (H.name_of r) r) (eval v) 2 in
  FStar.Classical.forall_intro first; Q.call (B.Get (H.name_of l) l) right 3

private let expansion (n:name) (a:hash_algorithm) (h parent:H.handle) (label args:bytes) :
  Lemma (Q.bounded (C.expand_body n a h parent label args) 4) =
  let context:O.code B.request B.response P.context = if n = PSK then O.Ret (P.Raw args)
    else O.Call (B.Eval (P.HashInput a args)) (fun digest -> O.Ret (P.Digest digest)) in
  let next (v:K.tagged & bool) (ctx:P.context) : O.code B.request B.response H.handle =
    O.Call (B.Eval (P.ExpandInput a (fst v).value label ctx)) (fun value ->
      O.invoke (B.Set n (Some (H.level h)) h (snd v) {K.algorithm=Some a;value=value})) in
  let one (v:K.tagged & bool) : Lemma (Q.bounded (O.bind context (next v)) 3) =
    let k = next v in
    assert (Q.bounded context 1);
    let tail ctx : Lemma (Q.bounded (k ctx) 2) =
      FStar.Classical.forall_intro (fun value -> Q.invoke #B.request #B.response
        (B.Set n (Some (H.level h)) h (snd v) {K.algorithm=Some a;value=value})) in
    FStar.Classical.forall_intro tail; Q.bind context k 1 2 in
  FStar.Classical.forall_intro one

let core (dh:C.dh) (limit:nat) (q:C.request) :
  Lemma (Q.bounded (C.implementation dh true limit q) 4) =
  match q with
  | C.Extract n l r ->
    let h = H.Extract n l r in
    if H.valid h && H.level h <= limit then
      (match H.algorithm h with | Some a -> extraction n a h l r | None -> ())
  | C.Expand n parent resuming args ->
    (match C.label n resuming with | None -> () | Some label ->
      let h = H.Expand n label parent args in
      if H.valid h && H.level h <= limit then
        (match H.algorithm h with | Some a -> expansion n a h parent label args | None -> ()))
  | C.Generate group ->
    let d = dh.sample_exponent group in
    let k e : O.code B.request B.response nat =
      let share = dh.public_share group e in if dh.origin share <> group then O.Fail
      else O.Call (B.WriteExponent share e) (fun _ -> O.Ret share) in
    sampled #B.request #_ #B.response d 0; Q.bind (O.sample d) k 0 4
  | C.Combine x y -> if dh.group x = dh.group y then ()
  | C.GetOutput _ | C.Register _ _ _ _ -> ()

private let backend (pr:P.primitives) (limit:nat) (original:C.request) (q:B.request) (st:B.state) :
  Lemma (Q.bounded (S.backend pr limit original q st) 1) =
  let d = B.step pr (TLS.EndpointPolicies.endpoint limit) q st in
  sampled #F.simulator_request #_ #F.simulator_response d 1;
  match q as op returns squash (Q.bounded (S.backend pr limit original op st) 1) with
  | B.Set n level h hon key ->
    if TLS.Dependencies.is_output n then
      (match S.source original with | None -> () | Some src ->
        if H.name_of src = n && H.algorithm src = key.algorithm then
          (if hon then () else ()))
  | B.Get n _ | B.QueryLog n _ | B.Unique n _ _ _ -> if TLS.Dependencies.is_output n then ()
  | B.Eval _ | B.ReadExponent _ | B.WriteExponent _ _ -> ()

private let canonical (pr:P.primitives) (dh:C.dh) (limit:nat) (original q:C.request) (st:B.state) :
  Lemma (Q.bounded (S.canonical pr dh limit original q st) 4) =
  core dh limit q; FStar.Classical.forall_intro_2 (backend pr limit original);
  Q.reduce (C.implementation dh true limit q) (S.backend pr limit original) 4 1 st

private let mapped (pr:P.primitives) (dh:C.dh) (l limit:nat) (q:C.request) (st:S.state) :
  Lemma (Q.bounded (S.mapped pr dh l limit q st) 4) =
  let m,b = st in
  match q with
  | C.GetOutput h -> if H.name_of h = BINDER then (match m h with | None | Some _ -> ())
  | _ ->
    MC.implementation l q m; FStar.Classical.forall_intro_2 (canonical pr dh limit q);
    let impl = S.canonical pr dh limit q in let code = M.implementation l q m in
    Q.reduce code impl 1 4 b;
    Q.bind (CT.reduce code impl b) (fun result -> O.Ret (CT.merge result)) 4 0

private let interface (q:F.simulator_request) : Lemma (Q.bounded (F.simulator_interface q) 1) =
  match q with | F.Sample _ | F.Supply _ _ | F.Binder _ -> ()

let request (pr:P.primitives) (dh:C.dh) (l limit:nat) (parse:TLS.Check.transcript) (q:C.request) (st:S.state) :
  Lemma (Q.bounded (F.implementation (S.simulate pr dh l limit parse) q st) 8) =
  match q with | C.GetOutput _ -> () | _ ->
    MC.front parse q; FStar.Classical.forall_intro_2 (mapped pr dh l limit);
    Q.reduce (TLS.Check.front parse q) (S.mapped pr dh l limit) 2 4 st;
    FStar.Classical.forall_intro interface;
    Q.link (S.simulate pr dh l limit parse q st) F.simulator_interface 8 1

let output_budget (fuel:nat) : nat = 8*fuel

let reduce (#a:Type0) (pr:P.primitives) (dh:C.dh) (l limit:nat) (parse:TLS.Check.transcript)
  (code:O.code C.request C.response a) (fuel:nat{Q.bounded code fuel}) (st:S.state) :
  Lemma (Q.bounded (CT.reduce code (F.implementation (S.simulate pr dh l limit parse)) st) (output_budget fuel)) =
  FStar.Classical.forall_intro_2 (request pr dh l limit parse);
  Q.reduce code (F.implementation (S.simulate pr dh l limit parse)) fuel 8 st
