module Atlas.KeySchedule.ActiveAppExposureGrowth

// Per-turn growth of the protected-share exposure. A Core call adds at most
// 16 shares to the DH log; a native step appends exactly one tick.

open FStar.Real
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module Core = TLS.Core
module Check = TLS.Check
module Plan = Atlas.KeySchedule.Plan
module Prior = Atlas.KeySchedule.ActiveSharedPreplay
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Q = SSProve.QueryBound
module L = FStar.List.Tot
open TLS.Types
open TLS.Secrets

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

let rec remove_shares (h:H.raw) (es:list (Log.entry DH)) :
  Lemma (ensures L.length (Prior.shares (Log.remove h es)) <= L.length (Prior.shares es)) (decreases es) =
  match es with | [] -> () | _::rest -> remove_shares h rest

let put_shares (e:Log.entry DH) (l:Log.log DH) :
  Lemma (L.length (Prior.shares (Log.put e l).entries) <= L.length (Prior.shares l.entries) + 2) =
  remove_shares e.source l.entries

let unq_shares (p:Log.pattern) (m:Log.mapping) (h:H.handle{H.name_of h == DH}) (honest:bool) (key:secret) (l:Log.log DH) :
  Lemma (match Log.unq p m h honest key l with
    | Log.Logged _ l' -> L.length (Prior.shares l'.entries) <= L.length (Prior.shares l.entries) + 2
    | _ -> True) =
  match Log.find_mapping m (H.level h) honest key (L.mem key l.mapped) l.entries with
  | Some old -> put_shares ({Log.source=h; Log.target=old.target; Log.honest=honest; Log.value=key}) l
  | None -> put_shares ({Log.source=h; Log.target=h; Log.honest=honest; Log.value=key}) l

let mu (s:B.state) : nat = L.length (Prior.prior s)

let grown (#a #st:Type0) (mu:st -> nat) (s:st) (c:nat) (r:E.result (a & st)) : prop =
  match r with | E.Win -> True | E.Normal (_,s') -> mu s' <= mu s + c

let store_mu (st:K.state DH) : nat = L.length (Prior.shares st.log.entries)

let commit_dh (p:Log.pattern) (m:Log.mapping) (h:Log.named_handle DH) (honest:bool) (k:secret) (st:K.state DH) :
  Lemma (D.supported (K.commit p m h honest k st) (grown store_mu st 2)) =
  unq_shares p m h honest k st.log

let set_dh (ideal:bool) (p:Log.pattern) (m:Log.mapping) (level:option nat) (h:H.handle) (honest:bool)
  (k:K.tagged) (st:K.state DH) :
  Lemma (D.supported (K.set ideal p m level h honest k st) (grown store_mu st 2)) =
  if H.name_of h <> DH || not (K.acceptable h k) ||
     (match level with | None -> false | Some l -> H.level h <> l) then ()
  else match Log.query h st.log with
    | Some _ -> ()
    | None ->
      if ideal && honest then (
        let each (fresh:secret) : Lemma (D.supported (K.commit p m h honest fresh st) (grown store_mu st 2)) =
          commit_dh p m h honest fresh st in
        FStar.Classical.forall_intro each;
        D.supported_all (TLS.Secrets.uniform (L.length k.value)) (fun fresh -> D.supported (K.commit p m h honest fresh st) (grown store_mu st 2));
        D.supported_bind (TLS.Secrets.uniform (L.length k.value)) (fun fresh -> K.commit p m h honest fresh st) (grown store_mu st 2);
        K.set_fresh ideal p m level h honest k st)
      else (commit_dh p m h honest k.value st;
        assert (K.set ideal p m level h honest k st == K.commit p m h honest k.value st) by
          (FStar.Tactics.norm [delta_only [`%K.set]; iota; zeta]; FStar.Tactics.smt ()))

let step_growth (p:TLS.Crypto.primitives) (policy:B.policy) (q:B.request) (s:B.state) :
  Lemma (D.supported (B.step p policy q s) (grown mu s 2)) =
  match q with
  | B.Get n h -> D.supported_all (K.get h (s.stores n)) (fun v -> grown mu s 2 (E.Normal (v,s)));
    D.supported_map (K.get h (s.stores n)) (fun v -> E.Normal (v,s)) (grown mu s 2)
  | B.Set n level h honest key ->
    let d = K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n) level h honest key (s.stores n) in
    if n = DH then (
      set_dh (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n) level h honest key (s.stores DH);
      D.supported_mono d (grown store_mu (s.stores DH) 2) (fun o -> grown mu s 2 (B.lift_store s n o)))
    else D.supported_all d (fun o -> grown mu s 2 (B.lift_store s n o));
    D.supported_map d (B.lift_store s n) (grown mu s 2);
    assert (B.step p policy (B.Set n level h honest key) s == D.map (B.lift_store s n)
      (K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n) level h honest key (s.stores n))) by
      (FStar.Tactics.norm [delta_only [`%B.step]; iota; zeta]; FStar.Tactics.trefl ())
  | B.Unique n h honest key ->
    if n = DH then unq_shares (policy.pattern n) (policy.mapping n) h honest key (s.stores DH).log
  | _ -> ()

// Bounded programs grow any per-call-bounded measure linearly.
let rec run_growth (#q #a #st:Type0) (#r:q -> Type0) (mu:st -> nat) (c:nat) (step:E.handler q r st)
  (hyp:(x:q -> s:st -> Lemma (D.supported (step x s) (grown mu s c))))
  (p:O.code q r a) (n:nat) (s:st) :
  Lemma (requires Q.bounded p n) (ensures D.supported (E.run p step s) (grown mu s (n * c))) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> run_growth mu c step hyp l n s; run_growth mu c step hyp r n s
  | O.Call x k ->
    [@@FStar.Attributes.inline_let_vc] let d = step x s in
    [@@FStar.Attributes.inline_let_vc] let cont (ys:(r x & st)) = E.run (k (fst ys)) step (snd ys) in
    let each (o:E.result (r x & st)) : Lemma (requires grown mu s c o)
        (ensures D.supported (E.finish cont o) (grown mu s (n * c))) =
      match o with | E.Win -> () | E.Normal (v,s1) ->
        run_growth mu c step hyp (k v) (n-1) s1;
        D.supported_mono (cont (v,s1)) (grown mu s1 ((n-1) * c)) (grown mu s (n * c)) in
    hyp x s; FStar.Classical.forall_intro (FStar.Classical.move_requires each);
    D.supported_mono d (grown mu s c) (fun o -> D.supported (E.finish cont o) (grown mu s (n * c)));
    D.supported_bind d (E.finish cont) (grown mu s (n * c));
    assert (E.run (O.Call x k) step s == D.bind d (E.finish cont)) by (FStar.Tactics.trefl ())

let rec sample_bounded (#q #a:Type0) (#r:q -> Type0) (d:D.dist a) :
  Lemma (ensures Q.bounded (O.sample #q #r d) 0) (decreases d) =
  match d with | D.Return _ | D.Abort -> () | D.Choice dl dr | D.Weighted _ dl dr -> sample_bounded #q #a #r dl; sample_bounded #q #a #r dr

#push-options "--fuel 6 --ifuel 2 --z3rlimit 40"
let x3 (rand:bool) (n:name) (a:hash_algorithm) (h:H.handle) (stored1 stored2:K.tagged & bool) (computed:secret) :
  O.code B.request B.response H.handle =
  O.bind #B.request #B.response #secret #H.handle
    (O.sample (if rand && snd stored2 then uniform (width a) else D.Return computed))
    (fun key -> O.invoke (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2) {K.algorithm=Some a; K.value=key}))
let x2 (rand:bool) (n:name) (a:hash_algorithm) (h:H.handle) (stored1 stored2:K.tagged & bool) :
  O.code B.request B.response H.handle =
  O.Call (B.Eval (TLS.Crypto.ExtractInput a (fst stored1).value (fst stored2).value)) (x3 rand n a h stored1 stored2)
let x1 (rand:bool) (n:name) (a:hash_algorithm) (h right:H.handle) (stored1:K.tagged & bool) :
  O.code B.request B.response H.handle =
  O.Call (B.Get (H.name_of right) right) (x2 rand n a h stored1)

let extract_bounded (rand:bool) (n:name) (a:hash_algorithm) (h left right:H.handle) :
  Lemma (Q.bounded (Core.extract_body_with_randomization rand n a h left right) 4) =
  let tail (stored1 stored2:K.tagged & bool) (computed:secret) : Lemma (Q.bounded (x3 rand n a h stored1 stored2 computed) 1) =
    sample_bounded #B.request #secret #B.response (if rand && snd stored2 then uniform (width a) else D.Return computed);
    Q.bind #B.request #secret #H.handle #B.response (O.sample #B.request #B.response (if rand && snd stored2 then uniform (width a) else D.Return computed))
      (fun (key:secret) -> O.invoke #B.request #B.response (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
        {K.algorithm=Some a; K.value=key})) 0 1 in
  FStar.Classical.forall_intro_3 tail;
  assert (Core.extract_body_with_randomization rand n a h left right == O.Call (B.Get (H.name_of left) left) (x1 rand n a h right))
    by (FStar.Tactics.norm [delta_only [`%Core.extract_body_with_randomization; `%x1; `%x2; `%x3]]; FStar.Tactics.trefl ())

let implementation_bounded (dh:Core.dh) (rnd:bool) (level:nat) (q:Core.request) :
  Lemma (Q.bounded (Core.implementation dh rnd level q) 4) =
  match q with
  | Core.Register _ _ _ _ | Core.GetOutput _ -> ()
  | Core.Combine _ _ -> ()
  | Core.Generate group ->
    sample_bounded #B.request #nat #B.response (dh.sample_exponent group);
    Q.bind #B.request #nat #nat #B.response (O.sample #B.request #B.response (dh.sample_exponent group)) (fun (exponent:nat) ->
      if dh.origin (dh.public_share group exponent) <> group then O.Fail
      else O.Call (B.WriteExponent (dh.public_share group exponent) exponent) (fun _ -> O.Ret (dh.public_share group exponent))) 0 1;
    Q.monotone (Core.generate dh group) 1 4
  | Core.Extract n left right ->
    let h = H.Extract n left right in
    if not (H.valid h) || H.level h > level then () else
    (match H.algorithm h with | None -> () | Some a ->
      extract_bounded (rnd && n = HS) n a h left right)
  | Core.Expand n parent resuming args ->
    (match Core.label n resuming with | None -> () | Some label ->
      let h = H.Expand n label parent args in
      if not (H.valid h) || H.level h > level then () else
      (match H.algorithm h with | None -> () | Some a ->
        let rest (stored:K.tagged & bool) : Lemma (Q.bounded
          (O.bind #B.request #B.response #TLS.Crypto.context #H.handle
            (if n = PSK then O.Ret (TLS.Crypto.Raw args)
             else O.Call (B.Eval (TLS.Crypto.HashInput a args)) (fun digest -> O.Ret (TLS.Crypto.Digest digest)))
            (fun context ->
              O.Call (B.Eval (TLS.Crypto.ExpandInput a (fst stored).value label context)) (fun value ->
                O.invoke (B.Set n (Some (H.level h)) h (snd stored) {K.algorithm=Some a; K.value=value})))) 3) =
          Q.bind #B.request #TLS.Crypto.context #H.handle #B.response
            (if n = PSK then O.Ret (TLS.Crypto.Raw args)
             else O.Call (B.Eval (TLS.Crypto.HashInput a args)) (fun digest -> O.Ret (TLS.Crypto.Digest digest)))
            (fun context ->
              O.Call (B.Eval (TLS.Crypto.ExpandInput a (fst stored).value label context)) (fun value ->
                O.invoke (B.Set n (Some (H.level h)) h (snd stored) {K.algorithm=Some a; K.value=value}))) 1 2 in
        FStar.Classical.forall_intro rest;
        assert (Core.implementation dh rnd level q == Core.expand_body n a h parent label args)))

#pop-options

let front_bounded (parse:Check.transcript) (q:Core.request) : Lemma (Q.bounded (Check.front parse q) 2) =
  match q with
  | Core.Expand n parent resuming args ->
    let c = Check.check parse n parent resuming args in
    assert (Q.bounded c 1) by (FStar.Tactics.norm [delta_only [`%Check.check;`%Check.authenticate;`%Check.check_binder;`%Q.bounded];
      iota; zeta; primops]; FStar.Tactics.smt ());
    Q.bind c (fun _ -> O.invoke #Core.request #Core.response (Core.Expand n parent resuming args)) 1 1
  | _ -> ()

let handler_growth (p:TLS.Crypto.primitives) (dh:Core.dh) (q:Core.request) (s:B.state) :
  Lemma (D.supported (Plan.handler p dh q s) (grown mu s 8)) =
  implementation_bounded dh false 0 q;
  run_growth mu 2 (B.step p Core.real_policy) (step_growth p Core.real_policy) (Core.implementation dh false 0 q) 4 s

let checked_growth (p:TLS.Crypto.primitives) (parse:Check.transcript) (dh:Core.dh) (q:Core.request) (s:B.state) :
  Lemma (D.supported (Plan.checked_handler p parse dh q s) (grown mu s 16)) =
  front_bounded parse q;
  run_growth mu 8 (Plan.handler p dh) (handler_growth p dh) (Check.front parse q) 2 s

// Any program making at most n Core calls adds at most 16n protected shares.
let core_growth (#a:Type0) (p:TLS.Crypto.primitives) (parse:Check.transcript) (dh:Core.dh)
  (prog:O.code Core.request Core.response a) (n:nat) (s:B.state) :
  Lemma (requires Q.bounded prog n) (ensures D.supported (E.run prog (Plan.checked_handler p parse dh) s) (grown mu s (16 * n))) =
  run_growth mu 16 (Plan.checked_handler p parse dh) (checked_growth p parse dh) prog n s

module W = Atlas.KeySchedule.ActiveAppPrefixWalk
module BS = Atlas.KeySchedule.ActiveAppBudgetSum
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module Seed = Atlas.KeySchedule.ActiveSeedTable

let rec seed_shares (ts:list Atlas.KeySchedule.ActiveFinishedCut.tick) :
  Lemma (ensures L.length (Seed.shares ts) <= L.length ts) (decreases ts) =
  match ts with | [] -> () | _::past -> seed_shares past

private let rec zero (#a:Type0) (d:D.dist a) : Lemma (ensures D.expect d (fun _ -> 0.0R) == 0.0R) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> zero l; zero r | _ -> ()

private let null (#a:Type0) (d:D.dist a) (bad:a -> Tot bool) :
  Lemma (requires D.supported d (fun x -> not (bad x))) (ensures D.probability d bad == 0.0R) =
  D.supported_mono d (fun x -> not (bad x)) (fun x -> D.indicator bad x == 0.0R);
  D.expect_supported_ext d (D.indicator bad) (fun _ -> 0.0R); zero d

// The potential: protected DH-log shares plus native chronology length.
let potential (#s #v #z:Type0) (m:W.model s v z) (u:z) : nat = mu (m.W.db u) + L.length (m.W.native u).T.past

let core_score (#v:Type0) (s:B.state) (k:nat) (o:E.result (v & B.state)) : real =
  match o with | E.Win -> 0.0R | E.Normal (_,s') -> if mu s' > mu s + k then 1.0R else 0.0R
let native_score (#s:Type0) (n:nat) (x:T.state s) : real = if L.length x.T.past > n + 1 then 1.0R else 0.0R
let left_score (#s #v #z:Type0) (m:W.model s v z) (n:nat) (x:W.branch m) : real = native_score n (W.native_of m x)
let right_score (#s #v #z:Type0) (m:W.model s v z) (c:B.state) (k:nat) (x:W.branch m) : real = core_score c k (W.core_of m x)

let viol_score (#s #v #z:Type0) (m:W.model s v z) (k:nat) (u:z) (x:W.branch m) : real =
  if BS.violates m (potential m) k u x then 1.0R else 0.0R

let rec nonneg_expect (#a:Type0) (d:D.dist a) (f:a -> Tot real) :
  Lemma (requires forall x. 0.0R <=. f x) (ensures 0.0R <=. D.expect d f) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r -> nonneg_expect l f; nonneg_expect r f
  | D.Weighted w l r -> nonneg_expect l f; nonneg_expect r f

// Marginal-only couplings suffice: each side's bad event has probability
// zero under its own marginal, hence the joint violation does too.
let marginal_growth (#s #v #z:Type0) (m:W.model s v z) (kc:nat) (u:z) (a:N.action)
  (local:(l:(T.state s -> Tot real) -> r:(E.result (v & B.state) -> Tot real) -> Lemma (W.local_law m u a l r))) :
  Lemma (requires D.supported (E.run (m.W.tick (m.W.pc u) a) m.W.step (m.W.db u)) (grown mu (m.W.db u) kc))
    (ensures BS.grows m (potential m) (kc + 1) u a) =
  let st = m.W.native u in let n = L.length st.T.past in let c = m.W.db u in
  let native = T.step m.W.b m.W.k st a in
  D.supported_mono native (fun x -> L.length x.T.past == 1 + L.length st.T.past) (fun x -> native_score n x == 0.0R);
  D.expect_supported_ext native (native_score n) (fun _ -> 0.0R); zero native;
  let core = E.run (m.W.tick (m.W.pc u) a) m.W.step c in
  D.supported_mono core (grown mu c kc) (fun o -> core_score c kc o == 0.0R);
  D.expect_supported_ext core (core_score c kc) (fun _ -> 0.0R); zero core;
  local (native_score n) (core_score c kc);
  assert (W.local_law m u a (native_score n) (core_score c kc) ==>
    (D.expect (m.W.turn u a) (left_score m n) == D.expect (T.step m.W.b m.W.k (m.W.native u) a) (native_score n) /\
     D.expect (m.W.turn u a) (right_score m c kc) == D.expect (E.run (m.W.tick (m.W.pc u) a) m.W.step (m.W.db u)) (core_score c kc)))
    by (FStar.Tactics.norm [delta_only [`%W.local_law; `%left_score; `%right_score]]; FStar.Tactics.smt ());
  let d = m.W.turn u a in
  let upper (x:W.branch m) : Lemma (viol_score m (kc + 1) u x <=. left_score m n x +. right_score m c kc x) =
    match x with | Inr _ -> () | Inl u' -> () in
  FStar.Classical.forall_intro upper;
  D.supported_all d (fun x -> viol_score m (kc + 1) u x <=. left_score m n x +. right_score m c kc x);
  D.expect_mono d (viol_score m (kc + 1) u) (fun x -> left_score m n x +. right_score m c kc x);
  assert (D.expect d (left_score m n) == 0.0R);
  assert (D.expect d (right_score m c kc) == 0.0R);
  D.expect_add d (left_score m n) (right_score m c kc);
  nonneg_expect d (viol_score m (kc + 1) u);
  assert (D.expect (m.W.turn u a) (viol_score m (kc + 1) u) == 0.0R);
  assert (D.expect (m.W.turn u a) (viol_score m (kc + 1) u) == 0.0R ==> BS.grows m (potential m) (kc + 1) u a)
    by (FStar.Tactics.norm [delta_only [`%BS.grows; `%viol_score; `%D.probability; `%D.indicator]]; FStar.Tactics.smt ())

module BW = Atlas.KeySchedule.ActiveAppBackedWalk
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module Back = Atlas.KeySchedule.ActiveAppBackedController

// Exposure growth per scheduler turn on the backed walk: 16 shares per
// Core call of the controller plus one native tick.
let backed (e:C.setup) (dom:BW.domain e) (go:CW.drive e) (norm:Back.normalized e go) (cost:BW.costs e dom)
  (run:BW.turns e dom go cost) (calls:nat)
  (bound:(s:F.state -> a:N.action -> Lemma (Q.bounded (CW.tick e go s a) calls)))
  (z:BW.state e dom) (a:N.action) :
  Lemma (let m = BW.model e dom go norm cost run in BS.grows m (potential m) (16 * calls + 1) z a) =
  [@@FStar.Attributes.inline_let_vc] let m = BW.model e dom go norm cost run in
  bound (F.control e z) a;
  core_growth e.C.pr e.C.parse (Atlas.KeySchedule.DH.completion e.C.dh) (CW.tick e go (F.control e z) a) calls (snd (fst z));
  assert (E.run (m.W.tick (m.W.pc z) a) m.W.step (m.W.db z) ==
    E.run (CW.tick e go (F.control e z) a) (Plan.checked_handler e.C.pr e.C.parse (Atlas.KeySchedule.DH.completion e.C.dh)) (snd (fst z)))
    by (FStar.Tactics.norm [delta_only [`%BW.model; `%C.step; `%Atlas.KeySchedule.ActiveFocusedDH.step]; iota; zeta]; FStar.Tactics.trefl ());
  marginal_growth m (16 * calls) z a (BW.local e dom go norm cost run z a)

// The potential dominates the share exposure the collision charge uses.
let dominates (#e:C.setup) (z:C.joint e) :
  Lemma (Atlas.KeySchedule.ActiveAppTurnCoverage.exposure z <= mu (snd z) + L.length (fst z).T.past) =
  seed_shares (Atlas.KeySchedule.ActiveTraceProjection.trace Atlas.KeySchedule.ActiveBufferedEndpoint.project (fst z).T.past);
  FStar.List.Tot.Properties.map_lemma (Atlas.KeySchedule.ActiveTraceProjection.tick Atlas.KeySchedule.ActiveBufferedEndpoint.project) (fst z).T.past
