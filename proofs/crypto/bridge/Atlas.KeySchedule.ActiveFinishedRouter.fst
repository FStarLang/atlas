module Atlas.KeySchedule.ActiveFinishedRouter

open FStar.Real
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Q = SSProve.QueryBound
module F = TLS.OutputFunctionality
module S = Atlas.KeySchedule.ActiveOutputSlots
module Hidden = Atlas.KeySchedule.ActiveHiddenOutput
module I = Atlas.KeySchedule.ActiveFinishedInstall
module Mac = Atlas.KeySchedule.ActiveFinished
module Online = Atlas.KeySchedule.ActiveFinishedOnline
module L = FStar.List.Tot

noeq type request (h:I.handle) =
  | Output : Hidden.request h -> request h
  | Finished : Online.request -> request h

unfold let response (#h:I.handle) (q:request h) = match q with
  | Output o -> F.response o | Finished o -> Online.answer o
type program (h:I.handle) = O.code (request h) (response #h) unit
type handler (h:I.handle) (s:Type0) = q:Hidden.request h -> s -> D.dist (E.result (F.response q & s))

let rec run (#h:I.handle) (#s:Type0) (p:program h) (step:handler h s) (st:s)
  (tag:Mac.word -> Mac.word) (seen:list Mac.word) : Tot real (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> 0.0R
  | O.Flip l r -> (run l step st tag seen +. run r step st tag seen) /. 2.0R
  | O.Choose w l r -> D.weight_value w *. run l step st tag seen +. (1.0R -. D.weight_value w) *. run r step st tag seen
  | O.Call (Finished (Online.Produce m)) k -> run (k (tag m)) step st tag (m::seen)
  | O.Call (Finished (Online.Verify m v)) k ->
    if tag m = v && not (L.mem m seen) then 1.0R else run (k (tag m = v)) step st tag seen
  | O.Call (Output o) k -> D.expect (step o st) (fun z -> match z with
    | E.Win -> 0.0R | E.Normal (v,next) -> run (k v) step next tag seen)

private let rec sample (#a:Type0) (d:D.dist (E.result a)) (k:a -> Online.attacker)
  : Tot Online.attacker (decreases d) =
  match d with | D.Return (E.Normal v) -> k v | D.Abort | D.Return E.Win -> O.Ret ()
  | D.Choice l r -> O.Flip (sample l k) (sample r k)
  | D.Weighted w l r -> O.Choose w (sample l k) (sample r k)

let rec compile (#h:I.handle) (p:program h) (st:S.slots) : Tot Online.attacker (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> O.Ret ()
  | O.Flip l r -> O.Flip (compile l st) (compile r st)
  | O.Choose w l r -> O.Choose w (compile l st) (compile r st)
  | O.Call (Finished o) k -> O.Call o (fun v -> compile (k v) st)
  | O.Call (Output o) k -> sample (Hidden.step h o st) (fun vs -> compile (k (fst vs)) (snd vs))

private let rec samples (#a:Type0) (d:D.dist (E.result a)) (k:a -> Online.attacker)
  (tag:Mac.word -> Mac.word) (seen:list Mac.word) (test:a -> Tot real)
  : Lemma (requires forall v. Online.bit (Online.run (k v) tag seen) == test v)
    (ensures Online.bit (Online.run (sample d k) tag seen) == D.expect d
      (fun v -> match v with | E.Win -> 0.0R | E.Normal x -> test x)) (decreases d) =
  match d with | D.Return (E.Normal _) | D.Abort | D.Return E.Win -> ()
  | D.Choice l r | D.Weighted _ l r -> samples l k tag seen test; samples r k tag seen test

let rec exact (#h:I.handle) (p:program h) (st:S.slots) (tag:Mac.word -> Mac.word) (seen:list Mac.word)
  : Lemma (Online.bit (Online.run (compile p st) tag seen) == run p (Hidden.step h) st tag seen) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> exact l st tag seen; exact r st tag seen
  | O.Call (Finished (Online.Produce m)) k -> exact (k (tag m)) st tag (m::seen)
  | O.Call (Finished (Online.Verify m v)) k -> if not (tag m = v && not (L.mem m seen)) then exact (k (tag m = v)) st tag seen
  | O.Call (Output o) k ->
    let next (vs:F.response o & S.slots) = compile (k (fst vs)) (snd vs) in
    let test (vs:F.response o & S.slots) = run (k (fst vs)) (Hidden.step h) (snd vs) tag seen in
    let law (vs:F.response o & S.slots) : Lemma (Online.bit (Online.run (next vs) tag seen) == test vs) =
      exact (k (fst vs)) (snd vs) tag seen in
    FStar.Classical.forall_intro law;
    assert (compile (O.Call (Output o) k) st == sample (Hidden.step h o st)
      (fun vs -> compile (k (fst vs)) (snd vs))) by (FStar.Tactics.trefl ());
    assert (run (O.Call (Output o) k) (Hidden.step h) st tag seen ==
      D.expect (Hidden.step h o st) (fun v -> match v with | E.Win -> 0.0R | E.Normal (r,s) ->
        run (k r) (Hidden.step h) s tag seen)) by (FStar.Tactics.trefl ());
    samples (Hidden.step h o st) (fun vs -> compile (k (fst vs)) (snd vs)) tag seen test;
    D.expect_ext (Hidden.step h o st) (fun v -> match v with | E.Win -> 0.0R | E.Normal vs -> test vs)
      (fun v -> match v with | E.Win -> 0.0R | E.Normal (r,s) -> run (k r) (Hidden.step h) s tag seen)

private let rec sample_cost (#a:Type0) (d:D.dist (E.result a)) (q:nat)
  (k:(a -> Online.attacker){forall v. Q.bounded (k v) q})
  : Lemma (Q.bounded (sample d k) q) (decreases d) =
  match d with | D.Return (E.Normal _) | D.Abort | D.Return E.Win -> ()
  | D.Choice l r | D.Weighted _ l r -> sample_cost l q k; sample_cost r q k

let rec cost (#h:I.handle) (p:program h) (q:nat) : Tot prop (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> True
  | O.Flip l r | O.Choose _ l r -> cost l q /\ cost r q
  | O.Call (Output _) k -> forall v. cost (k v) q
  | O.Call (Finished _) k -> q > 0 /\ (forall v. cost (k v) (q-1))

let rec bounded (#h:I.handle) (p:program h) (st:S.slots) (q:nat)
  : Lemma (requires cost p q) (ensures Q.bounded (compile p st) q) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> bounded l st q; bounded r st q
  | O.Call (Finished _) k -> FStar.Classical.forall_intro (fun v -> bounded (k v) st (q-1))
  | O.Call (Output o) k ->
    let next (vs:F.response o & S.slots) = compile (k (fst vs)) (snd vs) in
    let law (vs:F.response o & S.slots) : Lemma (Q.bounded (next vs) q) = bounded (k (fst vs)) (snd vs) q in
    FStar.Classical.forall_intro law;
    assert (compile (O.Call (Output o) k) st == sample (Hidden.step h o st)
      (fun vs -> compile (k (fst vs)) (snd vs))) by (FStar.Tactics.trefl ());
    sample_cost (Hidden.step h o st) q (fun vs -> compile (k (fst vs)) (snd vs))

private let value (#h:I.handle) (#s:Type0) (step:handler h s) (o:Hidden.request h)
  (k:F.response o -> program h) (tag:Mac.word -> Mac.word) (seen:list Mac.word)
  (z:E.result (F.response o & s)) = match z with
  | E.Win -> 0.0R | E.Normal (v,next) -> run (k v) step next tag seen

private let output (#h:I.handle) (#s:Type0) (step:handler h s) (st:s) (o:Hidden.request h)
  (k:F.response o -> program h) (tag:Mac.word -> Mac.word) (seen:list Mac.word)
  : Lemma (run (O.Call (Output o) k) step st tag seen == D.expect (step o st) (value step o k tag seen)) =
  assert (run (O.Call (Output o) k) step st tag seen == D.expect (step o st)
    (fun v -> match v with | E.Win -> 0.0R | E.Normal (r,s) -> run (k r) step s tag seen)) by (FStar.Tactics.trefl ());
  D.expect_ext (step o st) (fun v -> match v with | E.Win -> 0.0R | E.Normal (r,s) -> run (k r) step s tag seen)
    (value step o k tag seen)

let rec range (#h:I.handle) (#s:Type0) (p:program h) (step:handler h s) (st:s)
  (tag:Mac.word -> Mac.word) (seen:list Mac.word)
  : Lemma (0.0R <=. run p step st tag seen /\ run p step st tag seen <=. 1.0R) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> range l step st tag seen; range r step st tag seen
  | O.Call (Finished (Online.Produce m)) k -> range (k (tag m)) step st tag (m::seen)
  | O.Call (Finished (Online.Verify m v)) k -> if not (tag m = v && not (L.mem m seen)) then range (k (tag m = v)) step st tag seen
  | O.Call (Output o) k ->
    let f = value step o k tag seen in
    let one (v:E.result (F.response o & s)) : Lemma (0.0R <=. f v /\ f v <=. 1.0R) =
      match v with | E.Win -> () | E.Normal (r,s) -> range (k r) step s tag seen in
    FStar.Classical.forall_intro one; D.expect_bounds (step o st) f;
    output step st o k tag seen

private let rec widen (#h:I.handle) (p:program h) (s:F.state) (t:S.slots{S.agrees s t})
  (tag:Mac.word -> Mac.word) (seen:list Mac.word)
  : Lemma (run p F.step s tag seen <=. run p S.step t tag seen) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> widen l s t tag seen; widen r s t tag seen
  | O.Call (Finished (Online.Produce m)) k -> widen (k (tag m)) s t tag (m::seen)
  | O.Call (Finished (Online.Verify m v)) k -> if not (tag m = v && not (L.mem m seen)) then widen (k (tag m = v)) s t tag seen
  | O.Call (Output o) k ->
    let f = value F.step o k tag seen in let g = value S.step o k tag seen in
    let pos (v:E.result (F.response o & S.slots)) : Lemma (0.0R <=. g v) = match v with
      | E.Win -> () | E.Normal (r,st) -> range (k r) S.step st tag seen in
    FStar.Classical.forall_intro pos;
    let law (r:F.response o) (s:F.state) (t:S.slots{S.agrees s t}) : Lemma
      (f (E.Normal (r,s)) <=. g (E.Normal (r,t))) = widen (k r) s t tag seen in
    FStar.Classical.forall_intro (fun r -> FStar.Classical.forall_intro (fun s -> FStar.Classical.forall_intro (law r s)));
    S.single o s t f g;
    output F.step s o k tag seen; output S.step t o k tag seen

private let rec hide (#h:I.handle) (p:program h) (s:S.slots) (t:S.slots{Hidden.related h s t})
  (tag:Mac.word -> Mac.word) (seen:list Mac.word)
  : Lemma (run p S.step s tag seen == run p (Hidden.step h) t tag seen) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> hide l s t tag seen; hide r s t tag seen
  | O.Call (Finished (Online.Produce m)) k -> hide (k (tag m)) s t tag (m::seen)
  | O.Call (Finished (Online.Verify m v)) k -> if not (tag m = v && not (L.mem m seen)) then hide (k (tag m = v)) s t tag seen
  | O.Call (Output o) k ->
    let f = value S.step o k tag seen in let g = value (Hidden.step h) o k tag seen in
    let law (r:F.response o) (s:S.slots) (t:S.slots{Hidden.related h s t}) : Lemma
      (f (E.Normal (r,s)) == g (E.Normal (r,t))) = hide (k r) s t tag seen in
    FStar.Classical.forall_intro (fun r -> FStar.Classical.forall_intro (fun s -> FStar.Classical.forall_intro (law r s)));
    Hidden.single h o s t f g;
    output S.step s o k tag seen; output (Hidden.step h) t o k tag seen

let routed (#h:I.handle) (p:program h) (s:F.state) (slots:S.slots{S.agrees s slots})
  (shadow:S.slots{Hidden.related h slots shadow}) (tag:Mac.word -> Mac.word) (seen:list Mac.word)
  : Lemma (run p F.step s tag seen <=. Online.bit (Online.run (compile p shadow) tag seen)) =
  widen p s slots tag seen;
  hide p slots shadow tag seen;
  exact p shadow tag seen
