module Atlas.KeySchedule.ActiveAppPrefixWalk

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module R = Atlas.KeySchedule.ActiveAppScheduler
module S = Atlas.KeySchedule.ActiveAppDiverged
module D = SSProve.Distribution
module E = SSProve.Stopped
module DB = TLS.Components
module C = TLS.Core
module Bind = Atlas.KeySchedule.ActiveAppPlanBind

// z is proof state (including any private ledger), v is public controller
// state. Only v is an input to the public drive.
noeq type model (s v z:Type0) = {
  b:N.limits; k:N.kernel s; a:N.strategy; history:v -> N.history; tick:R.drive v;
  step:E.handler C.request C.response DB.state;
  native:z -> T.state s; pc:z -> v; db:z -> DB.state;
  synced:u:z -> Lemma (history (pc u) == (native u).world.public_log);
  inv:v -> DB.state -> prop;
  normal:(pc:v -> act:N.action -> db:DB.state{inv pc db} -> Lemma (let d = E.run (tick pc act) step db in
    D.mass #(E.result (v & DB.state)) d == 1.0R /\ D.supported d (R.live inv)));
  turn:z -> N.action -> D.dist (either z (b:(T.state s & E.result (v & DB.state)){R.live inv (snd b)}))
}

unfold type boundary (s v:Type0) = T.state s & E.result (v & DB.state)
unfold type marked (s v:Type0) = bool & boundary s v
let aligned (#s #v #z:Type0) (m:model s v z) (u:z) : boundary s v =
  m.native u,E.Normal (m.pc u,m.db u)
unfold type branch (#s #v #z:Type0) (m:model s v z) = either z (b:boundary s v{R.live m.inv (snd b)})
let boundary_of (#s #v #z:Type0) (m:model s v z) (out:branch m) =
  match out with | Inl u -> aligned m u | Inr apart -> apart
let native_of (#s #v #z:Type0) (m:model s v z) (out:branch m) = fst (boundary_of m out)
let core_of (#s #v #z:Type0) (m:model s v z) (out:branch m) = snd (boundary_of m out)
let left (#s #v:Type0) (w:marked s v) = fst (snd w)
let right (#s #v:Type0) (w:marked s v) = snd (snd w)

let detached_core (#s #v #z:Type0) (m:model s v z) (fuel:nat) (out:E.result (v & DB.state)) =
  match out with | E.Win -> D.Return E.Win
  | E.Normal (pc,db) -> E.run (R.run m.history m.tick m.a fuel pc) m.step db
let apart (#s #v #z:Type0) (m:model s v z) (fuel:nat) (u:boundary s v) : D.dist (marked s v) =
  D.map (fun b -> true,b) (S.cross #(T.state s) #(E.result (v & DB.state))
    (T.run m.b m.k m.a fuel (fst u)) (detached_core m fuel (snd u)))
let advance (#s #v #z:Type0) (m:model s v z) (fuel:nat) (next:z -> D.dist (marked s v)) (out:branch m) =
  match out with | Inl u -> next u | Inr bad -> apart m fuel bad
let follow (#s #v #z:Type0) (m:model s v z) (fuel:nat) (next:z -> D.dist (marked s v)) (u:z) (choice:option N.action) =
  match choice with | None -> D.Return (false,aligned m u)
  | Some act -> D.bind (m.turn u act) (advance m fuel next)
let rec walk (#s #v #z:Type0) (m:model s v z) (fuel:nat) (u:z) : Tot (D.dist (marked s v)) (decreases fuel) =
  if fuel = 0 then D.Return (false,aligned m u)
  else D.bind (m.a (m.history (m.pc u))) (follow m (fuel-1) (walk m (fuel-1)) u)

private let full (#a:Type0) (d:N.law a) : Lemma (D.mass d == 1.0R) = ()
private let rest_full (#s #v #z:Type0) (m:model s v z) (fuel:nat) (out:E.result (v & DB.state){R.live m.inv out}) :
  Lemma (D.mass #(E.result (v & DB.state)) (detached_core m fuel out) == 1.0R) =
  match out with | E.Win -> () | E.Normal (pc,db) ->
    R.normalized_at m.history m.tick m.a m.step m.inv m.normal fuel pc db

let hit (#s #v:Type0) (w:marked s v) = fst w
private let apart_cost (#s #v #z:Type0) (m:model s v z) (fuel:nat) (u:boundary s v{R.live m.inv (snd u)}) :
  Lemma (D.probability (apart m fuel u) hit == 1.0R) =
  [@@FStar.Attributes.inline_let_vc] let l = T.run m.b m.k m.a fuel (fst u) in
  [@@FStar.Attributes.inline_let_vc] let r = detached_core m fuel (snd u) in
  [@@FStar.Attributes.inline_let_vc] let pair = S.cross #(T.state s) #(E.result (v & DB.state)) l r in
  full #(T.state s) l; rest_full m fuel (snd u);
  S.full_product #(T.state s) #(E.result (v & DB.state)) l r;
  assert (D.mass #(boundary s v) pair == 1.0R);
  assert (apart m fuel u == D.map #(boundary s v) #(marked s v) (fun b -> true,b) pair) by (FStar.Tactics.trefl ());
  D.expect_map_as #(boundary s v) #(marked s v) pair (fun b -> true,b) (D.indicator #(marked s v) (hit #s #v)) (fun _ -> 1.0R)

let at_step (#z #b:Type0) (future:z -> Tot real) (out:either z b) =
  match out with | Inl u -> future u | Inr _ -> 1.0R
let at_choice (#s #v #z:Type0) (m:model s v z) (u:z) (future:z -> Tot real) (choice:option N.action) =
  match choice with | None -> 0.0R | Some act -> D.expect (m.turn u act) (at_step future)
let rec first_hit (#s #v #z:Type0) (m:model s v z) (fuel:nat) (u:z) : Tot real (decreases fuel) =
  if fuel = 0 then 0.0R else D.expect (m.a (m.history (m.pc u))) (at_choice m u (first_hit m (fuel-1)))

let rec cost (#s #v #z:Type0) (m:model s v z) (fuel:nat) (u:z) :
  Lemma (ensures D.probability (walk m fuel u) hit == first_hit m fuel u) (decreases fuel) =
  if fuel > 0 then (
    [@@FStar.Attributes.inline_let_vc] let next = walk m (fuel-1) in
    [@@FStar.Attributes.inline_let_vc] let future = first_hit m (fuel-1) in
    [@@FStar.Attributes.inline_let_vc] let go = advance m (fuel-1) next in
    [@@FStar.Attributes.inline_let_vc] let cont = follow m (fuel-1) next u in
    [@@FStar.Attributes.inline_let_vc] let test = D.indicator (hit #s #v) in
    let each (out:branch m) : Lemma (D.expect (go out) test == at_step future out) =
      match out with | Inl v -> cost m (fuel-1) v | Inr b -> apart_cost m (fuel-1) b in
    FStar.Classical.forall_intro each;
    let choice (c:option N.action) : Lemma (D.expect (cont c) test == at_choice m u future c) =
      match c with | None -> () | Some act ->
        D.expect_bind (m.turn u act) go test;
        D.expect_ext (m.turn u act) (fun out -> D.expect (go out) test) (at_step future) in
    FStar.Classical.forall_intro choice;
    [@@FStar.Attributes.inline_let_vc] let choices = m.a (m.history (m.pc u)) in
    assert (walk m fuel u == (if fuel = 0 then D.Return (false,aligned m u) else D.bind choices cont)) by (FStar.Tactics.trefl ());
    assert (first_hit m fuel u == (if fuel = 0 then 0.0R else D.expect choices (at_choice m u future))) by (FStar.Tactics.trefl ());
    D.expect_bind choices cont test;
    D.expect_ext choices (fun c -> D.expect (cont c) test) (at_choice m u future))

// Only synchronized successors incur future risk; divergent paths already
// paid their local charge and do not run the risk recurrence again.
let surviving (#z #b:Type0) (future:z -> Tot real) (out:either z b) =
  match out with | Inl u -> future u | Inr _ -> 0.0R

let spend (#s #v #z:Type0) (m:model s v z) (risk:z -> N.action -> Tot real)
  (u:z) (future:z -> Tot real) (choice:option N.action) =
  match choice with | None -> 0.0R | Some a -> risk u a +. D.expect (m.turn u a) (surviving future)

let rec budget (#s #v #z:Type0) (m:model s v z) (risk:z -> N.action -> Tot real)
  (fuel:nat) (u:z) : Tot real (decreases fuel) =
  if fuel = 0 then 0.0R else D.expect (m.a (m.history (m.pc u))) (spend m risk u (budget m risk (fuel-1)))

let rec bounded_hit (#s #v #z:Type0) (m:model s v z) (risk:z -> N.action -> Tot real)
  (bound:(u:z -> a:N.action -> Lemma (D.probability (m.turn u a) Inr? <=. risk u a))) (fuel:nat) (u:z) :
  Lemma (ensures first_hit m fuel u <=. budget m risk fuel u) (decreases fuel) =
  if fuel > 0 then (
    [@@FStar.Attributes.inline_let_vc] let next = first_hit m (fuel-1) in
    [@@FStar.Attributes.inline_let_vc] let upper = budget m risk (fuel-1) in
    let one (choice:option N.action) : Lemma (at_choice m u next choice <=. spend m risk u upper choice) =
      match choice with | None -> () | Some a ->
      let d = m.turn u a in
      [@@FStar.Attributes.inline_let_vc] let obs (out:branch m) = D.indicator Inr? out +. surviving upper out in
      let point (out:branch m) : Lemma (at_step next out <=. obs out) =
        match out with | Inl w -> bounded_hit m risk bound (fuel-1) w | Inr _ -> () in
      FStar.Classical.forall_intro point; D.supported_all d (fun out -> at_step next out <=. obs out);
      D.expect_mono d (at_step next) obs; D.expect_add d (D.indicator Inr?) (surviving upper); bound u a in
    [@@FStar.Attributes.inline_let_vc] let choices = m.a (m.history (m.pc u)) in
    assert (first_hit m fuel u == (if fuel = 0 then 0.0R else D.expect choices (at_choice m u next))) by (FStar.Tactics.trefl ());
    assert (budget m risk fuel u == (if fuel = 0 then 0.0R else D.expect (m.a (m.history (m.pc u)))
      (spend m risk u (budget m risk (fuel-1)))) ) by (FStar.Tactics.trefl ());
    FStar.Classical.forall_intro one; D.supported_all choices (fun c -> at_choice m u next c <=. spend m risk u upper c);
    D.expect_mono choices (at_choice m u next) (spend m risk u upper))

let local_law (#s #v #z:Type0) (m:model s v z) (u:z) (act:N.action)
  (f:T.state s -> Tot real) (g:E.result (v & DB.state) -> Tot real) =
    D.expect (m.turn u act) (fun x -> f (native_of m x)) == D.expect (T.step m.b m.k (m.native u) act) f /\
    D.expect (m.turn u act) (fun x -> g (core_of m x)) == D.expect (E.run (m.tick (m.pc u) act) m.step (m.db u)) g

private let apart_laws (#s #v #z:Type0) (m:model s v z) (fuel:nat) (u:boundary s v{R.live m.inv (snd u)})
  (f:T.state s -> Tot real) (g:E.result (v & DB.state) -> Tot real) :
  Lemma (let law = apart m fuel u in
    D.expect law (fun w -> f (left w)) == D.expect (T.run m.b m.k m.a fuel (fst u)) f /\
    D.expect law (fun w -> g (right w)) == D.expect (detached_core m fuel (snd u)) g) =
  [@@FStar.Attributes.inline_let_vc] let l = T.run m.b m.k m.a fuel (fst u) in
  [@@FStar.Attributes.inline_let_vc] let r = detached_core m fuel (snd u) in
  [@@FStar.Attributes.inline_let_vc] let pair = S.cross #(T.state s) #(E.result (v & DB.state)) l r in
  full #(T.state s) l; rest_full m fuel (snd u);
  S.left l r f; S.right l r g;
  assert (apart m fuel u == D.map #(boundary s v) #(marked s v) (fun b -> true,b) pair) by (FStar.Tactics.trefl ());
  D.expect_map_as #(boundary s v) #(marked s v) pair (fun b -> true,b) (fun w -> f (left w)) (fun x -> f (fst x));
  D.expect_map_as #(boundary s v) #(marked s v) pair (fun b -> true,b) (fun w -> g (right w)) (fun x -> g (snd x))

private let detach_score (#s #v #z:Type0) (m:model s v z) (fuel:nat) (out:E.result (v & DB.state))
  (g:E.result (v & DB.state) -> Tot real) :
  Lemma (D.expect (detached_core m fuel out) g == Bind.scored (R.run m.history m.tick m.a fuel) m.step g out) =
  match out with | E.Win -> () | E.Normal (pc,db) ->
    assert (D.expect (detached_core m fuel (E.Normal (pc,db))) g ==
      Bind.scored (R.run m.history m.tick m.a fuel) m.step g (E.Normal (pc,db))) by (FStar.Tactics.trefl ())

let rec marginals (#s #v #z:Type0) (m:model s v z)
  (local:(u:z -> act:N.action -> f:(T.state s -> Tot real) -> g:(E.result (v & DB.state) -> Tot real) -> Lemma (local_law m u act f g))) (fuel:nat) (u:z)
  (f:T.state s -> Tot real) (g:E.result (v & DB.state) -> Tot real) :
  Lemma (ensures (let law = walk m fuel u in
    D.expect law (fun w -> f (left w)) == D.expect (T.run m.b m.k m.a fuel (m.native u)) f /\
    D.expect law (fun w -> g (right w)) == D.expect (E.run (R.run m.history m.tick m.a fuel (m.pc u)) m.step (m.db u)) g))
    (decreases fuel) =
  if fuel > 0 then (
    [@@FStar.Attributes.inline_let_vc] let go = advance m (fuel-1) (walk m (fuel-1)) in
    [@@FStar.Attributes.inline_let_vc] let cont = follow m (fuel-1) (walk m (fuel-1)) u in
    [@@FStar.Attributes.inline_let_vc] let nl = T.run m.b m.k m.a (fuel-1) in
    [@@FStar.Attributes.inline_let_vc] let cr = R.run m.history m.tick m.a (fuel-1) in
    [@@FStar.Attributes.inline_let_vc] let ncont = T.follow m.b m.k (m.native u) nl in
    [@@FStar.Attributes.inline_let_vc] let ccont = R.follow m.tick (m.pc u) cr in
    [@@FStar.Attributes.inline_let_vc] let l (w:marked s v) = f (left w) in
    [@@FStar.Attributes.inline_let_vc] let r (w:marked s v) = g (right w) in
    [@@FStar.Attributes.inline_let_vc] let nf (s:T.state s) = D.expect (nl s) f in
    [@@FStar.Attributes.inline_let_vc] let cg = Bind.scored cr m.step g in
    let each (x:branch m) : Lemma (D.expect (go x) l == nf (native_of m x) /\
      D.expect (go x) r == cg (core_of m x)) =
      match x with | Inl next -> marginals m local (fuel-1) next f g
      | Inr b -> apart_laws m (fuel-1) b f g; detach_score m (fuel-1) (snd b) g in
    FStar.Classical.forall_intro each;
    let choice (c:option N.action) : Lemma (D.expect (cont c) l == D.expect (ncont c) f /\
      D.expect (cont c) r == D.expect (E.run (ccont c) m.step (m.db u)) g) =
      match c with | None -> () | Some act ->
      [@@FStar.Attributes.inline_let_vc] let d = m.turn u act in
      assert (cont (Some act) == D.bind d go) by (FStar.Tactics.trefl ());
      assert (ncont (Some act) == D.bind (T.step m.b m.k (m.native u) act) nl) by (FStar.Tactics.trefl ());
      assert (ccont (Some act) == SSProve.Oracle.bind (m.tick (m.pc u) act) cr) by (FStar.Tactics.trefl ());
      D.expect_bind d go l; D.expect_bind d go r;
      D.expect_ext d (fun x -> D.expect (go x) l) (fun x -> nf (native_of m x));
      D.expect_ext d (fun x -> D.expect (go x) r) (fun x -> cg (core_of m x));
      local u act nf cg;
      assert (D.expect d (fun x -> nf (native_of m x)) == D.expect (T.step m.b m.k (m.native u) act) nf /\
        D.expect d (fun x -> cg (core_of m x)) == D.expect (E.run (m.tick (m.pc u) act) m.step (m.db u)) cg)
        by (FStar.Tactics.apply_lemma (quote (local u act nf cg)));
      D.expect_bind (T.step m.b m.k (m.native u) act) nl f;
      Bind.bound_run (m.tick (m.pc u) act) cr m.step (m.db u) g in
    FStar.Classical.forall_intro choice;
    [@@FStar.Attributes.inline_let_vc] let d = m.a (m.history (m.pc u)) in
    m.synced u; T.unfold_run m.b m.k m.a fuel (m.native u);
    R.unfold_run m.history m.tick m.a fuel (m.pc u);
    assert (walk m fuel u == (if fuel = 0 then D.Return (false,aligned m u) else D.bind d cont)) by (FStar.Tactics.trefl ());
    D.expect_bind d cont l; D.expect_bind d cont r; D.expect_bind d ncont f;
    R.sample_law d ccont m.step (m.db u) g;
    D.expect_ext d (fun c -> D.expect (cont c) l) (fun c -> D.expect (ncont c) f);
    D.expect_ext d (fun c -> D.expect (cont c) r) (fun c -> D.expect (E.run (ccont c) m.step (m.db u)) g))

let rec supported (#s #v #z:Type0) (m:model s v z) (ok:boundary s v -> prop)
  (clean:(u:z -> Lemma (ok (aligned m u)))) (fuel:nat) (u:z) :
  Lemma (ensures D.supported (walk m fuel u) (fun w -> not (hit w) ==> ok (snd w))) (decreases fuel) =
  [@@FStar.Attributes.inline_let_vc] let safe (w:marked s v) = not (hit w) ==> ok (snd w) in
  clean u;
  if fuel > 0 then (
    [@@FStar.Attributes.inline_let_vc] let next = walk m (fuel-1) in
    [@@FStar.Attributes.inline_let_vc] let go = advance m (fuel-1) next in
    [@@FStar.Attributes.inline_let_vc] let cont = follow m (fuel-1) next u in
    let each (x:branch m) : Lemma (D.supported (go x) safe) =
      match x with | Inl v -> supported m ok clean (fuel-1) v | Inr b ->
      let d = S.cross #(T.state s) #(E.result (v & DB.state)) (T.run m.b m.k m.a (fuel-1) (fst b)) (detached_core m (fuel-1) (snd b)) in
      D.supported_all d (fun b -> safe (true,b)); D.supported_map d (fun b -> true,b) safe in
    FStar.Classical.forall_intro each;
    let choice (c:option N.action) : Lemma (D.supported (cont c) safe) =
      match c with | None -> () | Some act ->
      D.supported_all (m.turn u act) (fun x -> D.supported (go x) safe); D.supported_bind (m.turn u act) go safe in
    FStar.Classical.forall_intro choice;
    [@@FStar.Attributes.inline_let_vc] let d = m.a (m.history (m.pc u)) in
    D.supported_all d (fun c -> D.supported (cont c) safe); D.supported_bind d cont safe;
    assert (walk m fuel u == (if fuel = 0 then D.Return (false,aligned m u) else D.bind d cont)) by (FStar.Tactics.trefl ()))
