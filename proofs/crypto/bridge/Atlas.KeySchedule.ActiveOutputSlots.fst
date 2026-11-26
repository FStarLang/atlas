module Atlas.KeySchedule.ActiveOutputSlots

open FStar.Real
module F = TLS.OutputFunctionality
module H = TLS.Handles
module K = TLS.Store
module L = TLS.Log
module S = TLS.Secrets
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module Cut = Atlas.KeySchedule.ActiveFirstIssuance

// For an upper bound on a nonnegative event we may continue on a value
// collision where Log.F aborts. Never test or disclose equality between
// values in different slots in this simulator.
type slots = H.output_handle -> option K.stored
let empty : slots = fun _ -> None
let put (s:slots) (h:H.output_handle) (hon:bool) (v:S.secret) : slots =
  fun t -> if t = h then Some {K.value=v;honest=hon} else s t

let agrees (s:F.state) (t:slots) = forall (h:H.output_handle).
  let slot = s (H.name_of h) in
  slot.keys h == t h /\ L.query h slot.log == (if Some? (t h) then Some h else None)

let initial () : Lemma (agrees F.initial empty) = ()

let add (h:H.output_handle) (hon:bool) (v:S.secret) (s:slots) : D.dist (E.result (unit & slots)) =
  if not (K.acceptable h {K.algorithm=H.algorithm h; value=v}) then D.Abort
  else if Some? (s h) then D.Return (E.Normal ((),s))
  else if hon then D.map (fun key -> E.Normal ((),put s h true key)) (S.uniform (FStar.List.Tot.length v))
  else D.Return (E.Normal ((),put s h false v))

let step (q:F.request) (s:slots) : D.dist (E.result (F.response q & slots)) =
  match q as q' returns D.dist (E.result (F.response q' & slots)) with
  | F.Fresh h -> (match H.algorithm h with | None -> D.Abort | Some a -> add h true (S.zeros (S.width a)) s)
  | F.Chosen h v -> add h false v s
  | F.Read h -> (match s h with | None -> D.Abort | Some k ->
    D.Return (E.Normal (({K.algorithm=H.algorithm h;value=k.value},k.honest),s)))

private let rec verdict (#n:TLS.Types.name) (es:list (L.entry n)) (level:nat) (hon:bool) (v:S.secret) :
  Lemma (L.collision_action L.F level hon v es <> L.Win /\
    (forall used. L.find_mapping L.NoMap level hon v used es == None)) (decreases es) =
  match es with | [] -> () | _::tl -> verdict tl level hon v

let inserted (s:F.state) (t:slots{agrees s t}) (h:H.output_handle) (hon:bool) (v:S.secret)
  : Lemma (let n = H.name_of h in let slot = s n in
    let log = L.put {L.source=h;target=h;honest=hon;value=v} slot.log in
    agrees (F.put s n (K.install slot h h hon v log)) (put t h hon v)) =
  let n = H.name_of h in let slot = s n in let e = {L.source=h;target=h;honest=hon;value=v} in
  let log = L.put e slot.log in let next = F.put s n (K.install slot h h hon v log) in
  let one (k:H.output_handle) : Lemma (let slot' = next (H.name_of k) in
    slot'.keys k == put t h hon v k /\ L.query k slot'.log == (if Some? (put t h hon v k) then Some k else None)) =
    if k = h then L.lookup_put e slot.log
    else if H.name_of k = n then L.lookup_put_other e k slot.log in
  FStar.Classical.forall_intro one

type test (a s:Type0) = E.result (a & s) -> Tot real
let compares (#a:Type0) (f:test a F.state) (g:test a slots) =
  f E.Win <=. g E.Win /\ (forall v s t. agrees s t ==> f (E.Normal (v,s)) <=. g (E.Normal (v,t)))
let positive (#a #s:Type0) (g:test a s) = forall v. 0.0R <=. g v

private let insert_score (s:F.state) (t:slots{agrees s t}) (h:H.output_handle) (hon:bool) (v:S.secret)
  (f:test unit F.state) (g:test unit slots{positive g /\ compares f g})
  : Lemma (let n = H.name_of h in let d = K.commit L.F L.NoMap h hon v (s n) in
    D.expect d (fun x -> f (F.finish s n x)) <=. g (E.Normal ((),put t h hon v))) =
  let n = H.name_of h in let slot = s n in
  verdict slot.log.entries (H.level h) hon v;
  match L.collision_action L.F (H.level h) hon v slot.log.entries with
  | L.Abort -> ()
  | L.Allow -> inserted s t h hon v

let issue_at (s:F.state) (n:TLS.Dependencies.output_name) (h:H.output_handle{H.name_of h == n})
  (hon:bool) (v:S.secret) : Lemma (F.issue h hon v s == D.map (F.finish s n)
    (K.set true L.F L.NoMap (Some (H.level h)) h hon {K.algorithm=H.algorithm h;value=v} (s n))) =
  assert (F.issue h hon v s == D.map (F.finish s n)
    (K.set true L.F L.NoMap (Some (H.level h)) h hon {K.algorithm=H.algorithm h;value=v} (s n))) by
    (FStar.Tactics.grewrite (quote n) (quote (H.name_of h));
     FStar.Tactics.iseq [FStar.Tactics.smt; FStar.Tactics.smt])

private let issue (s:F.state) (t:slots{agrees s t}) (h:H.output_handle) (hon:bool) (v:S.secret)
  (f:test unit F.state) (g:test unit slots{positive g /\ compares f g})
  : Lemma (D.expect (F.issue h hon v s) f <=. D.expect (add h hon v t) g) =
  let n = H.name_of h in let slot = s n in let tag = {K.algorithm=H.algorithm h;value=v} in
  let raw = K.set true L.F L.NoMap (Some (H.level h)) h hon tag slot in
  let finish x = f (F.finish s n x) in
  issue_at s n h hon v;
  assert (F.issue h hon v s == D.map (F.finish s n) raw);
  D.expect_map_as raw (F.finish s n) f finish;
  assert (D.expect (F.issue h hon v s) f == D.expect raw finish);
  if not (K.acceptable h tag) then assert (raw == D.Abort)
  else if Some? (t h) then (
    K.repeat_set true L.F L.NoMap (Some (H.level h)) h hon tag slot h;
    assert (agrees (F.put s n slot) t))
  else (
    let commit k = K.commit L.F L.NoMap h hon k slot in
    if hon then (
      let draws = S.uniform (FStar.List.Tot.length v) in
      K.set_fresh true L.F L.NoMap (Some (H.level h)) h hon tag slot;
      assert (raw == D.bind draws commit);
      D.expect_bind draws commit finish;
      let small k = D.expect (commit k) finish in
      let large k = g (E.Normal ((),put t h true k)) in
      D.expect_ext draws (fun k -> D.expect (commit k) finish) small;
      assert (D.expect raw finish == D.expect draws small);
      assert (add h hon v t == D.map (fun k -> E.Normal ((),put t h true k)) draws);
      let one k : Lemma (small k <=. large k) = insert_score s t h hon k f g in
      FStar.Classical.forall_intro one;
      D.supported_all draws (fun k -> small k <=. large k); D.expect_mono draws small large;
      D.expect_map_as draws (fun k -> E.Normal ((),put t h true k)) g large)
    else insert_score s t h hon v f g)

let single (q:F.request) (s:F.state) (t:slots{agrees s t}) (f:test (F.response q) F.state)
  (g:test (F.response q) slots{positive g /\ compares f g})
  : Lemma (D.expect (F.step q s) f <=. D.expect (step q t) g) =
  match q with
  | F.Fresh h -> (match H.algorithm h with | None -> () | Some a -> issue s t h true (S.zeros (S.width a)) f g)
  | F.Chosen h v -> issue s t h false v f g
  | F.Read h -> (match t h with | None | Some _ -> ())

module Hoare = SSProve.Hoare

let contents (s:F.state) : slots = fun h -> (s (H.name_of h)).keys h
let coherent (s:F.state) = agrees s (contents s)

private let represent (s:F.state) (t:slots{agrees s t}) : Lemma (coherent s) =
  introduce forall (h:H.output_handle).
    (s (H.name_of h)).keys h == contents s h /\
    L.query h (s (H.name_of h)).log == (if Some? (contents s h) then Some h else None) with ()

let coherent_initial () : Lemma (coherent F.initial) = initial (); represent F.initial empty

private let set_coherent (s:F.state{coherent s}) (h:H.output_handle) (hon:bool) (v:S.secret)
  : Lemma (D.supported (F.issue h hon v s) (Hoare.outcome #unit (fun _ u -> coherent u))) =
  let n = H.name_of h in let slot = s n in let t = contents s in
  let tag = {K.algorithm=H.algorithm h;value=v} in
  let raw = K.set true L.F L.NoMap (Some (H.level h)) h hon tag slot in
  let post = Hoare.outcome #unit (fun _ u -> coherent u) in
  let ok r = post (F.finish s n r) in
  issue_at s n h hon v;
  (if not (K.acceptable h tag) then assert (raw == D.Abort)
   else if Some? (t h) then (
     K.repeat_set true L.F L.NoMap (Some (H.level h)) h hon tag slot h;
     assert (agrees (F.put s n slot) t); represent (F.put s n slot) t)
   else (
     let commit k = K.commit L.F L.NoMap h hon k slot in
     let one (k:S.secret) : Lemma (D.supported (commit k) ok) =
       verdict slot.log.entries (H.level h) hon k;
       match L.collision_action L.F (H.level h) hon k slot.log.entries with
       | L.Abort -> () | L.Allow ->
         let log = L.put {L.source=h;target=h;honest=hon;value=k} slot.log in
         inserted s t h hon k; represent (F.put s n (K.install slot h h hon k log)) (put t h hon k) in
     if hon then (
       K.set_fresh true L.F L.NoMap (Some (H.level h)) h hon tag slot;
       let draws = S.uniform (FStar.List.Tot.length v) in
       FStar.Classical.forall_intro one;
       D.supported_all draws (fun k -> D.supported (commit k) ok);
       D.supported_bind draws commit ok)
     else one v));
  assert (D.supported raw ok);
  D.supported_map raw (F.finish s n) post

let step_coherent (q:F.request) (s:F.state{coherent s}) :
  Lemma (D.supported (F.step q s) (Hoare.outcome #(F.response q) (fun _ u -> coherent u))) =
  match q as op returns squash (D.supported (F.step op s)
    (Hoare.outcome #(F.response op) (fun _ u -> coherent u))) with | F.Fresh h ->
    (match H.algorithm h with | None -> () | Some a -> set_coherent s h true (S.zeros (S.width a)))
  | F.Chosen h v -> set_coherent s h false v
  | F.Read h ->
    let d = K.get h (s (H.name_of h)) in
    let wrap (v:K.tagged & bool) : E.result ((K.tagged & bool) & F.state) = E.Normal (v,s) in
    let post = Hoare.outcome #(K.tagged & bool) (fun _ u -> coherent u) in
    D.supported_all d (fun v -> post (wrap v)); D.supported_map d wrap post

private let rec nonnegative (#a:Type0) (d:D.dist a) (f:(a -> Tot real){forall v. 0.0R <=. f v})
  : Lemma (0.0R <=. D.expect d f) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> nonnegative l f; nonnegative r f
  | _ -> ()

let tail_score (#a #s:Type0) (handler:E.handler F.request F.response s)
  (q:F.request) (k:F.response q -> Cut.program a) (f:test a s) (v:E.result (F.response q & s)) =
  match v with | E.Win -> f E.Win | E.Normal (r,st) -> D.expect (E.run (k r) handler st) f

let call (#a #s:Type0) (handler:E.handler F.request F.response s)
  (q:F.request) (k:F.response q -> Cut.program a) (f:test a s) (st:s)
  : Lemma (D.expect (E.run (O.Call q k) handler st) f == D.expect (handler q st) (tail_score handler q k f)) =
  let next (rs:F.response q & s) = E.run (k (fst rs)) handler (snd rs) in
  assert (E.run (O.Call q k) handler st == E.bind (handler q st) (fun rs -> E.run (k (fst rs)) handler (snd rs)))
    by (FStar.Tactics.trefl ());
  E.expect_bind (handler q st) next f;
  D.expect_ext (handler q st) (fun v -> match v with | E.Win -> f E.Win | E.Normal rs -> D.expect (next rs) f)
    (tail_score handler q k f)

let rec simulate (#a:Type0) (p:Cut.program a) (s:F.state) (t:slots{agrees s t})
  (f:test a F.state) (g:test a slots{positive g /\ compares f g})
  : Lemma (D.expect (E.run p F.step s) f <=. D.expect (E.run p step t) g) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> simulate l s t f g; simulate r s t f g
  | O.Call q k ->
    let real = tail_score F.step q k f in let ideal = tail_score step q k g in
    let pos (v:E.result (F.response q & slots)) : Lemma (0.0R <=. ideal v) =
      match v with | E.Win -> () | E.Normal (r,st) -> nonnegative (E.run (k r) step st) g in
    FStar.Classical.forall_intro pos;
    let relates (v:F.response q) (s:F.state) (t:slots{agrees s t}) : Lemma
      (real (E.Normal (v,s)) <=. ideal (E.Normal (v,t))) = simulate (k v) s t f g in
    FStar.Classical.forall_intro (fun v -> FStar.Classical.forall_intro (fun s -> FStar.Classical.forall_intro (relates v s)));
    call F.step q k f s; call step q k g t;
    single q s t real ideal
