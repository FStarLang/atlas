module Atlas.KeySchedule.ActiveAppCollisionReference

open TLS.Types
module A = Atlas.KeySchedule.ActiveAppFreshPair
module L = TLS.Log
module K = TLS.Store
module H = TLS.Handles
module F = TLS.OutputFunctionality
module S = TLS.Secrets
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module Ho = SSProve.Hoare
module Slots = Atlas.KeySchedule.ActiveOutputSlots
module List = FStar.List.Tot

// The two reserved addresses are occupied but have no values in the
// reference logs. Reissues check width before returning, as Store.set does.
let step (c:A.client) (s:A.server) (q:F.request) (db:F.state) : D.dist (E.result (F.response q & F.state)) =
  match q as op returns D.dist (E.result (F.response op & F.state)) with
  | F.Fresh h -> if h = c || h = s then D.Return (E.Normal ((),db)) else F.step q db
  | F.Chosen h v -> if h <> c && h <> s then F.step q db
    else if K.acceptable h {K.algorithm=H.algorithm h;value=v} then D.Return (E.Normal ((),db)) else D.Abort
  | F.Read h -> if h = c || h = s then D.Abort else F.step q db

let size (db:F.state) = List.length (db CAT).log.entries + List.length (db SAT).log.entries

private let rec remove_short (#n:name) (h:H.raw) (es:list (L.entry n)) :
  Lemma (ensures List.length (L.remove h es) <= List.length es) (decreases es) =
  match es with | [] -> () | _::tl -> remove_short h tl

private let insert_size (db:F.state) (h:H.output_handle) (hon:bool) (v:S.secret) :
  Lemma (let n = H.name_of h in let st = db n in let e:L.entry n = {source=h;target=h;honest=hon;value=v} in
    size (F.put db n (K.install st h h hon v (L.put e st.log))) <= size db + 1) =
  remove_short h (db (H.name_of h)).log.entries;
  if H.name_of h = CAT then () else if H.name_of h = SAT then ()

let rec no_mapping (#n:name) (es:list (L.entry n)) (h:L.named_handle n) (hon:bool) (v:S.secret) (used:bool) :
  Lemma (L.find_mapping L.NoMap (H.level h) hon v used es == None) (decreases es) =
  match es with | [] -> () | _::tl -> no_mapping tl h hon v used

let issue_rule (db:F.state) (h:H.output_handle) (hon:bool) (v:S.secret) (inv:F.state -> prop) :
  Lemma (requires inv (F.put db (H.name_of h) (db (H.name_of h))) /\
    (forall key. L.query h (db (H.name_of h)).log == None ==>
      (let n = H.name_of h in let st = db n in let e:L.entry n = {source=h;target=h;honest=hon;value=key} in
       inv (F.put db n (K.install st h h hon key (L.put e st.log))))))
    (ensures D.supported (F.issue h hon v db) (Ho.outcome #unit (fun _ st -> inv st))) =
  let n = H.name_of h in let st = db n in let tag = {K.algorithm=H.algorithm h;value=v} in
  let d = K.set true L.F L.NoMap (Some (H.level h)) h hon tag st in
  let post = Ho.outcome #unit (fun _ u -> inv u) in
  let ok z = post (F.finish db n z) in
  Slots.issue_at db n h hon v;
  (if not (K.acceptable h tag) then assert (d == D.Abort)
   else match L.query h st.log with
   | Some t -> K.repeat_set true L.F L.NoMap (Some (H.level h)) h hon tag st t
   | None ->
     let commit k = K.commit L.F L.NoMap h hon k st in
     let each k : Lemma (D.supported (commit k) ok) =
       no_mapping st.log.entries h hon k (List.mem k st.log.mapped);
       match L.collision_action L.F (H.level h) hon k st.log.entries with
       | L.Allow | L.Abort | L.Win -> () in
     if hon then (
       K.set_fresh true L.F L.NoMap (Some (H.level h)) h hon tag st;
       let draws = S.uniform (List.length v) in
       FStar.Classical.forall_intro each; D.supported_all draws (fun k -> D.supported (commit k) ok);
       D.supported_bind draws commit ok) else each v);
  assert (D.supported d ok); D.supported_map d (F.finish db n) post

private let issue_size (db:F.state) (h:H.output_handle) (hon:bool) (v:S.secret) :
  Lemma (D.supported (F.issue h hon v db) (Ho.outcome #unit (fun _ st -> size st <= size db + 1))) =
  FStar.Classical.forall_intro (insert_size db h hon);
  assert (size (F.put db (H.name_of h) (db (H.name_of h))) == size db);
  issue_rule db h hon v (fun st -> size st <= size db + 1)

let single (c:A.client) (s:A.server) (q:F.request) (db:F.state) :
  Lemma (D.supported (step c s q db) (Ho.outcome #(F.response q) (fun _ st -> size st <= size db + 1))) =
  match q as op returns squash (D.supported (step c s op db) (Ho.outcome #(F.response op) (fun _ st -> size st <= size db + 1))) with
  | F.Fresh h -> if h <> c && h <> s then
    (match H.algorithm h with | None -> () | Some a -> issue_size db h true (S.zeros (S.width a)))
  | F.Chosen h v -> if h <> c && h <> s then issue_size db h false v else if K.acceptable h {K.algorithm=H.algorithm h;value=v} then ()
  | F.Read h -> if h <> c && h <> s then (
    let d = K.get h (db (H.name_of h)) in let wrap (v:K.tagged & bool) = E.Normal (v,db) in
    let post = Ho.outcome #(K.tagged & bool) (fun _ st -> size st <= size db + 1) in
    D.supported_all d (fun v -> post (wrap v)); D.supported_map d wrap post)

let below (#a:Type0) (bound:nat) (_:a) (u:F.state) : prop = size u <= bound

let rec bounded (#a:Type0) (c:A.client) (s:A.server) (code:O.code F.request F.response a)
  (fuel limit:nat) (db:F.state{size db + fuel <= limit}) :
  Lemma (requires Q.bounded code fuel)
    (ensures Ho.wp code (step c s) (below limit) db) (decreases code) =
  match code with | O.Ret _ | O.Fail -> ()
  | O.Choose _ l r | O.Flip l r -> bounded c s l fuel limit db; bounded c s r fuel limit db
  | O.Call q k ->
    let inv = Ho.outcome #(F.response q) (fun _ st -> size st <= size db + 1) in
    let post = Ho.outcome #(F.response q) (fun v st -> Ho.wp (k v) (step c s) (below limit) st) in
    let each (z:E.result (F.response q & F.state){inv z}) : Lemma (post z) =
      match z with | E.Win -> () | E.Normal (v,u) -> bounded c s (k v) (fuel-1) limit u in
    FStar.Classical.forall_intro each; single c s q db; D.supported_mono (step c s q db) inv post;
    Ho.wp_call q k (step c s) (below limit) db

open FStar.Real
module Risk = Atlas.KeySchedule.ActiveAppCollisionBudget
module W = SSProve.Word

let final_store (#a:Type0) (v:E.result (a & F.state)) : D.dist F.state =
  match v with | E.Win -> D.Abort | E.Normal (_,st) -> D.Return st

let path (#a:Type0) (c:A.client) (s:A.server) (code:O.code F.request F.response a) (db:F.state) =
  D.bind (E.run code (step c s) db) final_store

let budget (#a:Type0) (c:A.client) (s:A.server) (code:O.code F.request F.response a)
  (fuel:nat{Q.bounded code fuel}) (db:F.state) :
  Lemma (let d = path c s code db in
    D.expect (S.uniform 256) (Risk.risk CAT d) +. D.expect (S.uniform 256) (Risk.risk SAT d)
    <=. of_int (size db + fuel) *. W.point_mass 256) =
  let limit = size db + fuel in let d = path c s code db in let tr = E.run code (step c s) db in
  bounded c s code fuel limit db; Ho.sound code (step c s) (below limit) db;
  let ok st : prop = size st <= limit in
  let each (z:E.result (a & F.state){Ho.outcome (below limit) z}) : Lemma (D.supported (final_store z) ok) =
    match z with | E.Win | E.Normal _ -> () in
  FStar.Classical.forall_intro each;
  D.supported_mono tr (Ho.outcome (below limit)) (fun z -> D.supported (final_store z) ok);
  D.supported_bind tr final_store ok;
  Risk.adaptive CAT d; Risk.adaptive SAT d;
  let sum st = Risk.direction CAT st +. Risk.direction SAT st in
  let cost = of_int limit *. W.point_mass 256 in
  W.point_mass_bounds 256;
  let upper (st:F.state{ok st}) : Lemma (sum st <=. cost) =
    assert (Risk.direction CAT st +. Risk.direction SAT st == of_int (size st) *. W.point_mass 256) in
  FStar.Classical.forall_intro upper;
  D.supported_mono d ok (fun st -> sum st <=. cost); D.expect_mono d sum (fun _ -> cost);
  D.expect_add d (Risk.direction CAT) (Risk.direction SAT); D.expect_ext d sum (fun st -> Risk.direction CAT st +. Risk.direction SAT st);
  Atlas.KeySchedule.EntropyFactor.constant d cost; D.expect_bounds d (fun _ -> 1.0R)
