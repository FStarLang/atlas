module Atlas.KeySchedule.ActiveInstallLoss

open FStar.Real
module A = Atlas.KeySchedule.ActiveAppInstall
module D = SSProve.Distribution
module Word = SSProve.Word
module F = TLS.OutputFunctionality
module H = TLS.Handles
module Log = TLS.Log
module Sec = TLS.Secrets
module E = SSProve.Stopped
module L = FStar.List.Tot

private let rec zero (#a:Type0) (d:D.dist a) : Lemma (D.expect d (fun _ -> 0.0R) == 0.0R) (decreases d) =
  match d with | D.Return _ | D.Abort -> () | D.Choice l r | D.Weighted _ l r -> zero l; zero r

private let rec hits (#n:TLS.Types.name) (es:list (Log.entry n)) (k:Sec.secret) : Tot bool (decreases es) =
  match es with | [] -> false | e::tl -> e.value = k || hits tl k

private let rec rejected (#n:TLS.Types.name) (es:list (Log.entry n)) (k:Sec.secret)
  : Lemma (Log.collision_action Log.F 0 true k es == (if hits es k then Log.Abort else Log.Allow))
    (decreases es) =
  match es with | [] -> () | e::tl -> if e.value <> k then rejected tl k

private let equal (t k:Sec.secret) = k = t

private let word_point (w:nat) (t:Sec.secret)
  : Lemma (D.expect (Word.uniform w) (fun k -> D.indicator (equal t) k) <=. Word.point_mass w) =
  if L.length t = w then (
    let target : Word.word w = t in
    Word.uniform_point #w target;
    D.expect_ext (Word.uniform w) (fun k -> D.indicator (equal t) k)
      (D.indicator (fun (k:Word.word w) -> k = target)))
  else (
    D.expect_ext (Word.uniform w) (fun k -> D.indicator (equal t) k) (fun _ -> 0.0R);
    zero (Word.uniform w); Word.point_mass_bounds w)

private let point (w:nat) (t:Sec.secret)
  : Lemma (D.probability (Sec.uniform w) (equal t) <=. Word.point_mass w) =
  word_point w t;
  D.expect_map_as #(Word.word w) #Sec.secret (Word.uniform w) (fun k -> k) (D.indicator (equal t))
    (fun k -> D.indicator (equal t) k)

let rec prior_values (#n:TLS.Types.name) (es:list (Log.entry n)) (w:nat)
  : Lemma (D.probability (Sec.uniform w) (hits es) <=. of_int (L.length es) *. Word.point_mass w)
    (decreases es) =
  let d = Sec.uniform w in
  match es with
  | [] -> D.expect_ext d (D.indicator (hits es)) (fun _ -> 0.0R); zero d
  | e::tl ->
    let a = D.indicator (equal e.value) in
    let b = D.indicator (hits tl) in
    let both = D.indicator (hits es) in
    D.supported_all d (fun k -> both k <=. a k +. b k);
    D.expect_mono d both (fun k -> a k +. b k);
    D.expect_add d a b;
    point w e.value; prior_values tl w

let cost (h:A.output0) (s:F.state) =
  of_int (L.length (s (H.name_of h)).log.entries) *. Word.point_mass 256

let membership_bound (#n:TLS.Types.name) (es:list (Log.entry n)) (w:nat) :
  Lemma (D.probability (Sec.uniform w) (fun v -> Some? (Log.find_collision v false es)) <=.
    of_int (L.length es) *. Word.point_mass w) =
  let rec same (v:Sec.secret) (entries:list (Log.entry n)) :
    Lemma (ensures hits entries v == Some? (Log.find_collision v false entries)) (decreases entries) =
    match entries with | [] -> () | e::tl -> if e.value <> v then same v tl in
  FStar.Classical.forall_intro (fun v -> same v es);
  prior_values es w;
  D.expect_ext (Sec.uniform w) (D.indicator (hits es)) (D.indicator (fun v -> Some? (Log.find_collision v false es)))

let observe (test:F.state -> Tot real) (v:E.result (unit & F.state)) =
  match v with | E.Normal (_,next) -> test next | E.Win -> 0.0R

let installed (h:A.output0) (s:F.state) (test:F.state -> Tot real) (key:Sec.secret) =
  test (A.install h s key)

let outcome (h:A.output0) (s:F.state) (k:Sec.secret) : D.dist (E.result (unit & F.state)) =
  match Log.collision_action Log.F 0 true k (s (H.name_of h)).log.entries with
  | Log.Allow -> D.Return (E.Normal ((),A.install h s k)) | Log.Abort -> D.Abort | Log.Win -> D.Return E.Win

let law (h:A.output0) (s:F.state{Log.query h (s (H.name_of h)).log == None})
  : Lemma (F.step (F.Fresh h) s == D.bind (Sec.uniform 256) (outcome h s)) =
  A.fresh h s;
  D.bind_ext (Sec.uniform 256) (fun k ->
    match Log.collision_action Log.F 0 true k (s (H.name_of h)).log.entries with
    | Log.Allow -> D.Return (E.Normal ((),A.install h s k)) | Log.Abort -> D.Abort | Log.Win -> D.Return E.Win)
    (outcome h s)

// Compare the functionality's actual Fresh call against unconditional uniform
// installation, for an arbitrary bounded observation of the resulting state.
let fresh (h:A.output0) (s:F.state) (test:F.state -> Tot real)
  : Lemma (requires Log.query h (s (H.name_of h)).log == None /\
      (forall st. 0.0R <=. test st /\ test st <=. 1.0R))
    (ensures (let actual = D.expect (F.step (F.Fresh h) s) (observe test) in
      let ideal = D.expect (Sec.uniform 256) (installed h s test) in
      actual <=. ideal /\ ideal <=. actual +. cost h s)) =
  let es = (s (H.name_of h)).log.entries in let d = Sec.uniform 256 in
  let ideal = installed h s test in
  let actual k = if hits es k then 0.0R else ideal k in
  let alarm = D.indicator (hits es) in
  let after = observe test in let cont = outcome h s in
  law h s;
  let each k : Lemma (D.expect (cont k) after == actual k) = rejected es k; if hits es k then () in
  FStar.Classical.forall_intro each;
  D.expect_bind d cont after;
  D.expect_ext d (fun k -> D.expect (cont k) after) actual;
  D.supported_all d (fun k -> actual k <=. ideal k);
  D.supported_all d (fun k -> ideal k <=. actual k +. alarm k);
  D.expect_mono d actual ideal;
  D.expect_mono d ideal (fun k -> actual k +. alarm k);
  D.expect_add d actual alarm;
  prior_values es 256

let real_install (h:A.app_handle) (test:F.state -> Tot real) (s:F.state) =
  D.expect (F.step (F.Fresh h) s) (observe test)

let independent (h:A.app_handle) (test:F.state -> Tot real) (s:F.state) =
  D.expect (Sec.uniform 256) (installed h s test)

private let bounded (test:F.state -> Tot real) = forall s. 0.0R <=. test s /\ test s <=. 1.0R

private let unit_constant (v:real)
  : Lemma (D.expect (Sec.uniform 256) (fun _ -> v) == v) =
  Sec.uniform_mass 256;
  D.expect_scale (Sec.uniform 256) v (fun _ -> 1.0R);
  D.expect_ext (Sec.uniform 256) (fun _ -> v *. 1.0R) (fun _ -> v)

// CAT and SAT have separate logs. Sampling the first value does not grow
// the second log, and an accidental equality *across* the two directions
// is allowed. No independence assumption about the prior log is needed.
let joint (c a:A.app_handle) (s:F.state) (test:F.state -> Tot real)
  : Lemma (requires H.name_of c == TLS.Types.CAT /\ H.name_of a == TLS.Types.SAT /\
      Log.query c (s TLS.Types.CAT).log == None /\ Log.query a (s TLS.Types.SAT).log == None /\ bounded test)
    (ensures (let real = real_install c (real_install a test) s in
      let ideal = independent c (independent a test) s in
      real <=. ideal /\ ideal <=. real +. cost c s +. cost a s)) =
  let score = real_install a test in
  let range (st:F.state) : Lemma (0.0R <=. score st /\ score st <=. 1.0R) =
    let ok (v:E.result (unit & F.state)) : Lemma (0.0R <=. observe test v /\ observe test v <=. 1.0R) =
      match v with | E.Normal (_,_) | E.Win -> () in
    FStar.Classical.forall_intro ok;
    D.expect_bounds (F.step (F.Fresh a) st) (observe test) in
  FStar.Classical.forall_intro range;
  fresh c s score;
  let d = Sec.uniform 256 in
  let lo = installed c s score in let hi = installed c s (independent a test) in
  let charge = cost a s in
  let one (k:Sec.secret) : Lemma (lo k <=. hi k /\ hi k <=. lo k +. charge) =
    let next = A.install c s k in
    assert (next TLS.Types.SAT == s TLS.Types.SAT);
    fresh a next test in
  FStar.Classical.forall_intro one;
  D.supported_all d (fun k -> lo k <=. hi k);
  D.supported_all d (fun k -> hi k <=. lo k +. charge);
  D.expect_mono d lo hi;
  D.expect_mono d hi (fun k -> lo k +. charge);
  D.expect_add d lo (fun _ -> charge);
  unit_constant charge
