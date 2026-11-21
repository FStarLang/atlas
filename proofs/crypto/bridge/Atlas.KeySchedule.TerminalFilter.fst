module Atlas.KeySchedule.TerminalFilter

open FStar.Real
module D = SSProve.Distribution

let accepts (b:bool) = b
let win (d:D.dist bool) = D.probability d accepts
let drop (#s:Type0) (bad:s -> bool) (f:s -> D.dist bool) (x:s) =
  if bad x then D.Return false else f x

private let bind_score (#s:Type0) (d:D.dist s) (f:s -> D.dist bool) (score:s -> real)
  : Lemma (requires forall x. score x == win (f x))
    (ensures win (D.bind d f) == D.expect d score) =
  D.expect_bind d f (D.indicator accepts);
  D.expect_ext d (fun x -> D.expect (f x) (D.indicator accepts)) score

let lost (#s:Type0) (d:D.dist s) (bad:s -> bool) (f:s -> D.dist bool)
  : Lemma (let a = win (D.bind d f) in let b = win (D.bind d (drop bad f)) in
    b <=. a /\ a <=. b +. D.probability d bad) =
  let score x = win (f x) in
  let good x = win (drop bad f x) in
  let alarm = D.indicator bad in
  let one x : Lemma (good x <=. score x /\ score x <=. good x +. alarm x) =
    if bad x then D.probability_bounds (f x) accepts in
  FStar.Classical.forall_intro one;
  D.supported_all d (fun x -> good x <=. score x);
  D.supported_all d (fun x -> score x <=. good x +. alarm x);
  D.expect_mono d good score;
  D.expect_mono d score (fun x -> good x +. alarm x);
  D.expect_add d good alarm;
  bind_score d f score;
  bind_score d (drop bad f) good

let within (good actual alarm:D.dist bool) =
  win good <=. win actual /\ win actual <=. win good +. win alarm

// Integrate one-sided losses before comparing the two games. This does not
// require a uniform conditional advantage for each credential or random tape.
let mix (#s:Type0) (d:D.dist s) (good actual alarm:s -> D.dist bool)
  : Lemma (requires forall x. within (good x) (actual x) (alarm x))
    (ensures within (D.bind d good) (D.bind d actual) (D.bind d alarm)) =
  let lo x = win (good x) in let hi x = win (actual x) in let err x = win (alarm x) in
  D.supported_all d (fun x -> lo x <=. hi x);
  D.supported_all d (fun x -> hi x <=. lo x +. err x);
  D.expect_mono d lo hi;
  D.expect_mono d hi (fun x -> lo x +. err x);
  D.expect_add d lo err;
  bind_score d good lo;
  bind_score d actual hi;
  bind_score d alarm err
