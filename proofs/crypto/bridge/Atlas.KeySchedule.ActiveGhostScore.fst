module Atlas.KeySchedule.ActiveGhostScore

open FStar.Real
module D = SSProve.Distribution

// Inspect only the leaves of the sampled law. No total decision procedure
// on arbitrary connection states is needed for a private proof monitor.
let rec expect (#a:Type0) (d:D.dist a) (f:a -> GTot real) : GTot real (decreases d) =
  match d with
  | D.Return x -> f x
  | D.Abort -> 0.0R
  | D.Choice l r -> (expect l f +. expect r f) /. 2.0R
  | D.Weighted w l r -> D.weight_value w *. expect l f +. (1.0R -. D.weight_value w) *. expect r f

unfold let indicator (#a:Type0) (p:a -> GTot bool) (x:a) : GTot real = if p x then 1.0R else 0.0R
unfold let probability (#a:Type0) (d:D.dist a) (p:a -> GTot bool) = expect d (indicator p)

let rec bind (#a #b:Type0) (d:D.dist a) (k:a -> D.dist b) (f:b -> GTot real)
  : Lemma (expect (D.bind d k) f == expect d (fun x -> expect (k x) f)) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> bind l k f; bind r k f

let rec agrees (#a:Type0) (d:D.dist a) (f:a -> GTot real) (g:a -> Tot real)
  : Lemma (requires D.supported d (fun x -> f x == g x))
    (ensures expect d f == D.expect d g) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> agrees l f g; agrees r f g

let rec upper (#a:Type0) (d:D.dist a) (f:a -> GTot real) (c:real{0.0R <=. c})
  : Lemma (requires D.supported d (fun x -> f x <=. c))
    (ensures expect d f <=. c) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> upper l f c; upper r f c

let rec plus (#a:Type0) (d:D.dist a) (f g:a -> GTot real) (c:real{0.0R <=. c})
  : Lemma (requires D.supported d (fun x -> f x <=. g x +. c))
    (ensures expect d f <=. expect d g +. c) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> plus l f g c; plus r f g c

private let weighted_split (p:real{0.0R <=. p /\ p <=. 1.0R}) (a b c e f g:real)
  : Lemma (requires a <=. b +. c /\ e <=. f +. g)
    (ensures p *. a +. (1.0R -. p) *. e <=.
      (p *. b +. (1.0R -. p) *. f) +. (p *. c +. (1.0R -. p) *. g)) = ()

let rec split (#a:Type0) (d:D.dist a) (event alarm:a -> GTot bool)
  : Lemma (probability d event <=. probability d (fun x -> event x && not (alarm x)) +. probability d alarm) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r -> split l event alarm; split r event alarm
  | D.Weighted w l r ->
    split l event alarm; split r event alarm;
    weighted_split (D.weight_value w) (probability l event) (probability l (fun x -> event x && not (alarm x)))
      (probability l alarm) (probability r event) (probability r (fun x -> event x && not (alarm x))) (probability r alarm)
