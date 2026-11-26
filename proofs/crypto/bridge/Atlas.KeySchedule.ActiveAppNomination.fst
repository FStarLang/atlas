module Atlas.KeySchedule.ActiveAppNomination

open FStar.Real
module D = SSProve.Distribution
module N = Atlas.KeySchedule.ActiveHandshake
module H = Atlas.KeySchedule.ActiveKeyAuthenticationHop
module F = Atlas.KeySchedule.TerminalFilter

// Keep the mass of eligible nominations, not a law conditioned on finding one.
let selected (#s:Type0) (a:N.adversary) (ideal:bool) (w:N.world s) (i:N.sid) : D.dist bool =
  if Some? (N.nominated_keys w i) then N.answer a.distinguish ideal w i else D.Return false

let terminal (#s:Type0) (a:N.adversary) (ideal:bool) (w:N.world s) : D.dist bool =
  if w.bad then D.Return false else
  D.bind (a.nominate w.public_log) (selected a ideal w)

let run (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (ideal:bool) =
  D.bind (N.real b k a.act) (terminal a ideal)

let at (#s #t:Type0) (b:N.limits) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (ideal:bool) (z:N.setup s) =
  let (|pub,k|) = z in D.bind coins (fun rho -> run b k (f pub rho) ideal)

let experiment (#s #t:Type0) (b:N.limits) (setup:N.law (N.setup s)) (coins:N.law t)
  (f:N.public_setup -> t -> N.adversary) (ideal:bool) = D.bind setup (at b coins f ideal)

private let cancels (l r l' r':D.dist bool) = F.win l -. F.win r == F.win l' -. F.win r'

private let blend (p x y a b c d e f g h:real) :
  Lemma (requires a -. b == c -. d /\ e -. f == g -. h /\ x == p /\ y == 1.0R -. p)
    (ensures (x *. a +. y *. e) -. (x *. b +. y *. f) == (x *. c +. y *. g) -. (x *. d +. y *. h)) = ()

private let rec mix (#s:Type0) (d:D.dist s) (l r l' r':s -> D.dist bool) :
  Lemma (requires forall x. cancels (l x) (r x) (l' x) (r' x))
    (ensures cancels (D.bind d l) (D.bind d r) (D.bind d l') (D.bind d r')) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice x y -> mix x l r l' r'; mix y l r l' r'
  | D.Weighted w x y -> mix x l r l' r'; mix y l r l' r';
    let p = D.weight_value w in blend p p (1.0R -. p)
      (F.win (D.bind x l)) (F.win (D.bind x r)) (F.win (D.bind x l')) (F.win (D.bind x r'))
      (F.win (D.bind y l)) (F.win (D.bind y r)) (F.win (D.bind y l')) (F.win (D.bind y r'))

private let good (#s:Type0) (a:N.adversary) (ideal:bool) (w:N.world s) =
  if w.bad then D.Return false else N.terminal a.nominate a.distinguish ideal w

private let world (#s:Type0) (a:N.adversary) (w:N.world s) :
  Lemma (cancels (good a false w) (good a true w) (terminal a false w) (terminal a true w)) =
  if not w.bad then (
    let one (i:N.sid) : Lemma (cancels (N.answer a.distinguish false w i) (N.answer a.distinguish true w i)
      (selected a false w i) (selected a true w i)) = match N.nominated_keys w i with | Some _ | None -> () in
    FStar.Classical.forall_intro one; mix (a.nominate w.public_log)
      (N.answer a.distinguish false w) (N.answer a.distinguish true w) (selected a false w) (selected a true w))

private let chosen (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) :
  Lemma (cancels (H.filtered b k a false) (H.filtered b k a true) (run b k a false) (run b k a true)) =
  FStar.Classical.forall_intro (world #s a);
  mix (N.real b k a.act) (good a false) (good a true) (terminal a false) (terminal a true);
  let eq bit : Lemma (H.filtered b k a bit == D.bind (N.real b k a.act) (good a bit)) =
    assert (H.filtered b k a bit == D.bind (N.real b k a.act) (good a bit)) by (FStar.Tactics.trefl ()) in
  eq false; eq true

let exact (#s #t:Type0) (b:N.limits) (setup:N.law (N.setup s)) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) :
  Lemma (F.win (H.filtered_experiment b setup coins f false) -. F.win (H.filtered_experiment b setup coins f true) ==
    F.win (experiment b setup coins f false) -. F.win (experiment b setup coins f true)) =
  let one (z:N.setup s) : Lemma (cancels (H.good_at b coins f false z) (H.good_at b coins f true z) (at b coins f false z) (at b coins f true z)) =
    let (|pub,k|) = z in
    let eq bit : Lemma (H.good_at b coins f bit z == D.bind coins (fun rho -> H.filtered b k (f pub rho) bit) /\
      at b coins f bit z == D.bind coins (fun rho -> run b k (f pub rho) bit)) =
      assert (H.good_at b coins f bit (|pub,k|) == D.bind coins (fun rho -> H.filtered b k (f pub rho) bit)) by (FStar.Tactics.trefl ());
      assert (at b coins f bit (|pub,k|) == D.bind coins (fun rho -> run b k (f pub rho) bit)) by (FStar.Tactics.trefl ()) in
    eq false; eq true;
    FStar.Classical.forall_intro (fun rho -> chosen b k (f pub rho));
    mix coins (fun rho -> H.filtered b k (f pub rho) false) (fun rho -> H.filtered b k (f pub rho) true)
      (fun rho -> run b k (f pub rho) false) (fun rho -> run b k (f pub rho) true) in
  FStar.Classical.forall_intro one; mix setup (H.good_at b coins f false) (H.good_at b coins f true) (at b coins f false) (at b coins f true)
