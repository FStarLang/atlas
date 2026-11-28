module Atlas.KeySchedule.ActiveAppStreamLaw

// Laws of the deferred key stream: distinct positions are independent
// uniform 256-bit words, and the deferred values assigned to hidden
// addresses collide with each other or with a fixed store only with
// probability quadratic in the number of hidden addresses.

open TLS.Types
open FStar.Real
module KS = Atlas.KeySchedule.ActiveAppKeyStream
module T = Atlas.KeySchedule.ActiveAppSealedTable
module Cp = Atlas.KeySchedule.ActiveAppSealedCoupling
module Ref = Atlas.KeySchedule.ActiveAppCollisionReference
module Swap = Atlas.KeySchedule.EntropyFactor
module F = TLS.OutputFunctionality
module H = TLS.Handles
module L = TLS.Log
module K = TLS.Store
module S = TLS.Secrets
module W = SSProve.Word
module D = SSProve.Distribution
module List = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

let pm : real = W.point_mass 256

let uniform_mass () : Lemma (D.mass (S.uniform 256) == 1.0R) = S.uniform_mass 256

private let rec zero (#a:Type0) (d:D.dist a) : Lemma (D.expect d (fun _ -> 0.0R) == 0.0R) (decreases d) =
  match d with | D.Return _ | D.Abort -> () | D.Choice l r | D.Weighted _ l r -> zero l; zero r

private let equal (t k:S.secret) = k = t

private let word_point (t:S.secret) :
  Lemma (D.expect (W.uniform 256) (fun k -> D.indicator (equal t) k) <=. pm) =
  if List.length t = 256 then (
    let target : W.word 256 = t in
    W.uniform_point #256 target;
    D.expect_ext (W.uniform 256) (fun k -> D.indicator (equal t) k)
      (D.indicator (fun (k:W.word 256) -> k = target)))
  else (
    D.expect_ext (W.uniform 256) (fun k -> D.indicator (equal t) k) (fun _ -> 0.0R);
    zero (W.uniform 256); W.point_mass_bounds 256)

let point (t:S.secret) : Lemma (D.expect (S.uniform 256) (D.indicator (equal t)) <=. pm) =
  word_point t;
  D.expect_map_as #(W.word 256) #S.secret (W.uniform 256) (fun k -> k) (D.indicator (equal t))
    (fun k -> D.indicator (equal t) k);
  assert (S.uniform 256 == D.map #(W.word 256) #S.secret (fun k -> k) (W.uniform 256)) by (FStar.Tactics.trefl ())

let ind (b:bool) : real = if b then 1.0R else 0.0R

let rec has_bound (#n:name) (es:list (L.entry n)) :
  Lemma (ensures D.expect (S.uniform 256) (fun v -> ind (T.has v es)) <=. of_int (List.length es) *. pm) (decreases es) =
  let u = S.uniform 256 in
  match es with
  | [] -> D.expect_ext u (fun v -> ind (T.has v es)) (fun _ -> 0.0R); zero u
  | e::t ->
    has_bound t; point e.L.value;
    let a (v:S.secret) = D.indicator (equal e.L.value) v in
    let b (v:S.secret) = ind (T.has v t) in
    D.expect_ext u (D.indicator (equal e.L.value)) a;
    D.expect_add u a b;
    D.supported_all u (fun v -> ind (T.has v es) <=. a v +. b v);
    D.expect_mono u (fun v -> ind (T.has v es)) (fun v -> a v +. b v)

let rec hidden_bound (n:name) (asg:T.assignment) :
  Lemma (ensures D.expect (S.uniform 256) (fun v -> ind (T.hidden_value n asg v)) <=. of_int (List.length asg) *. pm) (decreases asg) =
  let u = S.uniform 256 in
  W.point_mass_bounds 256;
  match asg with
  | [] -> D.expect_ext u (fun v -> ind (T.hidden_value n asg v)) (fun _ -> 0.0R); zero u
  | p::t ->
    hidden_bound n t; point (snd p);
    let a (v:S.secret) = D.indicator (equal (snd p)) v in
    let b (v:S.secret) = ind (T.hidden_value n t v) in
    D.expect_ext u (D.indicator (equal (snd p))) a;
    D.expect_add u a b;
    D.supported_all u (fun v -> ind (T.hidden_value n asg v) <=. a v +. b v);
    D.expect_mono u (fun v -> ind (T.hidden_value n asg v)) (fun v -> a v +. b v)

// Positions of the stream.
let rec at (l:list S.secret) (i:nat) : S.secret =
  match l with | [] -> [] | v::t -> if i = 0 then v else at t (i-1)

let constant_stream (m:nat) (c:real) : Lemma (D.expect (KS.stream m) (fun _ -> c) == c) =
  KS.stream_mass m; Swap.constant (KS.stream m) c

let constant_uniform (c:real) : Lemma (D.expect (S.uniform 256) (fun _ -> c) == c) =
  uniform_mass (); Swap.constant (S.uniform 256) c

let rec at1 (m:nat) (i:nat{i < m}) (g:S.secret -> Tot real) :
  Lemma (ensures D.expect (KS.stream m) (fun l -> g (at l i)) == D.expect (S.uniform 256) g) (decreases m) =
  KS.unfold_stream m (fun l -> g (at l i));
  let inner (v:S.secret) = D.expect (KS.stream (m-1)) (fun rest -> g (at (v::rest) i)) in
  if i = 0 then (
    let each (v:S.secret) : Lemma (inner v == g v) =
      D.expect_ext (KS.stream (m-1)) (fun rest -> g (at (v::rest) i)) (fun _ -> g v);
      constant_stream (m-1) (g v) in
    FStar.Classical.forall_intro each;
    D.expect_ext (S.uniform 256) inner g)
  else (
    let c = D.expect (S.uniform 256) g in
    let each (v:S.secret) : Lemma (inner v == c) =
      D.expect_ext (KS.stream (m-1)) (fun rest -> g (at (v::rest) i)) (fun rest -> g (at rest (i-1)));
      at1 (m-1) (i-1) g in
    FStar.Classical.forall_intro each;
    D.expect_ext (S.uniform 256) inner (fun _ -> c);
    constant_uniform c)

let pair (f:S.secret -> S.secret -> Tot real) : real =
  D.expect (S.uniform 256) (fun u -> D.expect (S.uniform 256) (fun w -> f u w))

let rec at2 (m:nat) (i j:(k:nat{k < m})) (f:S.secret -> S.secret -> Tot real) :
  Lemma (requires i <> j) (ensures D.expect (KS.stream m) (fun l -> f (at l i) (at l j)) == pair f) (decreases m) =
  KS.unfold_stream m (fun l -> f (at l i) (at l j));
  let inner (v:S.secret) = D.expect (KS.stream (m-1)) (fun rest -> f (at (v::rest) i) (at (v::rest) j)) in
  if i = 0 then (
    let each (v:S.secret) : Lemma (inner v == D.expect (S.uniform 256) (fun w -> f v w)) =
      D.expect_ext (KS.stream (m-1)) (fun rest -> f (at (v::rest) i) (at (v::rest) j)) (fun rest -> f v (at rest (j-1)));
      at1 (m-1) (j-1) (fun w -> f v w) in
    FStar.Classical.forall_intro each;
    D.expect_ext (S.uniform 256) inner (fun u -> D.expect (S.uniform 256) (fun w -> f u w)))
  else if j = 0 then (
    let each (v:S.secret) : Lemma (inner v == D.expect (S.uniform 256) (fun u -> f u v)) =
      D.expect_ext (KS.stream (m-1)) (fun rest -> f (at (v::rest) i) (at (v::rest) j)) (fun rest -> f (at rest (i-1)) v);
      at1 (m-1) (i-1) (fun u -> f u v) in
    FStar.Classical.forall_intro each;
    D.expect_ext (S.uniform 256) inner (fun w -> D.expect (S.uniform 256) (fun u -> f u w));
    Swap.exchange (S.uniform 256) (S.uniform 256) (fun u w -> f u w);
    D.expect_ext (S.uniform 256) (fun x -> D.expect (S.uniform 256) ((fun u w -> f u w) x)) (fun u -> D.expect (S.uniform 256) (fun w -> f u w));
    D.expect_ext (S.uniform 256) (fun y -> D.expect (S.uniform 256) (fun x -> (fun u w -> f u w) x y))
      (fun w -> D.expect (S.uniform 256) (fun u -> f u w)))
  else (
    let c = pair f in
    let each (v:S.secret) : Lemma (inner v == c) =
      D.expect_ext (KS.stream (m-1)) (fun rest -> f (at (v::rest) i) (at (v::rest) j)) (fun rest -> f (at rest (i-1)) (at rest (j-1)));
      at2 (m-1) (i-1) (j-1) f in
    FStar.Classical.forall_intro each;
    D.expect_ext (S.uniform 256) inner (fun _ -> c);
    constant_uniform c)

// Collision bound for the deferred assignment.
let below_const (#a:Type0) (d:D.dist a) (f:a -> Tot real) (c:real) :
  Lemma (requires D.mass d == 1.0R /\ (forall x. f x <=. c)) (ensures D.expect d f <=. c) =
  D.supported_all d (fun x -> f x <=. c);
  D.expect_mono d f (fun _ -> c);
  Swap.constant d c

let rec assign_length (hid:list H.output_handle) (l:list S.secret) :
  Lemma (ensures List.length (Cp.assign hid l) <= List.length hid) (decreases hid) =
  match hid with | [] -> () | _::hs -> (match l with | [] -> () | _::vs -> assign_length hs vs)

let dirt (hid:list H.output_handle) (base:F.state) (l:list S.secret) : real =
  ind (not (T.clean (Cp.assign hid l) base))

let budget (k s:nat) : real = of_int (k * (s + k)) *. pm

private let hv (n:name) (hs:list H.output_handle) (v:S.secret) (rest:list S.secret) : real =
  ind (T.hidden_value n (Cp.assign hs rest) v)

private let hv_swap (n:name) (hs:list H.output_handle) (k:nat) :
  Lemma (D.expect (S.uniform 256) (fun v -> D.expect (KS.stream k) (hv n hs v)) <=. of_int (List.length hs) *. pm) =
  Swap.exchange (S.uniform 256) (KS.stream k) (hv n hs);
  let c = of_int (List.length hs) *. pm in
  let each (rest:list S.secret) : Lemma (D.expect (S.uniform 256) (fun v -> hv n hs v rest) <=. c) =
    hidden_bound n (Cp.assign hs rest); assign_length hs rest;
    W.point_mass_bounds 256;
    D.expect_ext (S.uniform 256) (fun v -> hv n hs v rest) (fun v -> ind (T.hidden_value n (Cp.assign hs rest) v)) in
  FStar.Classical.forall_intro each;
  KS.stream_mass k;
  below_const (KS.stream k) (fun rest -> D.expect (S.uniform 256) (fun v -> hv n hs v rest)) c

private let entries_size (base:F.state) (n:name{n = CAT || n = SAT}) :
  Lemma (List.length (base n).log.entries <= Ref.size base) = ()

private let arith (e r p:real) :
  Lemma (requires 0.0R <=. e /\ 0.0R <=. r /\ 0.0R <=. p)
    (ensures e *. p +. r *. p +. (e *. (r +. e)) *. p <=. ((e +. 1.0R) *. (r +. e +. 1.0R)) *. p) =
  assert ((e +. 1.0R) *. (r +. e +. 1.0R) == e *. (r +. e) +. e +. r +. e +. 1.0R);
  assert (e *. p +. r *. p +. (e *. (r +. e)) *. p == (e +. r +. e *. (r +. e)) *. p);
  assert (((e +. 1.0R) *. (r +. e +. 1.0R)) *. p == (e +. r +. e *. (r +. e)) *. p +. (e +. 1.0R) *. p)

#push-options "--z3rlimit 80"
let rec dirty_bound (hid:list H.output_handle) (m:nat) (base:F.state) :
  Lemma (requires forall h. List.mem h hid ==> KS.sealed h)
    (ensures D.expect (KS.stream m) (dirt hid base) <=. budget (List.length hid) (Ref.size base)) (decreases m) =
  W.point_mass_bounds 256;
  let s = Ref.size base in
  match hid with
  | [] ->
    D.expect_ext (KS.stream m) (dirt hid base) (fun _ -> 0.0R); zero (KS.stream m)
  | h::hs ->
    if m = 0 then (
      assert (KS.stream 0 == D.Return []);
      assert (Cp.assign hid [] == [])
    ) else (
      let n = H.name_of h in
      let es = (base n).log.entries in
      let k = List.length hs in
      dirty_bound hs (m-1) base;
      KS.stream_mass (m-1);
      KS.unfold_stream m (dirt hid base);
      let a (v:S.secret) = D.expect (KS.stream (m-1)) (hv n hs v) in
      let b (v:S.secret) = ind (T.has v es) in
      let c = D.expect (KS.stream (m-1)) (dirt hs base) in
      let inner (v:S.secret) = D.expect (KS.stream (m-1)) (fun rest -> dirt hid base (v::rest)) in
      let each (v:S.secret) : Lemma (inner v <=. a v +. b v +. c) =
        let pw (rest:list S.secret) : Lemma (dirt hid base (v::rest) <=. (hv n hs v rest +. b v) +. dirt hs base rest) =
          assert (Cp.assign hid (v::rest) == (h,v) :: Cp.assign hs rest) in
        FStar.Classical.forall_intro pw;
        D.supported_all (KS.stream (m-1)) (fun rest -> dirt hid base (v::rest) <=. (hv n hs v rest +. b v) +. dirt hs base rest);
        D.expect_mono (KS.stream (m-1)) (fun rest -> dirt hid base (v::rest)) (fun rest -> (hv n hs v rest +. b v) +. dirt hs base rest);
        D.expect_add (KS.stream (m-1)) (fun rest -> hv n hs v rest +. b v) (dirt hs base);
        D.expect_add (KS.stream (m-1)) (hv n hs v) (fun _ -> b v);
        constant_stream (m-1) (b v) in
      FStar.Classical.forall_intro each;
      D.supported_all (S.uniform 256) (fun v -> inner v <=. a v +. b v +. c);
      D.expect_mono (S.uniform 256) inner (fun v -> a v +. b v +. c);
      D.expect_add (S.uniform 256) (fun v -> a v +. b v) (fun _ -> c);
      D.expect_add (S.uniform 256) a b;
      constant_uniform c;
      hv_swap n hs (m-1);
      D.expect_ext (S.uniform 256) a (fun v -> D.expect (KS.stream (m-1)) (hv n hs v));
      has_bound es;
      D.expect_ext (S.uniform 256) b (fun v -> ind (T.has v es));
      entries_size base n;
      let ek = of_int k in let es' = of_int (List.length es) in let sr = of_int s in
      assert (es' <=. sr);
      assert (es' *. pm <=. sr *. pm);
      assert (of_int (k * (s + k)) == ek *. (sr +. ek));
      assert (of_int ((k+1) * (s + (k+1))) == (ek +. 1.0R) *. (sr +. ek +. 1.0R));
      arith ek sr pm
    )
#pop-options
