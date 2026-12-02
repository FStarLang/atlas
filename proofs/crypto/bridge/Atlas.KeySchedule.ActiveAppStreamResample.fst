module Atlas.KeySchedule.ActiveAppStreamResample

// A key stream is a product of uniform words: overwriting one position
// with a fresh uniform word leaves its law unchanged. Hence two distinct
// positions are a uniform pair independently of every other position.

open FStar.Real
module KS = Atlas.KeySchedule.ActiveAppKeyStream
module SL = Atlas.KeySchedule.ActiveAppStreamLaw
module Swap = Atlas.KeySchedule.EntropyFactor
module S = TLS.Secrets
module D = SSProve.Distribution
module List = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

let rec upd (l:list S.secret) (i:nat) (u:S.secret) : list S.secret =
  match l with | [] -> [] | v::t -> if i = 0 then u::t else v :: upd t (i-1) u

let rec upd_length (l:list S.secret) (i:nat) (u:S.secret) :
  Lemma (List.length (upd l i u) == List.length l) =
  match l with | [] -> () | _::t -> if i = 0 then () else upd_length t (i-1) u

let rec upd_same (l:list S.secret) (i:nat) (u:S.secret) :
  Lemma (requires i < List.length l) (ensures SL.at (upd l i u) i == u) =
  match l with | _::t -> if i = 0 then () else upd_same t (i-1) u

let rec upd_other (l:list S.secret) (i:nat) (u:S.secret) (p:nat) :
  Lemma (requires p <> i) (ensures SL.at (upd l i u) p == SL.at l p) =
  match l with | [] -> () | _::t -> if i = 0 || p = 0 then () else upd_other t (i-1) u (p-1)

let fill (h:list S.secret -> Tot real) (l:list S.secret) (i:nat) (u:S.secret) : real = h (upd l i u)
let fresh (h:list S.secret -> Tot real) (i:nat) (l:list S.secret) : real =
  D.expect (S.uniform 256) (fill h l i)

private let head_fresh (h:list S.secret -> Tot real) (v:S.secret) (rest:list S.secret) :
  Lemma (fresh h 0 (v::rest) == D.expect (S.uniform 256) (fun u -> h (u::rest))) =
  D.expect_ext (S.uniform 256) (fill h (v::rest) 0) (fun u -> h (u::rest))

private let tail_fresh (h:list S.secret -> Tot real) (i:pos) (v:S.secret) (rest:list S.secret) :
  Lemma (fresh h i (v::rest) == fresh (fun r -> h (v::r)) (i-1) rest) =
  D.expect_ext (S.uniform 256) (fill h (v::rest) i) (fill (fun r -> h (v::r)) rest (i-1))

let rec resample (m:nat) (i:nat{i < m}) (h:list S.secret -> Tot real) :
  Lemma (ensures D.expect (KS.stream m) h == D.expect (KS.stream m) (fresh h i)) (decreases m) =
  KS.unfold_stream m h; KS.unfold_stream m (fresh h i);
  let lhs (v:S.secret) = D.expect (KS.stream (m-1)) (fun rest -> h (v::rest)) in
  let rhs (v:S.secret) = D.expect (KS.stream (m-1)) (fun rest -> fresh h i (v::rest)) in
  if i = 0 then (
    let g (rest:list S.secret) = D.expect (S.uniform 256) (fun u -> h (u::rest)) in
    let c = D.expect (KS.stream (m-1)) g in
    let each (v:S.secret) : Lemma (rhs v == c) =
      FStar.Classical.forall_intro (head_fresh h v);
      D.expect_ext (KS.stream (m-1)) (fun rest -> fresh h i (v::rest)) g in
    FStar.Classical.forall_intro each;
    D.expect_ext (S.uniform 256) rhs (fun _ -> c);
    SL.constant_uniform c;
    Swap.exchange (S.uniform 256) (KS.stream (m-1)) (fun v rest -> h (v::rest));
    D.expect_ext (S.uniform 256) (fun x -> D.expect (KS.stream (m-1)) ((fun v rest -> h (v::rest)) x)) lhs;
    D.expect_ext (KS.stream (m-1)) (fun y -> D.expect (S.uniform 256) (fun x -> (fun v rest -> h (v::rest)) x y)) g)
  else (
    let each (v:S.secret) : Lemma (lhs v == rhs v) =
      resample (m-1) (i-1) (fun rest -> h (v::rest));
      FStar.Classical.forall_intro (tail_fresh h i v);
      D.expect_ext (KS.stream (m-1)) (fresh (fun rest -> h (v::rest)) (i-1)) (fun rest -> fresh h i (v::rest)) in
    FStar.Classical.forall_intro each;
    D.expect_ext (S.uniform 256) lhs rhs)

// Positions i and j are a uniform pair given everything that ignores them.
let ignores (f:list S.secret -> S.secret -> S.secret -> Tot real) (i:nat) : prop =
  forall l u a b. f (upd l i u) a b == f l a b

let at_pair (f:list S.secret -> S.secret -> S.secret -> Tot real) (i j:nat) (l:list S.secret) : real =
  f l (SL.at l i) (SL.at l j)

let paired (f:list S.secret -> S.secret -> S.secret -> Tot real) (l:list S.secret) : real = SL.pair (f l)

let row (g:S.secret -> S.secret -> Tot real) (u:S.secret) : real = D.expect (S.uniform 256) (g u)
let at_w (g:S.secret -> S.secret -> Tot real) (w:S.secret) (u:S.secret) : real = g u w
let col (g:S.secret -> S.secret -> Tot real) (w:S.secret) : real = D.expect (S.uniform 256) (at_w g w)

let flip (g:S.secret -> S.secret -> Tot real) :
  Lemma (SL.pair g == D.expect (S.uniform 256) (col g)) =
  Swap.exchange (S.uniform 256) (S.uniform 256) g;
  D.expect_ext (S.uniform 256) (fun x -> D.expect (S.uniform 256) (g x)) (row g);
  let pw (y:S.secret) : Lemma (D.expect (S.uniform 256) (fun x -> g x y) == col g y) =
    D.expect_ext (S.uniform 256) (fun x -> g x y) (at_w g y) in
  FStar.Classical.forall_intro pw;
  D.expect_ext (S.uniform 256) (fun y -> D.expect (S.uniform 256) (fun x -> g x y)) (col g);
  let eta (u:S.secret) : Lemma (D.expect (S.uniform 256) (fun w -> g u w) == row g u) =
    D.expect_ext (S.uniform 256) (fun w -> g u w) (g u) in
  FStar.Classical.forall_intro eta;
  D.expect_ext (S.uniform 256) (fun u -> D.expect (S.uniform 256) (fun w -> g u w)) (row g)

let pair_resample (m:nat) (i j:(k:nat{k < m})) (f:list S.secret -> S.secret -> S.secret -> Tot real) :
  Lemma (requires i <> j /\ ignores f i /\ ignores f j)
    (ensures D.expect (KS.stream m) (at_pair f i j) == D.expect (KS.stream m) (paired f)) =
  let h = at_pair f i j in
  resample m i h; resample m j (fresh h i);
  let each (l:list S.secret) : Lemma (KS.long m l ==> fresh (fresh h i) j l == paired f l) =
    if List.length l = m then (
      let inner (w:S.secret) : Lemma (fill (fresh h i) l j w == col (f l) w) =
        let pt (u:S.secret) : Lemma (fill h (upd l j w) i u == f l u w) =
          upd_length l j w; upd_same (upd l j w) i u; upd_other (upd l j w) i u j; upd_same l j w;
          upd_length (upd l j w) i u in
        FStar.Classical.forall_intro pt;
        D.expect_ext (S.uniform 256) (fill h (upd l j w) i) (at_w (f l) w) in
      FStar.Classical.forall_intro inner;
      D.expect_ext (S.uniform 256) (fill (fresh h i) l j) (col (f l));
      flip (f l)) in
  FStar.Classical.forall_intro each;
  KS.stream_length m;
  D.supported_mono (KS.stream m) (KS.long m) (fun l -> fresh (fresh h i) j l == paired f l);
  D.expect_supported_ext (KS.stream m) (fresh (fresh h i) j) (paired f)

let pair_ext (g1 g2:S.secret -> S.secret -> Tot real) :
  Lemma (requires forall u w. g1 u w == g2 u w) (ensures SL.pair g1 == SL.pair g2) =
  flip g1; flip g2;
  let pw (w:S.secret) : Lemma (col g1 w == col g2 w) = D.expect_ext (S.uniform 256) (at_w g1 w) (at_w g2 w) in
  FStar.Classical.forall_intro pw;
  D.expect_ext (S.uniform 256) (col g1) (col g2)
