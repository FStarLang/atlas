module Atlas.KeySchedule.Entropy

open FStar.Real
module B = TLS13.Bytes
module D = SSProve.Distribution
module W = SSProve.Word
module E = Atlas.KeySchedule.Encoding

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let normalized n =
  W.uniform_mass (8*n);
  D.expect_map #(W.word (8*n)) #(B.bytes_of_len n)
    (W.uniform (8*n)) (fun bits -> E.decode bits) (fun _ -> 1.0R)

let uniform_point n target =
  let same (bits:W.word (8*n)) : Lemma
      ((E.decode bits = target) == (bits = E.encode target)) =
    E.encode_decode bits;
    E.decode_encode target in
  FStar.Classical.forall_intro same;
  D.expect_map #(W.word (8*n)) #(B.bytes_of_len n)
    (W.uniform (8*n)) (fun bits -> E.decode bits) (D.indicator (fun bytes -> bytes = target));
  D.expect_ext (W.uniform (8*n))
    (fun bits -> D.indicator (fun bytes -> bytes = target) (E.decode bits))
    (D.indicator (fun bits -> bits = E.encode target));
  W.uniform_point (E.encode target)

let independent_joint_expectation n m test =
  let continuation = fun x -> D.map (fun y -> x,y) (sample m) in
  let paired = fun (x,y) -> test x y in
  let inner (x:B.bytes_of_len n) : Lemma
    (D.expect (continuation x) paired == D.expect (sample m) (test x)) =
    D.expect_map (sample m) (fun y -> x,y) paired;
    D.expect_ext (sample m) (fun y -> paired (x,y)) (test x) in
  FStar.Classical.forall_intro inner;
  D.expect_bind (sample n) continuation paired;
  D.expect_ext (sample n)
    (fun x -> D.expect (continuation x) paired)
    (fun x -> D.expect (sample m) (test x))

let independent_expectation n m left right =
  let continuation = fun x -> D.map (fun y -> x,y) (sample m) in
  let test = fun pair -> left (fst pair) *. right (snd pair) in
  let inner (x:B.bytes_of_len n) : Lemma
      (D.expect (continuation x) test == left x *. D.expect (sample m) right) =
    D.expect_map (sample m) (fun y -> x,y) test;
    D.expect_ext (sample m) (fun y -> test (x,y)) (fun y -> left x *. right y);
    D.expect_scale (sample m) (left x) right in
  FStar.Classical.forall_intro inner;
  D.expect_bind (sample n) continuation test;
  D.expect_ext (sample n)
    (fun x -> D.expect (continuation x) test)
    (fun x -> D.expect (sample m) right *. left x);
  D.expect_scale (sample n) (D.expect (sample m) right) left

let attempt_normalized n failure =
  normalized n;
  D.expect_map (sample n) (fun bytes -> Some bytes) (fun _ -> 1.0R)

let failure_probability n failure =
  let test = D.indicator (fun result -> None? result) in
  D.expect_map (sample n) (fun bytes -> Some bytes) test;
  D.expect_ext (sample n) (fun bytes -> test (Some bytes)) (fun _ -> 0.0R);
  D.expect_scale (sample n) 0.0R (fun _ -> 1.0R)

let success_point n failure target =
  let test = D.indicator (fun result -> result = Some target) in
  D.expect_map (sample n) (fun bytes -> Some bytes) test;
  D.expect_ext (sample n) (fun bytes -> test (Some bytes))
    (D.indicator (fun bytes -> bytes = target));
  uniform_point n target
