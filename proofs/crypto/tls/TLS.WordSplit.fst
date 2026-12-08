module TLS.WordSplit

(* A uniform word of length a+b is the concatenation of independent
   uniform words of lengths a and b.  This is the bit-level fact behind
   splitting uniformly sampled key material (e.g. 96 = 64 || 32 bytes,
   i.e. 768 = 512 ++ 256 bits). *)

open FStar.Real
module D = SSProve.Distribution
module L = FStar.List.Tot
module W = SSProve.Word

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

let append_word (#a #b:nat) (l:W.word a) (r:W.word b) : W.word (a+b) =
  L.append_length l r;
  L.append l r

let split_test (a b:nat) (f:W.word (a+b) -> Tot real) (l:W.word a) (r:W.word b) : real =
  f (append_word #a #b l r)

let inner (a b:nat) (f:W.word (a+b) -> Tot real) (l:W.word a) : real =
  D.expect (W.uniform b) (split_test a b f l)

let cons_test (n:pos) (bit:bool) (f:W.word n -> Tot real) (xs:W.word (n-1)) : real =
  f (bit::xs)

let uniform_append_zero (b:nat) (f:W.word (0+b) -> Tot real)
  : Lemma (D.expect (W.uniform (0+b)) f == D.expect (W.uniform 0) (inner 0 b f))
  = assert (W.uniform 0 == D.Return []);
    assert (D.expect (W.uniform 0) (inner 0 b f) == inner 0 b f []);
    D.expect_ext (W.uniform b) f (split_test 0 b f [])

let rec uniform_append (a b:nat) (f:W.word (a+b) -> Tot real)
  : Lemma (ensures D.expect (W.uniform (a+b)) f == D.expect (W.uniform a) (inner a b f))
      (decreases a)
  = if a = 0 then uniform_append_zero b f
    else begin
      let n = a + b in
      W.uniform_step n f;
      W.uniform_step a (inner a b f);
      D.expect_ext (W.uniform (n-1)) (fun xs -> f (false::xs)) (cons_test n false f);
      D.expect_ext (W.uniform (n-1)) (fun xs -> f (true::xs)) (cons_test n true f);
      D.expect_ext (W.uniform (a-1)) (fun xs -> inner a b f (false::xs)) (cons_test a false (inner a b f));
      D.expect_ext (W.uniform (a-1)) (fun xs -> inner a b f (true::xs)) (cons_test a true (inner a b f));
      let side (bit:bool) : Lemma
          (D.expect (W.uniform (n-1)) (cons_test n bit f) ==
           D.expect (W.uniform (a-1)) (cons_test a bit (inner a b f)))
        = let g : W.word ((a-1)+b) -> Tot real = cons_test n bit f in
          uniform_append (a-1) b g;
          let per (xs:W.word (a-1)) : Lemma (inner (a-1) b g xs == cons_test a bit (inner a b f) xs)
            = D.expect_ext (W.uniform b) (split_test (a-1) b g xs) (split_test a b f (bit::xs)) in
          FStar.Classical.forall_intro per;
          D.expect_ext (W.uniform (a-1)) (inner (a-1) b g) (cons_test a bit (inner a b f)) in
      side false;
      side true
    end
