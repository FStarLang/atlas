module Atlas.KeySchedule.Finite

module L = FStar.List.Tot
module S = FStar.Seq
open TLS.Types

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let rec capacity (n:nat) : Tot pos (decreases n) =
  if n = 0 then 1 else 1 + 256 * capacity (n-1)

let rec encode (xs:bytes) : Tot nat (decreases xs) =
  match xs with | [] -> 0 | x::rest -> 1 + x + 256 * encode rest

let rec decode (x:nat) : Tot bytes (decreases x) =
  if x = 0 then [] else (x-1)%256 :: decode ((x-1)/256)

let rec roundtrip (xs:bytes) : Lemma (decode (encode xs) == xs) =
  match xs with | [] -> () | _::rest -> roundtrip rest

let rec bounded (n:nat) (xs:bytes{L.length xs <= n})
  : Lemma (encode xs < capacity n) (decreases n) =
  match xs with | [] -> () | _::rest -> bounded (n-1) rest

// A proof-only finite table turns a bounded ghost specification into a total
// mathematical function. This is not an implementation or extraction strategy.
let tabulate (#a:Type0) (n:nat) (f:bytes -> GTot a) (fallback:a)
  : GTot (g:(bytes -> Tot a){forall xs. L.length xs <= n ==> g xs == f xs}) =
  let contents (i:nat{i < capacity n}) : GTot a = f (decode i) in
  let table = S.init_ghost (capacity n) contents in
  let g (xs:bytes) : Tot a =
    if L.length xs <= n then (
      bounded n xs;
      S.index table (encode xs)
    ) else fallback in
  let agrees (xs:bytes) : Lemma (L.length xs <= n ==> g xs == f xs) =
    if L.length xs <= n then (
      bounded n xs;
      roundtrip xs;
      S.init_ghost_index_ (capacity n) contents (encode xs)
    ) in
  FStar.Classical.forall_intro agrees;
  g

let tabulate2 (#a:Type0) (n m:nat) (f:bytes -> bytes -> GTot a) (fallback:a)
  : GTot (g:(bytes -> bytes -> Tot a){
      forall x y. L.length x <= n /\ L.length y <= m ==> g x y == f x y}) =
  let g = tabulate n (fun x -> tabulate m (f x) fallback) (fun _ -> fallback) in
  let agrees (x y:bytes) : Lemma
      (L.length x <= n /\ L.length y <= m ==> g x y == f x y) = () in
  FStar.Classical.forall_intro (fun x -> FStar.Classical.forall_intro (agrees x));
  g

let tabulate3 (#a:Type0) (n m k:nat) (f:bytes -> bytes -> bytes -> GTot a) (fallback:a)
  : GTot (g:(bytes -> bytes -> bytes -> Tot a){
      forall x y z. L.length x <= n /\ L.length y <= m /\ L.length z <= k ==> g x y z == f x y z}) =
  let g = tabulate n (fun x -> tabulate2 m k (f x) fallback) (fun _ _ -> fallback) in
  let agrees (x y z:bytes) : Lemma
      (L.length x <= n /\ L.length y <= m /\ L.length z <= k ==> g x y z == f x y z) = () in
  FStar.Classical.forall_intro (fun x ->
    FStar.Classical.forall_intro (fun y -> FStar.Classical.forall_intro (agrees x y)));
  g
