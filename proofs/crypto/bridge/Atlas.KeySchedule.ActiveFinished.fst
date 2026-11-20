module Atlas.KeySchedule.ActiveFinished

open FStar.Real
module C = TLS13.Crypto.Spec
module D = SSProve.Distribution
module O = SSProve.Oracle
module G = SSProve.Game
module Q = SSProve.QueryBound
module U = Atlas.KeySchedule.Entropy
module L = FStar.List.Tot

type word = C.digest32
type code (a:Type0) = O.code word (fun _ -> word) a
type candidate = option (word & word)
type table = list (word & word)

let rec get (t:table) (m:word) : Tot (option word) (decreases t) =
  match t with | [] -> None | (k,v)::rest -> if k = m then Some v else get rest m

// Lazy random FUNCTION, not independent samples for repeats.
let entry (m:word) (t:table) (v:word) : word & table = v,(m,v)::t

let rf (m:word) (t:table) : D.dist (word & table) =
  match get t m with
  | Some v -> D.Return (v,t)
  | None -> D.map (entry m t) (U.sample 32)

let rf_new (m:word) (t:table) (score:(word & table) -> real) (f:word -> real)
  : Lemma (requires get t m == None /\ (forall v. score (entry m t v) == f v))
    (ensures D.expect (rf m t) score == D.expect (U.sample 32) f) =
  D.expect_map_as (U.sample 32) (entry m t) score f

let compare_tag (v w:word) : code bool = O.Ret (w = v)

let rec distinguish (p:code candidate) (asked:list word) : Tot (code bool) (decreases p) =
  match p with
  | O.Fail | O.Ret None -> O.Ret false
  | O.Ret (Some (m,v)) -> if L.mem m asked then O.Ret false
    else O.Call m (compare_tag v)
  | O.Call m k -> O.Call m (fun v -> distinguish (k v) (m::asked))
  | O.Flip l r -> O.Flip (distinguish l asked) (distinguish r asked)
  | O.Choose w l r -> O.Choose w (distinguish l asked) (distinguish r asked)

let rec queries (p:code candidate) (asked:list word) (q:nat)
  : Lemma (requires Q.bounded p q) (ensures Q.bounded (distinguish p asked) (q+1)) (decreases p) =
  match p with
  | O.Call m k -> FStar.Classical.forall_intro (fun v -> queries (k v) (m::asked) (q-1))
  | O.Flip l r | O.Choose _ l r -> queries l asked q; queries r asked q
  | _ -> ()

let hit (#s:Type0) (x:bool & s) : real = if fst x then 1.0R else 0.0R
unfold let point = SSProve.Word.point_mass 256
let covers (t:table) (asked:list word) : prop =
  forall m. Some? (get t m) ==> L.mem m asked

private let average (f:word -> real)
  : Lemma (requires forall v. f v <=. point) (ensures D.expect (U.sample 32) f <=. point) =
  U.normalized 32;
  D.supported_all (U.sample 32) (fun v -> f v <=. point);
  D.expect_mono (U.sample 32) f (fun _ -> point);
  D.expect_scale (U.sample 32) point (fun _ -> 1.0R);
  D.expect_ext (U.sample 32) (fun _ -> point *. 1.0R) (fun _ -> point)

let rec guessing (p:code candidate) (asked:list word) (t:table)
  : Lemma (requires covers t asked)
    (ensures D.expect (O.run (distinguish p asked) rf t) hit <=. point) (decreases p) =
  SSProve.Word.point_mass_bounds 256;
  match p with
  | O.Fail | O.Ret None -> ()
  | O.Ret (Some (m,v)) ->
    if not (L.mem m asked) then (
      assert (get t m == None);
      assert_norm (distinguish (O.Ret (Some (m,v))) asked ==
        (if L.mem m asked then O.Ret false else O.Call m (compare_tag v)));
      assert (distinguish p asked == O.Call m (compare_tag v));
      calc (==) {
        D.expect (O.run (O.Call m (compare_tag v)) rf t) hit;
        == {O.run_call #word #(fun _ -> word) #bool #table m (compare_tag v) rf t hit}
        D.expect (rf m t) (fun ys -> D.expect (O.run (compare_tag v (fst ys)) rf (snd ys)) hit);
        == {rf_new m t (fun ys -> D.expect (O.run (compare_tag v (fst ys)) rf (snd ys)) hit)
              (D.indicator #word (fun (w:word) -> w = v))}
        D.probability #word (U.sample 32) (fun (w:word) -> w = v);
        == {U.uniform_point 32 v;
            D.expect_ext (U.sample 32) (D.indicator #word (fun w -> w = v))
              (D.indicator #(TLS13.Bytes.bytes_of_len 32)
                (fun w -> Prims.op_Equals #(TLS13.Bytes.bytes_of_len 32) w v))}
        point;
      }
    )
  | O.Flip l r -> guessing l asked t; guessing r asked t
  | O.Choose w l r ->
    guessing l asked t; guessing r asked t;
    assert (0.0R <=. D.weight_value w /\ D.weight_value w <=. 1.0R)
  | O.Call m k ->
    assert_norm (distinguish (O.Call m k) asked == O.Call m (fun v -> distinguish (k v) (m::asked)));
    O.run_call m (fun v -> distinguish (k v) (m::asked)) rf t hit;
    match get t m with
    | Some v -> guessing (k v) (m::asked) t
    | None ->
      let aux v : Lemma (D.expect (O.run (distinguish (k v) (m::asked)) rf ((m,v)::t)) hit <=. point) =
        guessing (k v) (m::asked) ((m,v)::t) in
      FStar.Classical.forall_intro aux;
      average (fun v -> D.expect (O.run (distinguish (k v) (m::asked)) rf ((m,v)::t)) hit);
      rf_new m t
        (fun ys -> D.expect (O.run (distinguish (k (fst ys)) (m::asked)) rf (snd ys)) hit)
        (fun v -> D.expect (O.run (distinguish (k v) (m::asked)) rf ((m,v)::t)) hit)

type mac = word -> word -> word
unfold let realizes (f:mac) : prop = forall (k m:word). f k m == C.hmac_sha256 k m

let concrete () : GTot (f:mac{realizes f}) =
  let table = Atlas.KeySchedule.Finite.tabulate2 32 32
    (fun k m -> C.hmac_sha256 (Atlas.KeySchedule.Encoding.to_bytes k) (Atlas.KeySchedule.Encoding.to_bytes m))
    (TLS13.Bytes.zeros 32) in
  let f (k m:word) = table (Atlas.KeySchedule.Encoding.from_bytes k) (Atlas.KeySchedule.Encoding.from_bytes m) in
  let eq (k m:word) : Lemma (f k m == C.hmac_sha256 k m) =
    Atlas.KeySchedule.Encoding.bytes_inverse k; Atlas.KeySchedule.Encoding.bytes_inverse m in
  FStar.Classical.forall_intro (fun k -> FStar.Classical.forall_intro (eq k));
  f

let mac_game (f:mac) (p:code bool) =
  D.expect (U.sample 32) (fun key -> D.expect (O.run p (fun m () -> D.Return (f key m,())) ()) hit)
let mac_game_eq (f:mac) (p:code bool) (score:word -> real)
  : Lemma (requires forall key. score key == D.expect (O.run p (fun m () -> D.Return (f key m,())) ()) hit)
    (ensures D.expect (U.sample 32) score == mac_game f p) =
  D.expect_ext (U.sample 32) score (fun key -> D.expect (O.run p (fun m () -> D.Return (f key m,())) ()) hit)
let random_game (p:code bool) = D.expect (O.run p rf []) hit
let prf (f:mac) (q:nat) (eps:real) : prop =
  forall (p:code bool). Q.bounded p q ==> G.gap_le (mac_game f p) (random_game p) eps

let security (f:mac{realizes f}) (q:nat) (p:code candidate{Q.bounded p q}) (eps:real)
  : Lemma (requires prf f (q+1) eps)
    (ensures mac_game f (distinguish p []) <=. eps +. point) =
  queries p [] q;
  guessing p [] []
