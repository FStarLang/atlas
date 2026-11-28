module Atlas.KeySchedule.ActiveAppSealedSecrecy

// Joint secrecy of a nominated pair of fresh application keys against any
// program that never reads sealed application addresses. The nominee can
// depend on the whole execution. Deferring honest sealed draws to a key
// stream and erasing them gives an execution that never looks at the
// stream; the nominated keys are then two distinct positions of a uniform
// stream unless a deferred value collides with the erased store.

open TLS.Types
open FStar.Real
module KS = Atlas.KeySchedule.ActiveAppKeyStream
module T = Atlas.KeySchedule.ActiveAppSealedTable
module Cp = Atlas.KeySchedule.ActiveAppSealedCoupling
module SL = Atlas.KeySchedule.ActiveAppStreamLaw
module Ref = Atlas.KeySchedule.ActiveAppCollisionReference
module Pair = Atlas.KeySchedule.ActiveAppFreshPair
module Budget = Atlas.KeySchedule.ActiveAppReportBudget
module Swap = Atlas.KeySchedule.EntropyFactor
module A = Atlas.KeySchedule.ActiveAppInstall
module AH = Atlas.KeySchedule.ActiveHandshake
module X = Atlas.KeySchedule.Encoding
module U = Atlas.KeySchedule.Entropy
module C = TLS13.Crypto.Spec
module F = TLS.OutputFunctionality
module K = TLS.Store
module H = TLS.Handles
module L = TLS.Log
module S = TLS.Secrets
module W = SSProve.Word
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module Ho = SSProve.Hoare
module Q = SSProve.QueryBound
module G = SSProve.Game
module List = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

// The erased execution keeps no honest key at a sealed address, only
// sealed hidden addresses, and grows by at most one entry per query.
let zok (z:Cp.zstate) : prop = Cp.lonely (fst z) /\ (forall h. List.mem h (snd z) ==> KS.sealed h)
let measure (z:Cp.zstate) : nat = List.length (snd z) + Ref.size (fst z)

let grown (z:Cp.zstate) (z':Cp.zstate) : prop =
  zok z' /\ measure z' <= measure z + 1 /\ List.length (snd z') <= List.length (snd z) + 1

let grows (#r:Type0) (z:Cp.zstate) (_:r) (z':Cp.zstate) : prop = grown z z'

let small (#r:Type0) (base:F.state) (_:r) (u:F.state) : prop = Cp.lonely u /\ Ref.size u <= Ref.size base + 1

let out (#r:Type0) (base:F.state) (x:E.result (r & F.state)) : prop = Ho.outcome #r (small base) x

private let issue_ok (base:F.state) (h:H.output_handle) (hon:bool) (v:S.secret) :
  Lemma (requires Cp.lonely base /\ (hon /\ KS.sealed h ==> not (KS.vacant h base)))
    (ensures D.supported (F.issue h hon v base)
      (out #unit base)) =
  FStar.Classical.forall_intro (Ref.insert_size base h hon);
  assert (Ref.size (F.put base (H.name_of h) (base (H.name_of h))) == Ref.size base);
  Ref.issue_rule base h hon v (fun u -> Cp.lonely u /\ Ref.size u <= Ref.size base + 1);
  D.supported_mono (F.issue h hon v base) (Ho.outcome #unit (fun _ u -> Cp.lonely u /\ Ref.size u <= Ref.size base + 1))
    (out #unit base)

private let carried_ok (#r:Type0) (z:Cp.zstate) (d:D.dist (E.result (r & F.state))) :
  Lemma (requires zok z /\ D.supported d (out #r (fst z)))
    (ensures D.supported (Cp.zcarry (snd z) d) (Ho.outcome #r (grows z))) =
  let post = Ho.outcome #r (grows z) in
  assert (Cp.zcarry (snd z) d == D.map (Cp.zkeep (snd z)) d) by (FStar.Tactics.trefl ());
  D.supported_mono d (out #r (fst z))
    (fun x -> post (Cp.zkeep (snd z) x));
  D.supported_map d (Cp.zkeep (snd z)) post

#push-options "--z3rlimit 60"
let zsingle (q:F.request) (z:Cp.zstate) :
  Lemma (requires zok z) (ensures D.supported (Cp.zstep q z) (Ho.outcome #(F.response q) (grows z))) =
  let base = fst z in let hid = snd z in
  match q as q' returns squash (D.supported (Cp.zstep q' z) (Ho.outcome #(F.response q') (grows z))) with
  | F.Fresh h ->
    if List.mem h hid then ()
    else if KS.sealed h && KS.vacant h base then (
      List.append_length hid [h]; List.append_mem_forall hid [h])
    else (match H.algorithm h with
      | None -> ()
      | Some a -> issue_ok base h true (S.zeros (S.width a)); carried_ok #unit z (F.issue h true (S.zeros (S.width a)) base))
  | F.Chosen h v ->
    if List.mem h hid then ()
    else (issue_ok base h false v; carried_ok #unit z (F.issue h false v base))
  | F.Read h ->
    if List.mem h hid then ()
    else (
      let d = K.get h (base (H.name_of h)) in
      let wrap (v:K.tagged & bool) = E.Normal (v,base) in
      let post = out #(K.tagged & bool) base in
      D.supported_all d (fun v -> post (wrap v)); D.supported_map d wrap post;
      carried_ok z (D.map wrap d))
#pop-options

let zbelow (#a:Type0) (l1 l2:nat) (_:a) (z:Cp.zstate) : prop =
  zok z /\ measure z <= l1 /\ List.length (snd z) <= l2

let rec zbounded (#a:Type0) (code:KS.program a) (fuel l1 l2:nat) (z:Cp.zstate) :
  Lemma (requires Q.bounded code fuel /\ zok z /\ measure z + fuel <= l1 /\ List.length (snd z) + fuel <= l2)
    (ensures Ho.wp code Cp.zstep (zbelow l1 l2) z) (decreases code) =
  match code with | O.Ret _ | O.Fail -> ()
  | O.Choose _ l r | O.Flip l r -> zbounded l fuel l1 l2 z; zbounded r fuel l1 l2 z
  | O.Call q k ->
    assert (Q.bounded (O.Call q k) fuel == (if fuel = 0 then False else forall v. Q.bounded (k v) (fuel-1))) by (FStar.Tactics.trefl ());
    let inv = Ho.outcome #(F.response q) (grows z) in
    let post = Ho.outcome #(F.response q) (fun v z' -> Ho.wp (k v) Cp.zstep (zbelow l1 l2) z') in
    let each (x:E.result (F.response q & Cp.zstate){inv x}) : Lemma (post x) =
      match x with | E.Win -> () | E.Normal (v,z') -> zbounded (k v) (fuel-1) l1 l2 z' in
    FStar.Classical.forall_intro each; zsingle q z; D.supported_mono (Cp.zstep q z) inv post;
    Ho.wp_call q k Cp.zstep (zbelow l1 l2) z

// Reading an application address of the stream store through the erased
// store and the deferred assignment.
let rec hval (asg:T.assignment) (j:H.output_handle) : option S.secret =
  match asg with | [] -> None | p::t -> if fst p = j then Some (snd p) else hval t j

let rec hval_mem (asg:T.assignment) (j:H.output_handle) :
  Lemma (requires T.hides asg j) (ensures Some? (hval asg j) /\ List.mem (j,Some?.v (hval asg j)) asg) (decreases asg) =
  match asg with | [] -> () | p::t -> if fst p = j then () else hval_mem t j

let decode (v:S.secret) : option C.secret = if List.length v = 256 then Some (X.decode v) else None

let zread (asg:T.assignment) (base:F.state) (c:A.app_handle) : option C.secret =
  if T.hides asg c then (match hval asg c with | Some v -> decode v | None -> None) else Pair.read c base

let read_agree (asg:T.assignment) (db base:F.state) (c:A.app_handle) :
  Lemma (requires T.table asg db base) (ensures Pair.read c db == zread asg base c) =
  let n = H.name_of c in
  if T.hides asg c then (
    hval_mem asg c;
    let v = Some?.v (hval asg c) in
    assert (T.row asg n (db n) (base n));
    assert (List.mem (c,v) asg /\ H.name_of (fst (c,v)) == n))
  else T.queries asg n (db n) (base n) c

// Scores. The nominee is chosen by the program; the random side replaces
// the distinguisher's test by its value on a uniform pair.
type pick (r:Type0) = r -> option (Pair.client & Pair.server & Pair.test)

let sobs (random:bool) (t:Pair.test) (rc rs:option C.secret) : real =
  match rc,rs with
  | Some ck,Some sk -> if random then Pair.uniform t else t {AH.client_app=ck;server_app=sk}
  | _ -> 0.0R

let score (#r:Type0) (p:pick r) (random:bool) (z:E.result (r & F.state)) : real =
  match z with
  | E.Win -> 0.0R
  | E.Normal (x,db) -> (match p x with | None -> 0.0R | Some (c,s,t) -> sobs random t (Pair.read c db) (Pair.read s db))

let zscore (#r:Type0) (p:pick r) (random:bool) (l0:list S.secret) (z:E.result (r & Cp.zstate)) : real =
  match z with
  | E.Win -> 0.0R
  | E.Normal (x,(base,hid)) -> (match p x with | None -> 0.0R
    | Some (c,s,t) -> let asg = Cp.assign hid l0 in sobs random t (zread asg base c) (zread asg base s))

let agreement (#r:Type0) (p:pick r) (random:bool) (l0:list S.secret) :
  Lemma (Cp.agrees l0 0 (KS.lift (score p random)) (zscore p random l0)) =
  let each (v:r) (s:KS.sstate) (z:Cp.zstate) :
    Lemma (requires Cp.rel l0 s z /\ Cp.clean l0 z)
      (ensures KS.lift (score p random) (E.Normal (v,s)) == zscore p random l0 (E.Normal (v,z))) =
      match p v with
      | None -> ()
      | Some (c,sv,t) ->
        read_agree (Cp.assign (snd z) l0) (fst s) (fst z) c;
        read_agree (Cp.assign (snd z) l0) (fst s) (fst z) sv in
  FStar.Classical.forall_intro_3 (fun v s z -> FStar.Classical.move_requires (each v s) z)

// Positions of hidden addresses.
let rec index (x:H.output_handle) (l:list H.output_handle) : nat =
  match l with | [] -> 0 | y::t -> if y = x then 0 else 1 + index x t

let rec index_bound (x:H.output_handle) (l:list H.output_handle) :
  Lemma (requires List.mem x l) (ensures index x l < List.length l) =
  match l with | [] -> () | y::t -> if y = x then () else index_bound x t

let rec index_inj (x y:H.output_handle) (l:list H.output_handle) :
  Lemma (requires List.mem x l /\ List.mem y l /\ index x l == index y l) (ensures x == y) =
  match l with | [] -> () | h::t -> if h = x || h = y then () else index_inj x y t

let rec hval_at (hid:list H.output_handle) (l:list S.secret) (c:H.output_handle) :
  Lemma (requires List.length hid <= List.length l /\ List.mem c hid)
    (ensures hval (Cp.assign hid l) c == Some (SL.at l (index c hid))) (decreases hid) =
  match hid with
  | h::hs -> (match l with | v::vs -> if h = c then () else hval_at hs vs c)

// Values of the test on a pair of stream words.
let ob (random:bool) (t:Pair.test) (u w:S.secret) : real = sobs random t (decode u) (decode w)

private let uniform_bounds (t:Pair.test) : Lemma (0.0R <=. Pair.uniform t /\ Pair.uniform t <=. 1.0R) =
  let each (ck:C.secret) : Lemma (0.0R <=. Pair.outer t ck /\ Pair.outer t ck <=. 1.0R) =
    D.expect_bounds (U.sample 32) (Pair.right t ck) in
  FStar.Classical.forall_intro each; D.expect_bounds (U.sample 32) (Pair.outer t)

let ob_bounds (random:bool) (t:Pair.test) (u w:S.secret) : Lemma (0.0R <=. ob random t u w /\ ob random t u w <=. 1.0R) =
  uniform_bounds t

let konst (c:real) (_:C.secret) : real = c

private let sample_constant (c:real) : Lemma (D.expect (U.sample 32) (konst c) == c) =
  U.normalized 32; Swap.constant (U.sample 32) c;
  D.expect_ext (U.sample 32) (konst c) (fun _ -> c)

private let ob_inner (random:bool) (t:Pair.test) (u:W.word 256) :
  Lemma (D.expect (S.uniform 256) (ob random t u) ==
    (if random then Pair.uniform t else Pair.outer t (X.decode u))) =
  if random then (
    Pair.decoded (ob random t u) (konst (Pair.uniform t));
    sample_constant (Pair.uniform t))
  else Pair.decoded (ob random t u) (Pair.right t (X.decode u))

let pinner (random:bool) (t:Pair.test) (u:S.secret) : real = D.expect (S.uniform 256) (fun w -> ob random t u w)

let ob_pair (random:bool) (t:Pair.test) : Lemma (SL.pair (ob random t) == Pair.uniform t) =
  let inner = pinner random t in
  assert (SL.pair (ob random t) == D.expect (S.uniform 256) (pinner random t)) by
    (FStar.Tactics.norm [delta_only [`%SL.pair; `%pinner]; iota; zeta]; FStar.Tactics.trefl ());
  let each (u:W.word 256) : Lemma (inner u == (if random then Pair.uniform t else Pair.outer t (X.decode u))) =
    ob_inner random t u;
    D.expect_ext (S.uniform 256) (fun w -> ob random t u w) (ob random t u) in
  FStar.Classical.forall_intro each;
  if random then (
    Pair.decoded inner (konst (Pair.uniform t));
    sample_constant (Pair.uniform t))
  else Pair.decoded inner (Pair.outer t)

// For a fixed erased outcome, the two sides agree on average over the
// stream, before the collision guard.
let zgl (#r:Type0) (p:pick r) (random:bool) (z:E.result (r & Cp.zstate)) (l:list S.secret) : real = zscore p random l z

let unguarded (#r:Type0) (p:pick r) (m:nat) (x:r) (base:F.state) (hid:list H.output_handle) :
  Lemma (requires zok (base,hid) /\ List.length hid <= m)
    (ensures D.expect (KS.stream m) (zgl p false (E.Normal (x,(base,hid)))) ==
      D.expect (KS.stream m) (zgl p true (E.Normal (x,(base,hid))))) =
  let z = E.Normal (x,(base,hid)) in
  KS.stream_length m;
  match p x with
  | None ->
    D.expect_ext (KS.stream m) (zgl p false z) (zgl p true z)
  | Some (c,s,t) ->
    if List.mem c hid && List.mem s hid then (
      let i = index c hid in let j = index s hid in
      index_bound c hid; index_bound s hid;
      (if i = j then index_inj c s hid);
      let same (random:bool) (l:list S.secret) : Lemma (KS.long m l ==> zgl p random z l == ob random t (SL.at l i) (SL.at l j)) =
        if List.length l = m then (
          Cp.hides_assign hid l c; Cp.hides_assign hid l s;
          hval_at hid l c; hval_at hid l s) in
      let side (random:bool) : Lemma (D.expect (KS.stream m) (zgl p random z) == Pair.uniform t) =
        FStar.Classical.forall_intro (same random);
        D.supported_mono (KS.stream m) (KS.long m) (fun l -> zgl p random z l == ob random t (SL.at l i) (SL.at l j));
        D.expect_supported_ext (KS.stream m) (zgl p random z) (fun l -> ob random t (SL.at l i) (SL.at l j));
        SL.at2 m i j (ob random t); ob_pair random t in
      side false; side true)
    else (
      let none (random:bool) (l:list S.secret) : Lemma (KS.long m l ==> zgl p random z l == 0.0R) =
        if List.length l = m then (
          Cp.hides_assign hid l c; Cp.hides_assign hid l s;
          assert (KS.sealed c /\ KS.sealed s)) in
      FStar.Classical.forall_intro (none false); FStar.Classical.forall_intro (none true);
      D.supported_mono (KS.stream m) (KS.long m) (fun l -> zgl p false z l == zgl p true z l);
      D.expect_supported_ext (KS.stream m) (zgl p false z) (zgl p true z))

let gl (#r:Type0) (p:pick r) (random:bool) (z:E.result (r & Cp.zstate)) (l:list S.secret) : real =
  Cp.guard l (zscore p random l) z

let cell (#r:Type0) (p:pick r) (random:bool) (m:nat) (z:E.result (r & Cp.zstate)) : real =
  D.expect (KS.stream m) (gl p random z)

let dcost (#r:Type0) (m:nat) (z:E.result (r & Cp.zstate)) : real =
  match z with | E.Win -> 0.0R | E.Normal (_,(base,hid)) -> D.expect (KS.stream m) (SL.dirt hid base)

let zscore_bounds (#r:Type0) (p:pick r) (random:bool) (l:list S.secret) (z:E.result (r & Cp.zstate)) :
  Lemma (0.0R <=. zscore p random l z /\ zscore p random l z <=. 1.0R) =
  match z with
  | E.Win -> ()
  | E.Normal (x,(base,hid)) -> (match p x with | None -> () | Some (c,s,t) ->
    uniform_bounds t; let asg = Cp.assign hid l in
    match zread asg base c,zread asg base s with | Some _,Some _ | _,_ -> ())

let local (#r:Type0) (p:pick r) (m:nat) (z:E.result (r & Cp.zstate)) :
  Lemma (requires (match z with | E.Win -> True | E.Normal (_,(base,hid)) -> zok (base,hid) /\ List.length hid <= m))
    (ensures G.gap_le (cell p false m z) (cell p true m z) (dcost m z)) =
  let d = KS.stream m in
  match z with
  | E.Win ->
    D.expect_ext d (gl p false z) (fun _ -> 0.0R); D.expect_ext d (gl p true z) (fun _ -> 0.0R); SL.zero d
  | E.Normal (x,(base,hid)) ->
    unguarded p m x base hid;
    let dirt = SL.dirt hid base in
    let bounds (random:bool) : Lemma (D.expect d (zgl p random z) <=. cell p random m z +. D.expect d dirt /\
        cell p random m z <=. D.expect d (zgl p random z)) =
      let pw (l:list S.secret) : Lemma (zgl p random z l <=. gl p random z l +. dirt l /\ gl p random z l <=. zgl p random z l) =
        zscore_bounds p random l z in
      FStar.Classical.forall_intro pw;
      D.supported_all d (fun l -> zgl p random z l <=. gl p random z l +. dirt l);
      D.expect_mono d (zgl p random z) (fun l -> gl p random z l +. dirt l);
      D.expect_add d (gl p random z) dirt;
      D.supported_all d (fun l -> gl p random z l <=. zgl p random z l);
      D.expect_mono d (gl p random z) (zgl p random z) in
    bounds false; bounds true

let sealed_budget (fuel size0:nat) : real = of_int (fuel * (size0 + fuel)) *. SL.pm

private let product (k s f s0:nat) :
  Lemma (requires k <= f /\ s + k <= s0 + f) (ensures k * (s + k) <= f * (s0 + f)) =
  FStar.Math.Lemmas.lemma_mult_le_right (s + k) k f;
  FStar.Math.Lemmas.lemma_mult_le_left f (s + k) (s0 + f)

let cost_bound (#r:Type0) (m fuel size0:nat) (z:E.result (r & Cp.zstate)) :
  Lemma (requires Ho.outcome (zbelow #r (size0 + fuel) fuel) z)
    (ensures dcost m z <=. sealed_budget fuel size0) =
  W.point_mass_bounds 256;
  match z with
  | E.Win -> assert (0.0R <=. of_int (fuel * (size0 + fuel)))
  | E.Normal (_,(base,hid)) ->
    SL.dirty_bound hid m base;
    let k = List.length hid in let s = Ref.size base in
    product k s fuel size0;
    assert (of_int (k * (s + k)) <=. of_int (fuel * (size0 + fuel)))

let left (#r:Type0) (code:KS.program r) (db0:F.state) (p:pick r) (random:bool) (l:list S.secret) : real =
  D.expect (E.run code KS.step (db0,l)) (KS.lift (score p random))

let tgl (#r:Type0) (p:pick r) (random:bool) (l:list S.secret) (z:E.result (r & Cp.zstate)) : real = gl p random z l

let right (#r:Type0) (zd:D.dist (E.result (r & Cp.zstate))) (p:pick r) (random:bool) (l:list S.secret) : real =
  D.expect zd (tgl p random l)

// The theorem: against a program that never reads sealed addresses and
// makes at most fuel queries, the nominated pair is indistinguishable
// from a uniform pair up to the deferred-collision budget.
let secrecy (#r:Type0) (code:KS.program r{Cp.unread code}) (fuel:nat{Q.bounded code fuel})
  (db0:F.state{Cp.lonely db0}) (p:pick r) :
  Lemma (G.gap_le (D.expect (E.run code F.step db0) (score p false))
    (D.expect (E.run code F.step db0) (score p true)) (sealed_budget fuel (Ref.size db0))) =
  let m = fuel in let z0 : Cp.zstate = (db0,[]) in
  let zd = E.run code Cp.zstep z0 in
  let st = KS.stream m in
  KS.stream_length m;
  let chain (random:bool) : Lemma (D.expect (E.run code F.step db0) (score p random) == D.expect zd (cell p random m)) =
    KS.deferred code db0 m (score p random);
    assert (KS.averaged code db0 m (score p random) == D.expect (KS.stream m) (left code db0 p random)) by
      (FStar.Tactics.norm [delta_only [`%KS.averaged; `%left]; iota; zeta]; FStar.Tactics.smt ());
    let each (l:list S.secret) : Lemma (KS.long m l ==> left code db0 p random l == right zd p random l) =
      if List.length l = m then (
        Cp.initial l db0; agreement p random l;
        Cp.run l code fuel (db0,l) z0 (KS.lift (score p random)) (zscore p random l);
        D.expect_ext zd (Cp.guard l (zscore p random l)) (tgl p random l)) in
    FStar.Classical.forall_intro each;
    D.supported_mono st (KS.long m) (fun l -> left code db0 p random l == right zd p random l);
    D.expect_supported_ext st (left code db0 p random) (right zd p random);
    Swap.exchange st zd (tgl p random);
    D.expect_ext st (fun x -> D.expect zd (tgl p random x)) (right zd p random);
    let cz (z:E.result (r & Cp.zstate)) : Lemma (D.expect st (fun x -> tgl p random x z) == cell p random m z) =
      D.expect_ext st (fun x -> tgl p random x z) (gl p random z) in
    FStar.Classical.forall_intro cz;
    D.expect_ext zd (fun y -> D.expect st (fun x -> tgl p random x y)) (cell p random m) in
  chain false; chain true;
  let l1 = Ref.size db0 + fuel in
  assert (measure z0 == Ref.size db0);
  zbounded code fuel l1 fuel z0; Ho.sound code Cp.zstep (zbelow l1 fuel) z0;
  let ok = Ho.outcome #r (zbelow l1 fuel) in
  let each (z:E.result (r & Cp.zstate)) : Lemma (requires ok z) (ensures
      G.gap_le (cell p false m z) (cell p true m z) (dcost m z) /\ dcost m z <=. sealed_budget fuel (Ref.size db0)) =
    local p m z; cost_bound m fuel (Ref.size db0) z in
  FStar.Classical.forall_intro (FStar.Classical.move_requires each);
  D.supported_mono zd ok (fun z -> G.gap_le (cell p false m z) (cell p true m z) (dcost m z));
  Budget.mix zd (cell p false m) (cell p true m) (dcost m);
  let c = sealed_budget fuel (Ref.size db0) in
  D.supported_mono zd ok (fun z -> dcost m z <=. c);
  D.expect_mono zd (dcost m) (fun _ -> c);
  Swap.constant zd c; D.expect_bounds zd (fun _ -> 1.0R);
  W.point_mass_bounds 256;
  assert (0.0R <=. of_int (fuel * (Ref.size db0 + fuel)));
  assert (D.mass zd *. c <=. c)
