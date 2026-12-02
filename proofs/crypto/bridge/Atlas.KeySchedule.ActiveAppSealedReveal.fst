module Atlas.KeySchedule.ActiveAppSealedReveal

// Joint secrecy of a nominated pair of fresh application keys when the
// distinguisher also sees the values of any other application addresses
// (BDEFKK-style reveals of non-partnered keys). Revealed addresses equal to
// the nominee's are dropped. In the erased execution, hidden addresses are
// positions of a uniform stream; the nominee's two positions are a uniform
// pair independently of every other position (`StreamResample`).

open TLS.Types
open FStar.Real
module KS = Atlas.KeySchedule.ActiveAppKeyStream
module T = Atlas.KeySchedule.ActiveAppSealedTable
module Cp = Atlas.KeySchedule.ActiveAppSealedCoupling
module SL = Atlas.KeySchedule.ActiveAppStreamLaw
module RS = Atlas.KeySchedule.ActiveAppStreamResample
module SS = Atlas.KeySchedule.ActiveAppSealedSecrecy
module Ref = Atlas.KeySchedule.ActiveAppCollisionReference
module Pair = Atlas.KeySchedule.ActiveAppFreshPair
module Budget = Atlas.KeySchedule.ActiveAppReportBudget
module Swap = Atlas.KeySchedule.EntropyFactor
module A = Atlas.KeySchedule.ActiveAppInstall
module U = Atlas.KeySchedule.Entropy
module C = TLS13.Crypto.Spec
module F = TLS.OutputFunctionality
module H = TLS.Handles
module S = TLS.Secrets
module W = SSProve.Word
module D = SSProve.Distribution
module E = SSProve.Stopped
module Ho = SSProve.Hoare
module Q = SSProve.QueryBound
module G = SSProve.Game
module List = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

// A revealing test sees the revealed values before scoring the pair.
type rtest = list (option C.secret) -> Tot Pair.test
type pick (r:Type0) = r -> option (Pair.client & Pair.server & list A.app_handle & rtest)

let apart (c:Pair.client) (s:Pair.server) (o:A.app_handle) : bool = o <> c && o <> s
let strip (c:Pair.client) (s:Pair.server) (os:list A.app_handle) : list A.app_handle = List.filter (apart c s) os

let reader (db:F.state) (o:A.app_handle) : option C.secret = Pair.read o db
let zreader (asg:T.assignment) (base:F.state) (o:A.app_handle) : option C.secret = SS.zread asg base o

let score (#r:Type0) (p:pick r) (random:bool) (z:E.result (r & F.state)) : real =
  match z with
  | E.Win -> 0.0R
  | E.Normal (x,db) -> (match p x with | None -> 0.0R
    | Some (c,s,os,t) -> SS.sobs random (t (List.map (reader db) (strip c s os))) (Pair.read c db) (Pair.read s db))

let zscore (#r:Type0) (p:pick r) (random:bool) (l0:list S.secret) (z:E.result (r & Cp.zstate)) : real =
  match z with
  | E.Win -> 0.0R
  | E.Normal (x,(base,hid)) -> (match p x with | None -> 0.0R
    | Some (c,s,os,t) -> let asg = Cp.assign hid l0 in
      SS.sobs random (t (List.map (zreader asg base) (strip c s os))) (SS.zread asg base c) (SS.zread asg base s))

let rec map_ext (#b:Type0) (f g:A.app_handle -> Tot b) (os:list A.app_handle) :
  Lemma (requires forall o. List.mem o os ==> f o == g o) (ensures List.map f os == List.map g os) =
  match os with | [] -> () | _::t -> map_ext f g t

let rec strip_mem (c:Pair.client) (s:Pair.server) (os:list A.app_handle) (o:A.app_handle) :
  Lemma (List.mem o (strip c s os) <==> (List.mem o os /\ o <> c /\ o <> s)) =
  match os with | [] -> () | _::t -> strip_mem c s t o

let agreement (#r:Type0) (p:pick r) (random:bool) (l0:list S.secret) :
  Lemma (Cp.agrees l0 0 (KS.lift (score p random)) (zscore p random l0)) =
  let each (v:r) (s:KS.sstate) (z:Cp.zstate) :
    Lemma (requires Cp.rel l0 s z /\ Cp.clean l0 z)
      (ensures KS.lift (score p random) (E.Normal (v,s)) == zscore p random l0 (E.Normal (v,z))) =
      match p v with
      | None -> ()
      | Some (c,sv,os,t) ->
        let asg = Cp.assign (snd z) l0 in
        SS.read_agree asg (fst s) (fst z) c;
        SS.read_agree asg (fst s) (fst z) sv;
        FStar.Classical.forall_intro (FStar.Classical.move_requires (SS.read_agree asg (fst s) (fst z)));
        map_ext (reader (fst s)) (zreader asg (fst z)) (strip c sv os) in
  FStar.Classical.forall_intro_3 (fun v s z -> FStar.Classical.move_requires (each v s) z)

// Reads of the erased store through a stream, by position.
let pos_read (hid:list H.output_handle) (base:F.state) (l:list S.secret) (o:A.app_handle) : option C.secret =
  if List.mem o hid then SS.decode (SL.at l (SS.index o hid)) else Pair.read o base

let pos_agree (hid:list H.output_handle) (base:F.state) (l:list S.secret) (o:A.app_handle) :
  Lemma (requires List.length hid <= List.length l)
    (ensures zreader (Cp.assign hid l) base o == pos_read hid base l o) =
  Cp.hides_assign hid l o;
  if List.mem o hid then SS.hval_at hid l o

let revealed (hid:list H.output_handle) (base:F.state) (os:list A.app_handle) (l:list S.secret) =
  List.map (pos_read hid base l) os

let face (random:bool) (t:rtest) (hid:list H.output_handle) (base:F.state) (os:list A.app_handle)
  (l:list S.secret) (u w:S.secret) : real =
  SS.ob random (t (revealed hid base os l)) u w

let revealed_ignores (hid:list H.output_handle) (base:F.state) (os:list A.app_handle) (k:nat) (l:list S.secret) (u:S.secret) :
  Lemma (requires forall o. List.mem o os /\ List.mem o hid ==> SS.index o hid <> k)
    (ensures revealed hid base os (RS.upd l k u) == revealed hid base os l) =
  let each (o:A.app_handle) : Lemma (List.mem o os ==> pos_read hid base (RS.upd l k u) o == pos_read hid base l o) =
    if List.mem o os && List.mem o hid then RS.upd_other l k u (SS.index o hid) in
  FStar.Classical.forall_intro each;
  map_ext (pos_read hid base (RS.upd l k u)) (pos_read hid base l) os

private let uniform_bounds (t:Pair.test) : Lemma (0.0R <=. Pair.uniform t /\ Pair.uniform t <=. 1.0R) =
  let each (ck:C.secret) : Lemma (0.0R <=. Pair.outer t ck /\ Pair.outer t ck <=. 1.0R) =
    D.expect_bounds (U.sample 32) (Pair.right t ck) in
  FStar.Classical.forall_intro each; D.expect_bounds (U.sample 32) (Pair.outer t)

let zgl (#r:Type0) (p:pick r) (random:bool) (z:E.result (r & Cp.zstate)) (l:list S.secret) : real = zscore p random l z

let unguarded (#r:Type0) (p:pick r) (m:nat) (x:r) (base:F.state) (hid:list H.output_handle) :
  Lemma (requires SS.zok (base,hid) /\ List.length hid <= m)
    (ensures D.expect (KS.stream m) (zgl p false (E.Normal (x,(base,hid)))) ==
      D.expect (KS.stream m) (zgl p true (E.Normal (x,(base,hid))))) =
  let z = E.Normal (x,(base,hid)) in
  KS.stream_length m;
  match p x with
  | None ->
    D.expect_ext (KS.stream m) (zgl p false z) (zgl p true z)
  | Some (c,s,os0,t) ->
    let os = strip c s os0 in
    if List.mem c hid && List.mem s hid then (
      let i = SS.index c hid in let j = SS.index s hid in
      SS.index_bound c hid; SS.index_bound s hid;
      (if i = j then SS.index_inj c s hid);
      let apart_idx (o:A.app_handle) : Lemma (List.mem o os /\ List.mem o hid ==> SS.index o hid <> i /\ SS.index o hid <> j) =
        strip_mem c s os0 o;
        if List.mem o os && List.mem o hid then (
          (if SS.index o hid = i then SS.index_inj o c hid);
          (if SS.index o hid = j then SS.index_inj o s hid)) in
      FStar.Classical.forall_intro apart_idx;
      let side (random:bool) : Lemma (D.expect (KS.stream m) (zgl p random z) ==
          D.expect (KS.stream m) (fun l -> Pair.uniform (t (revealed hid base os l)))) =
        let f = face random t hid base os in
        let same (l:list S.secret) : Lemma (KS.long m l ==> zgl p random z l == RS.at_pair f i j l) =
          if List.length l = m then (
            Cp.hides_assign hid l c; Cp.hides_assign hid l s;
            SS.hval_at hid l c; SS.hval_at hid l s;
            FStar.Classical.forall_intro (FStar.Classical.move_requires (pos_agree hid base l));
            map_ext (zreader (Cp.assign hid l) base) (pos_read hid base l) os) in
        FStar.Classical.forall_intro same;
        D.supported_mono (KS.stream m) (KS.long m) (fun l -> zgl p random z l == RS.at_pair f i j l);
        D.expect_supported_ext (KS.stream m) (zgl p random z) (RS.at_pair f i j);
        let ign (k:nat) : Lemma (requires k == i \/ k == j) (ensures RS.ignores f k) =
          let e (l:list S.secret) (u a b:S.secret) : Lemma (f (RS.upd l k u) a b == f l a b) =
            revealed_ignores hid base os k l u in
          FStar.Classical.forall_intro_4 e in
        ign i; ign j;
        RS.pair_resample m i j f;
        let pw (l:list S.secret) : Lemma (RS.paired f l == Pair.uniform (t (revealed hid base os l))) =
          SS.ob_pair random (t (revealed hid base os l));
          RS.pair_ext (f l) (SS.ob random (t (revealed hid base os l))) in
        FStar.Classical.forall_intro pw;
        D.expect_ext (KS.stream m) (RS.paired f) (fun l -> Pair.uniform (t (revealed hid base os l))) in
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

let zscore_bounds (#r:Type0) (p:pick r) (random:bool) (l:list S.secret) (z:E.result (r & Cp.zstate)) :
  Lemma (0.0R <=. zscore p random l z /\ zscore p random l z <=. 1.0R) =
  match z with
  | E.Win -> ()
  | E.Normal (x,(base,hid)) -> (match p x with | None -> () | Some (c,s,os,t) ->
    let asg = Cp.assign hid l in
    uniform_bounds (t (List.map (zreader asg base) (strip c s os)));
    match SS.zread asg base c,SS.zread asg base s with | Some _,Some _ | _,_ -> ())

let local (#r:Type0) (p:pick r) (m:nat) (z:E.result (r & Cp.zstate)) :
  Lemma (requires (match z with | E.Win -> True | E.Normal (_,(base,hid)) -> SS.zok (base,hid) /\ List.length hid <= m))
    (ensures G.gap_le (cell p false m z) (cell p true m z) (SS.dcost m z)) =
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
    (D.expect (E.run code F.step db0) (score p true)) (SS.sealed_budget fuel (Ref.size db0))) =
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
  assert (SS.measure z0 == Ref.size db0);
  SS.zbounded code fuel l1 fuel z0; Ho.sound code Cp.zstep (SS.zbelow l1 fuel) z0;
  let ok = Ho.outcome #r (SS.zbelow l1 fuel) in
  let each (z:E.result (r & Cp.zstate)) : Lemma (requires ok z) (ensures
      G.gap_le (cell p false m z) (cell p true m z) (SS.dcost m z) /\ SS.dcost m z <=. SS.sealed_budget fuel (Ref.size db0)) =
    local p m z; SS.cost_bound m fuel (Ref.size db0) z in
  FStar.Classical.forall_intro (FStar.Classical.move_requires each);
  D.supported_mono zd ok (fun z -> G.gap_le (cell p false m z) (cell p true m z) (SS.dcost m z));
  Budget.mix zd (cell p false m) (cell p true m) (SS.dcost m);
  let c = SS.sealed_budget fuel (Ref.size db0) in
  D.supported_mono zd ok (fun z -> SS.dcost m z <=. c);
  D.expect_mono zd (SS.dcost m) (fun _ -> c);
  Swap.constant zd c; D.expect_bounds zd (fun _ -> 1.0R);
  W.point_mass_bounds 256;
  assert (0.0R <=. of_int (fuel * (Ref.size db0 + fuel)));
  assert (D.mass zd *. c <=. c)
