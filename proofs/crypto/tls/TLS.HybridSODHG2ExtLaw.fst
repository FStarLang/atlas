module TLS.HybridSODHG2ExtLaw


(* G2 hop, ExtractHS: the per-request law.  With a dishonest DH input the
   code is the same for both bits and safe; with an honest one, the real
   world evaluates the random function at an honest point (a fresh uniform
   value, or a value already used for the same HS handle), and the ideal
   world samples a uniform key. *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module X = SSProve.Context
module P = SSProve.Projection
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module PG = TLS.PrimitiveGames
module HC = TLS.HybridSODHCorrectness
module KG = TLS.KEMGames
module DP = TLS.DualPRFGames
module DPC = TLS.DualPRFCheckGames
module R = TLS.HybridSODHRecord
module Rep = TLS.HybridSODHRep
module ST = TLS.HybridSODHG2Store
module HCo = TLS.HybridSODHCorrectness
module PL = TLS.HybridSODHPRFLaw
module Dep = TLS.Dependencies
module PJ = TLS.HybridSODHProjection
open TLS.HybridSODHG2ExtSup
open TLS.HybridSODHPRFSim
open TLS.HybridSODHG2Run
open TLS.HybridSODHG2Inv
open TLS.HybridSODHG2Local

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let lawq (#b:Type0) (p:C.primitives) (kw:nat) (c1 c2:check_code (E.result (b & plocal)))
  (s1 s2:DP.prf_state) (big test:E.result (b & (plocal & DP.prf_state)) -> Tot real) : prop =
  D.expect (D.map X.merge (E.run c1 (istep p kw) s1)) big ==
  D.expect (D.map X.merge (E.run c2 (istep p kw) s2)) test

let law_bind_sample (#a #b:Type0) (p:C.primitives) (kw:nat) (d:D.dist a)
  (k1 k2:a -> check_code (E.result (b & plocal))) (s1 s2:DP.prf_state)
  (big test:E.result (b & (plocal & DP.prf_state)) -> Tot real) (pr:a -> prop)
  : Lemma (requires D.supported d pr /\ (forall (v:a). pr v ==> lawq p kw (k1 v) (k2 v) s1 s2 big test))
      (ensures lawq p kw (O.bind (O.sample d) k1) (O.bind (O.sample d) k2) s1 s2 big test)
  = let step = istep p kw in
    let f1 (z:E.result (E.result (b & plocal) & DP.prf_state)) : Tot real = big (X.merge z) in
    let f2 (z:E.result (E.result (b & plocal) & DP.prf_state)) : Tot real = test (X.merge z) in
    D.expect_map (E.run (O.bind (O.sample d) k1) step s1) X.merge big;
    D.expect_map (E.run (O.bind (O.sample d) k2) step s2) X.merge test;
    E.run_sample_bind d k1 step s1 f1;
    E.run_sample_bind d k2 step s2 f2;
    let per (v:a) : Lemma (requires pr v)
        (ensures D.expect (E.run (k1 v) step s1) f1 == D.expect (E.run (k2 v) step s2) f2) =
      D.expect_map (E.run (k1 v) step s1) X.merge big;
      D.expect_map (E.run (k2 v) step s2) X.merge test in
    FStar.Classical.forall_intro (FStar.Classical.move_requires per);
    D.supported_mono d pr (fun v -> D.expect (E.run (k1 v) step s1) f1 == D.expect (E.run (k2 v) step s2) f2);
    D.expect_supported_ext d (fun v -> D.expect (E.run (k1 v) step s1) f1)
      (fun v -> D.expect (E.run (k2 v) step s2) f2)

let lawq_intro (#b:Type0) (p:C.primitives) (kw:nat) (c1 c2:check_code (E.result (b & plocal)))
  (s1 s2:DP.prf_state) (big test:E.result (b & (plocal & DP.prf_state)) -> Tot real) (r:real)
  : Lemma (requires D.expect (D.map X.merge (E.run c1 (istep p kw) s1)) big == r /\
        D.expect (D.map X.merge (E.run c2 (istep p kw) s2)) test == r)
      (ensures lawq p kw c1 c2 s1 s2 big test)
  = ()

let expect_const (#a:Type0) (d:D.dist a) (k:real)
  : Lemma (requires D.mass d == 1.0R) (ensures D.expect d (fun _ -> k) == k)
  = D.expect_scale d k (fun _ -> 1.0R);
    D.expect_ext d (fun x -> k *. 1.0R) (fun _ -> k)

(* ---------------------------------------------------------------------- *)
(* Facts about the honest case.                                             *)

let hs_noop (p:C.primitives) (left right:H.raw) (a:hash_algorithm) (hon:bool) (l:plocal)
  (raw:list C.input) (v v0:secret)
  : Lemma (requires H.valid (ext_hd left right) /\ H.algorithm (ext_hd left right) == Some a /\
        L.length v == width a /\ L.length v0 == width a /\ Some? (Log.query (ext_hd left right) (hlog l)))
      (ensures pset_hs p (ext_hd left right) a hon l raw v == pset_hs p (ext_hd left right) a hon l raw v0)
  = let hd : H.handle = ext_hd left right in
    let q (w:secret) : B.request = B.Set HS (Some (H.level hd)) hd hon ({K.algorithm=Some a; K.value=w}) in
    E.run_invoke #B.request #B.state #B.response (q v) (HC.core_step p) l.lst;
    E.run_invoke #B.request #B.state #B.response (q v0) (HC.core_step p) l.lst;
    B.set_step p PG.sodh_policy HS (Some (H.level hd)) hd hon ({K.algorithm=Some a; K.value=v}) l.lst;
    B.set_step p PG.sodh_policy HS (Some (H.level hd)) hd hon ({K.algorithm=Some a; K.value=v0}) l.lst;
    assert (E.run (O.invoke #B.request #B.response (q v)) (HC.core_step p) l.lst ==
      E.run (O.invoke #B.request #B.response (q v0)) (HC.core_step p) l.lst)

let rec lookup_mem (pt:DP.point) (t:list (DP.point & secret))
  : Lemma (match DP.lookup pt t with Some v -> L.mem (pt, v) t | None -> True)
  = match t with [] -> () | _::rest -> lookup_mem pt rest

let hon_facts (h:R.hybrid) (l:plocal) (ps:DP.prf_state) (right:H.raw)
  : Lemma (requires inv2 h l ps /\ (match dk l right with Some s -> s.K.honest | None -> False))
      (ensures (match dk l right with
        | Some s -> (match Rep.decode s.K.value with
          | Rep.Sym c x -> c < L.length ps.DP.keys /\ hp (dh_entries l.lst) c x
          | Rep.Conc _ -> False)
        | None -> False))
  = let Some s = dk l right in
    match Rep.decode s.K.value with
    | Rep.Sym c x ->
      key_hp (l.lst.B.stores DH) right c x;
      assert (sym_wit h l.ltable right c x true)
    | Rep.Conc _ -> ()

let hit_hd (h:R.hybrid) (l:plocal) (ps:DP.prf_state) (left right:H.raw) (c:nat) (a:hash_algorithm)
  (salt x v0:secret)
  : Lemma (requires inv2 h l ps /\
        (match dk l right with Some s -> s.K.honest /\ Rep.decode s.K.value == Rep.Sym c x | None -> False) /\
        (match sk l left with Some s -> s.K.value == salt | None -> False) /\
        DP.lookup (c,a,salt,x) ps.DP.table == Some v0)
      (ensures Some? (Log.query (ext_hd left right) (hlog l)) /\ L.length v0 == width a)
  = lookup_mem (c,a,salt,x) ps.DP.table;
    assert (tab_entry l (c,a,salt,x) v0);
    eliminate exists (lft rgt:H.raw). tab_at l c a salt x lft rgt
    with begin
      v_unique h l ps right rgt c x;
      assert (lft == left)
    end

(* ---------------------------------------------------------------------- *)
(* Named continuations.                                                     *)

let gk (#a #b:Type0) (step:E.handler DPC.check_request DPC.check_response DP.prf_state)
  (k:a -> check_code b) (f:E.result (b & DP.prf_state) -> Tot real) (z:E.result (a & DP.prf_state)) : Tot real =
  match z with
  | E.Win -> f E.Win
  | E.Normal vs -> D.expect (E.run (k (fst vs)) step (snd vs)) f

let rk (#a #b:Type0) (step:E.handler DPC.check_request DPC.check_response DP.prf_state)
  (k:a -> check_code b) (st:DP.prf_state) (f:E.result (b & DP.prf_state) -> Tot real) (v:a) : Tot real =
  D.expect (E.run (k v) step st) f

let run_bind_expect (#a #b:Type0) (c:check_code a) (k:a -> check_code b)
  (step:E.handler DPC.check_request DPC.check_response DP.prf_state) (st:DP.prf_state)
  (f:E.result (b & DP.prf_state) -> Tot real)
  : Lemma (D.expect (E.run (O.bind c k) step st) f == D.expect (E.run c step st) (gk step k f))
  = E.run_bind c k step st f;
    E.expect_bind (E.run c step st) (fun xs -> E.run (k (fst xs)) step (snd xs)) f;
    D.expect_ext (E.run c step st)
      (fun x -> match x with
        | E.Win -> f E.Win
        | E.Normal v -> D.expect ((fun xs -> E.run (k (fst xs)) step (snd xs)) v) f)
      (gk step k f)

let run_sample_expect (#a #b:Type0) (d:D.dist a) (k:a -> check_code b)
  (step:E.handler DPC.check_request DPC.check_response DP.prf_state) (st:DP.prf_state)
  (f:E.result (b & DP.prf_state) -> Tot real)
  : Lemma (D.expect (E.run (O.bind (O.sample #DPC.check_request #DPC.check_response d) k) step st) f ==
      D.expect d (rk step k st f))
  = E.run_sample_bind d k step st f;
    D.expect_ext d (fun x -> D.expect (E.run (k x) step st) f) (rk step k st f)

let mb (#b:Type0) (big:E.result (b & (plocal & DP.prf_state)) -> Tot real)
  (z:E.result (E.result (b & plocal) & DP.prf_state)) : Tot real = big (X.merge z)

let expect_merge (#b:Type0) (d:D.dist (E.result (E.result (b & plocal) & DP.prf_state)))
  (big:E.result (b & (plocal & DP.prf_state)) -> Tot real)
  : Lemma (D.expect (D.map X.merge d) big == D.expect d (mb big))
  = D.expect_map d X.merge big;
    D.expect_ext d (fun x -> big (X.merge x)) (mb big)

(* ---------------------------------------------------------------------- *)
(* The honest case.                                                         *)

let k_law (p:C.primitives) (kw:nat) (h:R.hybrid) (l:plocal) (ps ps':DP.prf_state) (left right:H.raw)
  (a:hash_algorithm) (hon:bool) (salt sv key:secret) (raw:list C.input)
  (big:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real)
  : Lemma (requires inv2 h l ps /\ PJ.agrees (inv h) gproj big test /\
        H.valid (ext_hd left right) /\ H.algorithm (ext_hd left right) == Some a /\
        (match sk l left with Some s -> s.K.value == salt | None -> False) /\
        (match dk l right with Some s -> s.K.value == sv | None -> False) /\
        kpost ps a salt sv (E.Normal (key, ps')))
      (ensures (let k = pset_hs p (ext_hd left right) a hon l raw key in
        D.expect (E.run k (istep p kw) ps') (mb big) ==
        D.expect (E.run k (istep p kw) (fproj (dh_entries l.lst) ps')) (mb test)))
  = let hd : H.handle = ext_hd left right in
    let k = pset_hs p hd a hon l raw key in
    let es = dh_entries l.lst in
    safe_local p es (O.invoke #B.request #B.response
      (B.Set HS (Some (H.level hd)) hd hon ({K.algorithm=Some a; K.value=key}))) l raw;
    hs_sup p kw h l ps ps' left right a hon salt sv key raw;
    law_code p kw (inv h) k l ps' big test;
    expect_merge (E.run k (istep p kw) ps') big;
    expect_merge (E.run k (istep p kw) (fproj es ps')) test

let ext_hon (p:C.primitives) (kw:nat) (h:R.hybrid) (left right:H.raw) (a:hash_algorithm)
  (l:plocal) (ps:DP.prf_state) (stored1 stored2:K.tagged & bool)
  (big:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real)
  : Lemma (requires inv2 h l ps /\ PJ.agrees (inv h) gproj big test /\
        H.valid (ext_hd left right) /\ H.algorithm (ext_hd left right) == Some a /\
        get_post (l.lst.B.stores ESALT) left stored1 /\ get_post (l.lst.B.stores DH) right stored2 /\
        snd stored2 == true)
      (ensures lawq p kw (pextract_2 p false (ext_hd left right) a l stored1 stored2)
        (pextract_2 p true (ext_hd left right) a l stored1 stored2) ps (fproj (dh_entries l.lst) ps) big test)
  = let hd : H.handle = ext_hd left right in
    let es = dh_entries l.lst in
    let step = istep p kw in
    let salt = (fst stored1).K.value in
    let sv = (fst stored2).K.value in
    let raw = C.ExtractInput a salt sv :: l.raw in
    let hon = snd stored1 || snd stored2 in
    let k = pset_hs p hd a hon l raw in
    hon_facts h l ps right;
    let Rep.Sym c x = Rep.decode sv in
    let pt : DP.point = (c,a,salt,x) in
    let q = DPC.CEval c a salt x in
    let c1 = O.bind (O.invoke #DPC.check_request #DPC.check_response q) k in
    let c2 = O.bind (O.sample #DPC.check_request #DPC.check_response (uniform (width a))) k in
    assert (pextract_2 p false hd a l stored1 stored2 == c1);
    assert (pextract_2 p true hd a l stored1 stored2 == c2);
    let ps0 = fproj es ps in
    expect_merge (E.run c1 step ps) big;
    expect_merge (E.run c2 step ps0) test;
    run_bind_expect (O.invoke #DPC.check_request #DPC.check_response q) k step ps (mb big);
    run_sample_expect (uniform (width a)) k step ps0 (mb test);
    eval_shape p kw c a salt x ps;
    uniform_mass (width a);
    let g = gk step k (mb big) in
    let rhs = rk step k ps0 (mb test) in
    match DP.lookup pt ps.DP.table with
    | Some v0 ->
      hit_hd h l ps left right c a salt x v0;
      k_law p kw h l ps ps left right a hon salt sv v0 raw big test;
      assert (D.expect (E.run (k v0) step ps) (mb big) == rhs v0);
      assert (E.run (O.invoke #DPC.check_request #DPC.check_response q) step ps == D.Return (E.Normal (v0, ps)));
      assert (D.expect (E.run (O.invoke #DPC.check_request #DPC.check_response q) step ps) g == g (E.Normal (v0, ps)));
      assert (D.expect (E.run c1 step ps) (mb big) == rhs v0);
      let per (v:secret) : Lemma (L.length v == width a ==> rhs v == rhs v0) =
        if L.length v = width a then hs_noop p left right a hon l raw v v0 in
      FStar.Classical.forall_intro per;
      ulen (width a) (fun v -> rhs v == (fun _ -> rhs v0) v);
      D.expect_supported_ext (uniform (width a)) rhs (fun _ -> rhs v0);
      expect_const (uniform (width a)) (rhs v0);
      assert (D.expect (uniform (width a)) rhs == rhs v0);
      assert (D.expect (E.run c2 step ps0) (mb test) == rhs v0);
      assert (D.expect (D.map X.merge (E.run c2 step ps0)) test == rhs v0);
      lawq_intro p kw c1 c2 ps ps0 big test (rhs v0)
    | None ->
      let lhs (v:secret) : Tot real = D.expect (PL.ins_k ps pt v) g in
      D.expect_bind (uniform (width a)) (PL.ins_k ps pt) g;
      let per (v:secret) : Lemma (L.length v == width a ==> lhs v == rhs v) =
        if L.length v = width a then begin
          let psv = {ps with DP.table = (pt,v)::ps.DP.table} in
          k_law p kw h l ps psv left right a hon salt sv v raw big test;
          assert (L.filter (keep es) ((pt,v)::ps.DP.table) == L.filter (keep es) ps.DP.table);
          assert (fproj es psv == ps0);
          assert (lhs v == g (E.Normal (v, psv)))
        end in
      FStar.Classical.forall_intro per;
      ulen (width a) (fun v -> lhs v == rhs v);
      D.expect_supported_ext (uniform (width a)) lhs rhs;
      assert (D.expect (E.run c2 step ps0) (mb test) == D.expect (uniform (width a)) rhs);
      assert (D.expect (E.run (O.invoke #DPC.check_request #DPC.check_response q) step ps) g ==
        D.expect (uniform (width a)) lhs);
      assert (D.expect (E.run c1 step ps) (mb big) == D.expect (uniform (width a)) lhs);
      lawq_intro p kw c1 c2 ps ps0 big test (D.expect (uniform (width a)) lhs)

(* ---------------------------------------------------------------------- *)
(* The dishonest case, and ExtractHS.                                       *)

let ext_dis (p:C.primitives) (kw:nat) (h:R.hybrid) (left right:H.raw) (a:hash_algorithm)
  (l:plocal) (ps:DP.prf_state) (stored1 stored2:K.tagged & bool)
  (big:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real)
  : Lemma (requires inv2 h l ps /\ PJ.agrees (inv h) gproj big test /\
        H.valid (ext_hd left right) /\ H.algorithm (ext_hd left right) == Some a /\
        get_post (l.lst.B.stores ESALT) left stored1 /\ get_post (l.lst.B.stores DH) right stored2 /\
        snd stored2 == false)
      (ensures lawq p kw (pextract_2 p false (ext_hd left right) a l stored1 stored2)
        (pextract_2 p true (ext_hd left right) a l stored1 stored2) ps (fproj (dh_entries l.lst) ps) big test)
  = let hd : H.handle = ext_hd left right in
    let c = pextract_2 p false hd a l stored1 stored2 in
    assert (pkey p true a (fst stored1).K.value stored2 == pkey p false a (fst stored1).K.value stored2);
    assert (pextract_2 p true hd a l stored1 stored2 == c);
    ext2_safe h l ps p false hd right a stored1 stored2;
    ext2_sup p kw h false left right a l ps stored1 stored2;
    law_code p kw (inv h) c l ps big test;
    lawq_intro p kw c (pextract_2 p true hd a l stored1 stored2) ps (fproj (dh_entries l.lst) ps) big test
      (D.expect (D.map X.merge (E.run c (istep p kw) ps)) big)

let ext2_law (p:C.primitives) (kw:nat) (h:R.hybrid) (left right:H.raw) (a:hash_algorithm)
  (l:plocal) (ps:DP.prf_state) (stored1 stored2:K.tagged & bool)
  (big:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real)
  : Lemma (requires inv2 h l ps /\ PJ.agrees (inv h) gproj big test /\
        H.valid (ext_hd left right) /\ H.algorithm (ext_hd left right) == Some a /\
        get_post (l.lst.B.stores ESALT) left stored1 /\ get_post (l.lst.B.stores DH) right stored2)
      (ensures lawq p kw (pextract_2 p false (ext_hd left right) a l stored1 stored2)
        (pextract_2 p true (ext_hd left right) a l stored1 stored2) ps (fproj (dh_entries l.lst) ps) big test)
  = if snd stored2 then ext_hon p kw h left right a l ps stored1 stored2 big test
    else ext_dis p kw h left right a l ps stored1 stored2 big test

let ext_law (p:C.primitives) (kw:nat) (h:R.hybrid) (ml:nat) (left right:H.handle)
  (l:plocal) (ps:DP.prf_state)
  (big:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real)
  : Lemma (requires inv2 h l ps /\ PJ.agrees (inv h) gproj big test)
      (ensures lawq p kw (pextract p false ml left right l) (pextract p true ml left right l)
        ps (fproj (dh_entries l.lst) ps) big test)
  = let hd = H.Extract HS left right in
    let es = dh_entries l.lst in
    if not (H.valid hd) || H.level hd > ml then
      law_code #H.handle p kw (inv h) O.Fail l ps big test
    else match H.algorithm hd with
    | None -> law_code #H.handle p kw (inv h) O.Fail l ps big test
    | Some a ->
      ext_names left right;
      let k1 (stored1:K.tagged & bool)
        : Lemma (get_post (l.lst.B.stores ESALT) left stored1 ==>
            lawq p kw (pextract_1 p false hd right a l stored1) (pextract_1 p true hd right a l stored1)
              ps (fproj es ps) big test)
        = introduce get_post (l.lst.B.stores ESALT) left stored1 ==>
            lawq p kw (pextract_1 p false hd right a l stored1) (pextract_1 p true hd right a l stored1)
              ps (fproj es ps) big test
          with begin
            let k2 (stored2:K.tagged & bool)
              : Lemma (get_post (l.lst.B.stores DH) right stored2 ==>
                  lawq p kw (pextract_2 p false hd a l stored1 stored2) (pextract_2 p true hd a l stored1 stored2)
                    ps (fproj es ps) big test)
              = introduce get_post (l.lst.B.stores DH) right stored2 ==>
                  lawq p kw (pextract_2 p false hd a l stored1 stored2) (pextract_2 p true hd a l stored1 stored2)
                    ps (fproj es ps) big test
                with ext2_law p kw h left right a l ps stored1 stored2 big test in
            FStar.Classical.forall_intro k2;
            get_sup right (l.lst.B.stores DH);
            law_bind_sample p kw (K.get right (l.lst.B.stores (H.name_of right)))
              (pextract_2 p false hd a l stored1) (pextract_2 p true hd a l stored1) ps (fproj es ps) big test
              (get_post (l.lst.B.stores DH) right)
          end in
      FStar.Classical.forall_intro k1;
      get_sup left (l.lst.B.stores ESALT);
      law_bind_sample p kw (K.get left (l.lst.B.stores (H.name_of left)))
        (pextract_1 p false hd right a l) (pextract_1 p true hd right a l) ps (fproj es ps) big test
        (get_post (l.lst.B.stores ESALT) left)
