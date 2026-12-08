module TLS.HybridSODHG2


(* G2 hop: against the ideal check game (abort on late initiators), the
   PRF reduction with bit=false and with bit=true are perfectly
   indistinguishable.  Proof: a state projection that drops random-function
   table entries at honest points, with the invariant of
   TLS.HybridSODHG2Inv preserved by each request. *)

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
open TLS.HybridSODHG2ExtLaw
open TLS.HybridSODHG2Comb
open TLS.HybridSODHG2Gen
open TLS.HybridSODHG2Misc
open TLS.HybridSODHG2Init

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let fin (p:C.primitives) (h:R.hybrid) (ml:nat) (x:PG.sodh_request) (l:plocal) (ps:DP.prf_state)
  (c:check_code (E.result (PG.sodh_response x & plocal)))
  (big:E.result (PG.sodh_response x & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (PG.sodh_response x & (plocal & DP.prf_state)) -> Tot real)
  : Lemma (requires psim p h ml false true x l == c /\ psim p h ml true true x l == c /\
        D.expect (D.map X.merge (E.run c (istep p h.R.kem.KG.key_width) ps)) big ==
        D.expect (D.map X.merge (E.run c (istep p h.R.kem.KG.key_width) (fproj (dh_entries l.lst) ps))) test)
      (ensures D.expect (PL.plifted p h ml false true true x (l,ps)) big ==
        D.expect (PL.plifted p h ml true true true x (gproj (l,ps))) test)
  = ()

let mt (#b:Type0) (big:E.result (b & (plocal & DP.prf_state)) -> Tot real)
  (z:E.result (E.result (b & plocal) & DP.prf_state)) : Tot real = big (X.merge z)

let em (#b:Type0) (d:D.dist (E.result (E.result (b & plocal) & DP.prf_state)))
  (big:E.result (b & (plocal & DP.prf_state)) -> Tot real)
  : Lemma (D.expect (D.map X.merge d) big == D.expect d (mt big))
  = D.expect_map d X.merge big;
    D.expect_ext d (fun x -> big (X.merge x)) (mt big)

let lawq_mt (#b:Type0) (p:C.primitives) (kw:nat) (c1 c2:check_code (E.result (b & plocal)))
  (s1 s2:DP.prf_state) (big test:E.result (b & (plocal & DP.prf_state)) -> Tot real)
  : Lemma (requires lawq p kw c1 c2 s1 s2 big test)
      (ensures D.expect (E.run c1 (istep p kw) s1) (mt big) == D.expect (E.run c2 (istep p kw) s2) (mt test))
  = em (E.run c1 (istep p kw) s1) big;
    em (E.run c2 (istep p kw) s2) test

let fin3 (p:C.primitives) (h:R.hybrid) (ml:nat) (x:PG.sodh_request) (l:plocal) (ps:DP.prf_state)
  (big:E.result (PG.sodh_response x & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (PG.sodh_response x & (plocal & DP.prf_state)) -> Tot real)
  : Lemma (requires
        D.expect (E.run (psim p h ml false true x l) (istep p h.R.kem.KG.key_width) ps) (mt big) ==
        D.expect (E.run (psim p h ml true true x l) (istep p h.R.kem.KG.key_width) (fproj (dh_entries l.lst) ps)) (mt test))
      (ensures D.expect (PL.plifted p h ml false true true x (l,ps)) big ==
        D.expect (PL.plifted p h ml true true true x (gproj (l,ps))) test)
  = let kw = h.R.kem.KG.key_width in
    em (E.run (psim p h ml false true x l) (istep p kw) ps) big;
    em (E.run (psim p h ml true true x l) (istep p kw) (fproj (dh_entries l.lst) ps)) test

let law_ext (p:C.primitives) (h:R.hybrid) (ml:nat) (x:PG.sodh_request) (left right:H.handle)
  (l:plocal) (ps:DP.prf_state)
  (big:E.result (PG.sodh_response x & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (PG.sodh_response x & (plocal & DP.prf_state)) -> Tot real)
  : Lemma (requires x == PG.ExtractHS left right /\ inv2 h l ps /\ PJ.agrees (inv h) gproj big test)
      (ensures D.expect (PL.plifted p h ml false true true x (l,ps)) big ==
        D.expect (PL.plifted p h ml true true true x (gproj (l,ps))) test)
  = ext_law p h.R.kem.KG.key_width h ml left right l ps big test;
    let kw = h.R.kem.KG.key_width in
    let s2 = fproj (dh_entries l.lst) ps in
    assert_norm (PG.sodh_response (PG.ExtractHS left right) == H.handle);
    em #H.handle (E.run (pextract p false ml left right l) (istep p kw) ps) big;
    em #H.handle (E.run (pextract p true ml left right l) (istep p kw) s2) test;
    em #(PG.sodh_response x) (E.run (psim p h ml false true x l) (istep p kw) ps) big;
    em #(PG.sodh_response x) (E.run (psim p h ml true true x l) (istep p kw) s2) test;
    assert (psim p h ml false true x l == pextract p false ml left right l);
    assert (D.expect (E.run (psim p h ml false true x l) (istep p kw) ps) (mt #(PG.sodh_response x) big) ==
      D.expect (E.run (pextract p false ml left right l) (istep p kw) ps) (mt #H.handle big));
    assert (D.expect (E.run (psim p h ml true true x l) (istep p kw) s2) (mt #(PG.sodh_response x) test) ==
      D.expect (E.run (pextract p true ml left right l) (istep p kw) s2) (mt #H.handle test));
    lawq_mt p kw (pextract p false ml left right l) (pextract p true ml left right l) ps s2 big test;
    fin3 p h ml x l ps big test

let law (p:C.primitives) (h:R.hybrid) (ml:nat) (x:PG.sodh_request) (y:plocal & DP.prf_state)
  (big:E.result (PG.sodh_response x & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (PG.sodh_response x & (plocal & DP.prf_state)) -> Tot real)
  : Lemma (requires inv h y /\ PJ.agrees (inv h) gproj big test)
      (ensures D.expect (PL.plifted p h ml false true true x y) big ==
        D.expect (PL.plifted p h ml true true true x (gproj y)) test)
  = let (l,ps) = y in
    let kw = h.R.kem.KG.key_width in
    let es = dh_entries l.lst in
    match x with
    | PG.GenerateDH g ->
      gen_sup p kw h g l ps; gen_safe h true g l es;
      let c : check_code (E.result (PG.sodh_response x & plocal)) = pgenerate h true g l in
      law_code p kw (inv h) c l ps big test;
      fin p h ml x l ps c big test
    | PG.CombineDH a b ->
      comb_sup p kw h a b l ps; comb_safe p h a b l;
      let c : check_code (E.result (PG.sodh_response x & plocal)) = pcombine p h a b l in
      law_code p kw (inv h) c l ps big test;
      fin p h ml x l ps c big test
    | PG.ExtractHS left right -> law_ext p h ml x left right l ps big test
    | PG.RegisterSalt hd hon k ->
      let c = PG.sodh_implementation (R.record h) ml false x in
      assert (c == PG.sodh_implementation (R.record h) ml true x);
      (if H.level hd <= ml then salt_sup p kw h (Some (H.level hd)) hd hon k l ps
       else fail_sup #H.handle p kw h l ps);
      safe_local p es c l l.raw;
      law_code p kw (inv h) (plocal_run p c l l.raw) l ps big test
    | PG.ReadHS hd ->
      let c = PG.sodh_implementation (R.record h) ml false x in
      assert (c == PG.sodh_implementation (R.record h) ml true x);
      (if H.level hd <= ml then read_sup p kw h hd l ps
       else fail_sup #(K.tagged & bool) p kw h l ps);
      safe_local p es c l l.raw;
      law_code p kw (inv h) (plocal_run p c l l.raw) l ps big test

(* The G2 hop. *)
let g2 (p:C.primitives) (h:R.hybrid) (ml:nat)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool) (test:bool -> Tot real)
  : Lemma (requires hyp h)
      (ensures D.expect (DPC.check_observe p h.R.kem.KG.key_width true
          (PL.reduction p h ml false true adversary on_win) false) test ==
        D.expect (DPC.check_observe p h.R.kem.KG.key_width true
          (PL.reduction p h ml true true adversary on_win) false) test)
  = PL.reduction_observe p h ml false true true adversary on_win test;
    PL.reduction_observe p h ml true true true adversary on_win test;
    init_inv h; init_proj ();
    PJ.observe adversary (PL.plifted p h ml true true true) (PL.plifted p h ml false true true)
      gproj (inv h) (law p h ml) (plocal_initial, DP.prf_initial) on_win test
