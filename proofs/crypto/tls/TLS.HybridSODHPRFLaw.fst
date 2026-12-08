module TLS.HybridSODHPRFLaw

(* The dual-PRF simulator S2 against the real check game is exactly the
   game G1_b = (S1_b against the ideal CCA game):

     cca_observe k true (CC.reduction p h ml b A on_win) false
       == check_observe p kw false (reduction p h ml b false A on_win) false.

   The per-request laws are in TLS.HybridSODHPRFLawGen / LawComb / LawExt. *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module X = SSProve.Context
module P = SSProve.Projection
module A = SSProve.Access
module F = SSProve.Function
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module KG = TLS.KEMGames
module DP = TLS.DualPRFGames
module DPC = TLS.DualPRFCheckGames
module R = TLS.HybridSODHRecord
module HC = TLS.HybridSODHCorrectness
module PJ = TLS.HybridSODHProjection
module S = TLS.HybridSODHSim
module Rep = TLS.HybridSODHRep
module Fr = TLS.HybridSODHPRFFrame
module CC = TLS.HybridSODHCCA
open TLS.HybridSODHPRFSim
open TLS.HybridSODHPRFInv
open TLS.HybridSODHPRFLawGen
open TLS.HybridSODHPRFLawComb
open TLS.HybridSODHPRFLawExt

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold let pright (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  : E.handler PG.sodh_request PG.sodh_response (plocal & DP.prf_state) =
  X.interpret (psim p h ml bit false) (cr p h)

unfold let pleft (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  : E.handler PG.sodh_request PG.sodh_response (S.local & KG.cca_state) =
  X.interpret (S.sim p h ml bit) (ci h)

let law_q (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool) (q:PG.sodh_request)
  (y:plocal & DP.prf_state)
  (big:E.result (PG.sodh_response q & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (PG.sodh_response q & (S.local & KG.cca_state)) -> Tot real)
  : Lemma (requires pinv_h h y /\ PJ.agrees (pinv_h h) (project p) big test)
      (ensures law_at p h (psim p h ml bit false q (fst y)) (S.sim p h ml bit q (fst (project p y))) y big test)
  = let l = fst y in
    let ps = snd y in
    assert (y == (l,ps));
    match q with
    | PG.GenerateDH g ->
      assert (psim p h ml bit false (PG.GenerateDH g) l == pgenerate h false g l)
        by (FStar.Tactics.norm [delta_only [`%psim]; iota; zeta]; FStar.Tactics.trefl ());
      assert (S.sim p h ml bit (PG.GenerateDH g) (fst (project p y)) == S.sim_generate h g (fst (project p y)))
        by (FStar.Tactics.norm [delta_only [`%S.sim]; iota; zeta]; FStar.Tactics.trefl ());
      generate_law p h g l ps big test
    | PG.CombineDH x x' ->
      assert (psim p h ml bit false (PG.CombineDH x x') l == pcombine p h x x' l)
        by (FStar.Tactics.norm [delta_only [`%psim]; iota; zeta]; FStar.Tactics.trefl ());
      assert (S.sim p h ml bit (PG.CombineDH x x') (fst (project p y)) ==
          S.sim_combine p h x x' (fst (project p y)))
        by (FStar.Tactics.norm [delta_only [`%S.sim]; iota; zeta]; FStar.Tactics.trefl ());
      combine_law p h x x' l ps big test
    | PG.ExtractHS left right ->
      assert (psim p h ml bit false (PG.ExtractHS left right) l == pextract p bit ml left right l)
        by (FStar.Tactics.norm [delta_only [`%psim]; iota; zeta]; FStar.Tactics.trefl ());
      assert (S.sim p h ml bit (PG.ExtractHS left right) (fst (project p y)) ==
          S.local_run p (Core.extract bit ml HS left right) (fst (project p y)))
        by (FStar.Tactics.norm [delta_only [`%S.sim; `%PG.sodh_implementation]; iota; zeta];
            FStar.Tactics.trefl ());
      extract_law p h ml bit left right l ps big test
    | PG.RegisterSalt _ _ _ | PG.ReadHS _ ->
      Fr.uses_salt_read h ml bit q;
      assert (psim p h ml bit false q l ==
        plocal_run p (PG.sodh_implementation (R.record h) ml bit q) l l.raw);
      assert (S.sim p h ml bit q (fst (project p y)) ==
        S.local_run p (PG.sodh_implementation (R.record h) ml bit q) (fst (project p y)));
      other_local p h (PG.sodh_implementation (R.record h) ml bit q) l ps big test

let law (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool) (q:PG.sodh_request)
  (y:plocal & DP.prf_state)
  (big:E.result (PG.sodh_response q & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (PG.sodh_response q & (S.local & KG.cca_state)) -> Tot real)
  : Lemma (requires pinv_h h y /\ PJ.agrees (pinv_h h) (project p) big test)
      (ensures D.expect (pright p h ml bit q y) big == D.expect (pleft p h ml bit q (project p y)) test)
  = law_q p h ml bit q y big test;
    let rr = E.run (psim p h ml bit false q (fst y)) (cr p h) (snd y) in
    let lr = E.run (S.sim p h ml bit q (fst (project p y))) (ci h) (snd (project p y)) in
    D.expect_map rr X.merge big;
    D.expect_ext rr (fun x -> big (X.merge x)) (mr big);
    D.expect_map lr X.merge test;
    D.expect_ext lr (fun x -> test (X.merge x)) (mr test)

(* ---------------------------------------------------------------------- *)
(* Initial state.                                                           *)

let rec entries_round (es:list (Log.entry DH))
  : Lemma (L.map (Rep.map_entry (Rep.rho [])) (L.map (Rep.map_entry enc_conc) es) == es)
  = match es with [] -> () | _::rest -> entries_round rest

let rec list_round (vs:list secret)
  : Lemma (L.map (Rep.rho []) (L.map enc_conc vs) == vs)
  = match vs with [] -> () | _::rest -> list_round rest

let keys_round (k:H.raw -> option K.stored)
  : Lemma (requires k == (fun (hh:H.raw) -> k hh))
      (ensures Rep.map_keys (Rep.rho []) (Rep.map_keys enc_conc k) == k)
  = let aux (hh:H.raw) : Lemma (Rep.map_keys (Rep.rho []) (Rep.map_keys enc_conc k) hh == k hh)
      = match k hh with Some _ -> () | None -> () in
    FStar.Classical.forall_intro aux;
    F.abstract_ext #H.raw #(fun _ -> option K.stored) (Rep.map_keys (Rep.rho []) (Rep.map_keys enc_conc k)) k;
    map_keys_eta (Rep.rho []) (Rep.map_keys enc_conc k)

let state_round (d:K.state DH)
  : Lemma (requires d.K.keys == (fun (hh:H.raw) -> d.K.keys hh))
      (ensures Rep.map_state (Rep.rho []) (Rep.map_state enc_conc d) == d)
  = keys_round d.K.keys;
    entries_round d.K.log.Log.entries;
    list_round d.K.log.Log.mapped

let initial_keys_eta ()
  : Lemma ((B.initial.B.stores DH).K.keys == (fun (hh:H.raw) -> (B.initial.B.stores DH).K.keys hh))
  = assert ((B.initial.B.stores DH).K.keys == (fun (hh:H.raw) -> (B.initial.B.stores DH).K.keys hh))
      by (FStar.Tactics.norm [delta_only [`%B.initial; `%B.initial_store; `%B.seed]; iota; zeta];
          FStar.Tactics.trefl ())

let initial_stores_eta ()
  : Lemma (B.initial.B.stores == (fun (other:name) -> B.initial.B.stores other))
  = assert (B.initial.B.stores == (fun (other:name) -> B.initial.B.stores other))
      by (FStar.Tactics.norm [delta_only [`%B.initial]; iota];
          FStar.Tactics.trefl ())

let project_initial (p:C.primitives)
  : Lemma (project p (plocal_initial, DP.prf_initial) == (S.local_initial, KG.cca_initial))
  = let m1 = Rep.map_state enc_conc (B.initial.B.stores DH) in
    assert (Rep.fix enc_conc B.initial == B.replace B.initial DH m1);
    assert ((B.replace B.initial DH m1).B.stores DH == m1);
    assert (Rep.fix (Rep.rho []) (B.replace B.initial DH m1) ==
      B.replace (B.replace B.initial DH m1) DH (Rep.map_state (Rep.rho []) m1));
    B.replace_twice B.initial DH m1 (Rep.map_state (Rep.rho []) m1);
    initial_keys_eta ();
    state_round (B.initial.B.stores DH);
    initial_stores_eta ();
    B.replace_self B.initial DH;
    assert (Rep.fix (Rep.rho []) (Rep.fix enc_conc B.initial) == B.initial);
    assert (Rep.proj (Rep.rho []) [] (Rep.fix enc_conc B.initial) == B.initial)

let rec enc_entries_ok (es:list (Log.entry DH))
  : Lemma (log_ok 0 (L.map (Rep.map_entry enc_conc) es))
  = match es with [] -> () | _::rest -> enc_entries_ok rest

let rec enc_list_ok (vs:list secret)
  : Lemma (list_ok 0 (L.map enc_conc vs))
  = match vs with [] -> () | _::rest -> enc_list_ok rest

let rec enc_inj_with (keys:list secret) (w:secret) (es:list (Log.entry DH))
  : Lemma (inj_with keys (enc_conc w) (L.map (Rep.map_entry enc_conc) es))
  = match es with [] -> () | _::rest -> enc_inj_with keys w rest

let rec enc_inj (keys:list secret) (es:list (Log.entry DH))
  : Lemma (inj keys (L.map (Rep.map_entry enc_conc) es))
  = match es with
    | [] -> ()
    | e::rest -> enc_inj_with keys e.Log.value rest; enc_inj keys rest

let pinv_initial (kw:nat)
  : Lemma (pinv kw (plocal_initial, DP.prf_initial))
  = let d = B.initial.B.stores DH in
    let m1 = Rep.map_state enc_conc d in
    assert (plocal_initial.lst.B.stores DH == m1);
    enc_entries_ok d.K.log.Log.entries;
    enc_list_ok d.K.log.Log.mapped;
    enc_inj [] d.K.log.Log.entries;
    assert (store_ok 0 m1)

(* ---------------------------------------------------------------------- *)
(* The check game never Wins.                                               *)

let ins_k (s:DP.prf_state) (pt:DP.point) (v:secret) : D.dist (E.result (secret & DP.prf_state)) =
  D.Return (E.Normal (v,{s with DP.table=(pt,v)::s.DP.table}))

let prf_eval_ideal (p:C.primitives) (kw:nat) (i:nat) (a:hash_algorithm) (salt suffix:secret)
  (s:DP.prf_state)
  : Lemma (DP.prf_step p kw true (DP.PEval i a salt suffix) s ==
      (if i < L.length s.DP.keys then
        (match DP.lookup (i,a,salt,suffix) s.DP.table with
         | Some v -> D.Return (E.Normal (v,s))
         | None -> D.bind (uniform (width a)) (ins_k s (i,a,salt,suffix)))
       else D.Abort))
  = assert (DP.prf_step p kw true (DP.PEval i a salt suffix) s ==
      (if i < L.length s.DP.keys then
        (match DP.lookup (i,a,salt,suffix) s.DP.table with
         | Some v -> D.Return (E.Normal (v,s))
         | None -> D.bind (uniform (width a)) (ins_k s (i,a,salt,suffix)))
       else D.Abort))
      by (FStar.Tactics.norm [delta_only [`%DP.prf_step; `%ins_k]; iota; zeta]; FStar.Tactics.trefl ())

let check_winless (p:C.primitives) (kw:nat) (bit:bool) : Lemma (CC.winless (DPC.check_step p kw bit)) =
  let aux (x:DPC.check_request) (s:DP.prf_state)
    : Lemma (D.supported (DPC.check_step p kw bit x s) CC.normal) =
    match x with
    | DPC.CNewKey ->
      CC.bind_normal (uniform kw) (fun key ->
        D.Return #(E.result (nat & DP.prf_state)) (E.Normal (L.length s.DP.keys, {s with DP.keys=L.append s.DP.keys [key]})))
    | DPC.CEval i a salt suffix ->
      if i < L.length s.DP.keys && bit then
        match DP.lookup (i,a,salt,suffix) s.DP.table with
        | Some _ -> ()
        | None ->
          DPC.check_step_plain p kw bit i a salt suffix s;
          prf_eval_ideal p kw i a salt suffix s;
          CC.bind_normal (uniform (width a)) (ins_k s (i,a,salt,suffix))
      else ()
    | _ -> () in
  FStar.Classical.forall_intro_2 aux

(* ---------------------------------------------------------------------- *)
(* Glue.                                                                    *)

let reduce_observe (#q #q' #local #external:Type0) (#r:q -> Type0) (#r':q' -> Type0)
  (adversary:O.code q r bool)
  (impl:(x:q -> local -> O.code q' r' (E.result (r x & local))))
  (step:E.handler q' r' external) (l0:local) (s0:external) (on_win:bool) (test:bool -> Tot real)
  : Lemma (D.expect (E.observe (O.bind (X.reduce adversary impl l0) (fun o -> O.Ret (E.resolve on_win o)))
        step (D.Return s0) on_win) test ==
      D.expect (E.observe adversary (X.interpret impl step) (D.Return (l0,s0)) on_win) test)
  = E.observe_return adversary (X.interpret impl step) (l0,s0) on_win;
    D.expect_map (E.run adversary (X.interpret impl step) (l0,s0)) (E.resolve on_win) test;
    X.sound adversary impl step l0 s0 (fun x -> test (E.resolve on_win x));
    X.resolve_observe (X.reduce adversary impl l0) step s0 on_win test

let reduction (p:C.primitives) (h:R.hybrid) (ml:nat) (bit abort:bool)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool)
  : O.code DPC.check_request DPC.check_response bool =
  O.bind (X.reduce adversary (psim p h ml bit abort) plocal_initial)
    (fun outcome -> O.Ret (E.resolve on_win outcome))

let glue (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool) (test:bool -> Tot real)
  : Lemma (D.expect (KG.cca_observe h.R.kem true (CC.reduction p h ml bit adversary on_win) false) test ==
      D.expect (DPC.check_observe p h.R.kem.KG.key_width false (reduction p h ml bit false adversary on_win) false) test)
  = let kw = h.R.kem.KG.key_width in
    CC.step_winless h.R.kem true;
    check_winless p kw false;
    CC.observe_winless (CC.reduction p h ml bit adversary on_win) (ci h) KG.cca_initial false on_win test;
    CC.observe_winless (reduction p h ml bit false adversary on_win) (cr p h) DP.prf_initial false on_win test;
    reduce_observe adversary (S.sim p h ml bit) (ci h) S.local_initial KG.cca_initial on_win test;
    reduce_observe adversary (psim p h ml bit false) (cr p h) plocal_initial DP.prf_initial on_win test;
    pinv_initial kw;
    project_initial p;
    PJ.observe adversary (pleft p h ml bit) (pright p h ml bit) (project p) (pinv_h h)
      (law p h ml bit) (plocal_initial, DP.prf_initial) on_win test

(* The reduction against either check game, as the adversary against the
   lifted simulator. *)
unfold let plifted (p:C.primitives) (h:R.hybrid) (ml:nat) (bit abort cbit:bool)
  : E.handler PG.sodh_request PG.sodh_response (plocal & DP.prf_state) =
  X.interpret (psim p h ml bit abort) (DPC.check_step p h.R.kem.KG.key_width cbit)

let reduction_observe (p:C.primitives) (h:R.hybrid) (ml:nat) (bit abort cbit:bool)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool) (test:bool -> Tot real)
  : Lemma (D.expect (DPC.check_observe p h.R.kem.KG.key_width cbit
        (reduction p h ml bit abort adversary on_win) false) test ==
      D.expect (E.observe adversary (plifted p h ml bit abort cbit)
        (D.Return (plocal_initial, DP.prf_initial)) on_win) test)
  = check_winless p h.R.kem.KG.key_width cbit;
    CC.observe_winless (reduction p h ml bit abort adversary on_win)
      (DPC.check_step p h.R.kem.KG.key_width cbit) DP.prf_initial false on_win test;
    reduce_observe adversary (psim p h ml bit abort) (DPC.check_step p h.R.kem.KG.key_width cbit)
      plocal_initial DP.prf_initial on_win test
