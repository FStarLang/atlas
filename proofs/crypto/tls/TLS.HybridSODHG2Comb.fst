module TLS.HybridSODHG2Comb

(* G2 hop: CombineDH.  The code is the same in both worlds; it never
   evaluates the random function, preserves the invariant, and only adds
   honest DH values whose points are not in the random-function table. *)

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
open TLS.HybridSODHPRFSim
open TLS.HybridSODHG2Run
open TLS.HybridSODHG2Inv
open TLS.HybridSODHG2Local

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* ---------------------------------------------------------------------- *)
(* Canonicalization in the ideal check game.                                *)

let sym_conc_sup (#b:Type0) (p:C.primitives) (kw:nat) (ps:DP.prf_state) (c:nat) (x w:secret)
  (k:bool -> check_code b) (post:E.result (b & DP.prf_state) -> prop)
  : Lemma (requires D.supported (E.run (k false) (istep p kw) ps) post)
      (ensures D.supported (E.run (O.bind (sym_conc kw c x w) k) (istep p kw) ps) post)
  = if L.length w >= kw && snd (L.splitAt kw w) = x then
      ST.hoare_call (DPC.CCheck c (fst (L.splitAt kw w))) (fun z -> O.bind (O.Ret z) k) (istep p kw) ps post
    else ()

let eq_test_sup (#b:Type0) (p:C.primitives) (kw:nat) (ps:DP.prf_state) (a r:secret)
  (k:bool -> check_code b) (post:E.result (b & DP.prf_state) -> prop)
  : Lemma (requires forall (bb:bool). (bb ==> Rep.decode a == Rep.decode r) ==>
        D.supported (E.run (k bb) (istep p kw) ps) post)
      (ensures D.supported (E.run (O.bind (eq_test kw a r) k) (istep p kw) ps) post)
  = match Rep.decode a, Rep.decode r with
    | Rep.Conc _, Rep.Conc _ -> ()
    | Rep.Sym c x, Rep.Conc w -> sym_conc_sup p kw ps c x w k post
    | Rep.Conc w, Rep.Sym c x -> sym_conc_sup p kw ps c x w k post
    | Rep.Sym c x, Rep.Sym d y ->
      if x = y then
        ST.hoare_call (DPC.CSame c d) (fun z -> O.bind (O.Ret z) k) (istep p kw) ps post
      else ()

let cpost (r:secret) (ps:DP.prf_state) (z:E.result (secret & DP.prf_state)) : prop =
  match z with
  | E.Win -> True
  | E.Normal (r',ps') -> ps' == ps /\ Rep.decode r' == Rep.decode r

let rec canon_sup (p:C.primitives) (kw:nat) (ps:DP.prf_state) (es:list (Log.entry DH)) (r:secret)
  : Lemma (ensures D.supported (E.run (canon kw es r) (istep p kw) ps) (cpost r ps)) (decreases es)
  = match es with
    | [] -> ()
    | e::rest ->
      if Rep.eligible e then begin
        canon_sup p kw ps rest r;
        eq_test_sup p kw ps e.Log.value r (canon_k kw e rest r) (cpost r ps)
      end else canon_sup p kw ps rest r

let rec canon_safe (es0:list (Log.entry DH)) (kw:nat) (es:list (Log.entry DH)) (r:secret)
  : Lemma (ensures safe es0 (canon kw es r)) (decreases es)
  = match es with
    | [] -> ()
    | e::rest ->
      if Rep.eligible e then begin
        canon_safe es0 kw rest r;
        let a = e.Log.value in
        (match Rep.decode a, Rep.decode r with
         | Rep.Sym c x, Rep.Conc w | Rep.Conc w, Rep.Sym c x ->
           if L.length w >= kw && snd (L.splitAt kw w) = x then
             safe_invoke es0 (DPC.CCheck c (fst (L.splitAt kw w))) (fun z -> O.Ret z)
         | Rep.Sym c x, Rep.Sym d y ->
           if x = y then safe_invoke es0 (DPC.CSame c d) (fun z -> O.Ret z)
         | _ -> ());
        safe_bind es0 (eq_test kw a r) (canon_k kw e rest r)
      end else canon_safe es0 kw rest r

(* ---------------------------------------------------------------------- *)
(* Stability of the projection.                                             *)

let keep_stable (h:R.hybrid) (l l':plocal) (ps':DP.prf_state) (e:DP.point & secret)
  : Lemma (requires inv2 h l' ps' /\
        (forall (hd:H.raw). Some? (dk l hd) ==> dk l' hd == dk l hd) /\
        ST.keys_logged (l.lst.B.stores DH) /\ ST.honest_keyed (l.lst.B.stores DH) /\
        tab_entry l (fst e) (snd e))
      (ensures keep (dh_entries l'.lst) e == keep (dh_entries l.lst) e)
  = let (c,a,salt,x) = fst e in
    hp_iff (l.lst.B.stores DH) c x;
    hp_iff (l'.lst.B.stores DH) c x;
    eliminate exists (lft rgt:H.raw). tab_at l c a salt x lft rgt
    with begin
      introduce hkey (dk l') c x ==> hkey (dk l) c x
      with begin
        eliminate exists (hd2:H.raw). (match dk l' hd2 with
          | Some s -> s.K.honest /\ Rep.decode s.K.value == Rep.Sym c x | None -> False)
        with begin
          v_unique h l' ps' hd2 rgt c x;
          assert (dk l rgt == dk l' rgt)
        end
      end;
      introduce hkey (dk l) c x ==> hkey (dk l') c x
      with begin
        eliminate exists (hd2:H.raw). (match dk l hd2 with
          | Some s -> s.K.honest /\ Rep.decode s.K.value == Rep.Sym c x | None -> False)
        with assert (dk l' hd2 == dk l hd2)
      end
    end

let fproj_stable (h:R.hybrid) (l l':plocal) (ps':DP.prf_state)
  : Lemma (requires inv2 h l' ps' /\
        (forall (hd:H.raw). Some? (dk l hd) ==> dk l' hd == dk l hd) /\
        ST.keys_logged (l.lst.B.stores DH) /\ ST.honest_keyed (l.lst.B.stores DH) /\
        tab_ok l ps'.DP.table)
      (ensures fproj (dh_entries l'.lst) ps' == fproj (dh_entries l.lst) ps')
  = let aux (e:DP.point & secret)
      : Lemma (L.mem e ps'.DP.table ==> keep (dh_entries l'.lst) e == keep (dh_entries l.lst) e)
      = if L.mem e ps'.DP.table then keep_stable h l l' ps' e in
    FStar.Classical.forall_intro aux;
    filter_ext (keep (dh_entries l'.lst)) (keep (dh_entries l.lst)) ps'.DP.table

(* ---------------------------------------------------------------------- *)
(* After a DH Set.                                                          *)

let dh_post (h:R.hybrid) (l:plocal) (ps:DP.prf_state) (hd:H.handle) (hon:bool) (r:secret)
  (hd':H.handle) (st':K.state DH)
  : Lemma (requires inv2 h l ps /\ dh_val h l.ltable hd ({K.value=r; K.honest=hon}) /\
        ST.set_post Log.Z hd hon r (l.lst.B.stores DH) (E.Normal (hd', st')))
      (ensures (let l' = {l with lst = B.replace l.lst DH st'; raw = l.raw} in
        inv2 h l' ps /\ fproj (dh_entries l'.lst) ps == fproj (dh_entries l.lst) ps))
  = let l' = {l with lst = B.replace l.lst DH st'; raw = l.raw} in
    let t = l.ltable in
    replace_dh l st' l.raw;
    let dv (hd2:H.raw) : Lemma (match dk l' hd2 with None -> True | Some s -> dh_val h t hd2 s) =
      match dk l hd2 with
      | Some _ -> ()
      | None -> () in
    FStar.Classical.forall_intro dv;
    assert (dh_ok h t (dk l'));
    tab_mono l l' ps.DP.table;
    assert (inv2 h l' ps);
    fproj_stable h l l' ps

(* ---------------------------------------------------------------------- *)
(* The value of a combination is well-formed.                               *)

let hon_resp (h:R.hybrid) (l:plocal) (ps:DP.prf_state) (x i ek cs y:nat) (ke_y:pexp)
  : Lemma (requires inv2 h l ps /\ L.mem (x, PInit i ek cs) l.ltable /\ plookup y l.ltable == Some ke_y /\
        h.R.codec.R.role y == R.Resp /\ h.R.codec.R.resp_init y == x)
      (ensures (match ke_y with
        | PResp i' j' ct' c' cs' -> i' == i /\ ct' == h.R.codec.R.resp_ct y /\
          h.R.codec.R.resp_cpub y == h.R.classical.R.cpublic cs' /\ L.mem (y, PResp i' j' ct' c' cs') l.ltable
        | _ -> False))
  = let t = l.ltable in
    plookup_mem y t;
    match ke_y with
    | PInit _ _ _ -> ()
    | PPlain e -> assert (L.mem (y, PPlain e) t)
    | PResp i' j' ct' c' cs' ->
      assert (L.mem (y, PResp i' j' ct' c' cs') t);
      eliminate exists (x0 ek0 cs0:nat). L.mem (x0, PInit i' ek0 cs0) t /\
        y == h.R.codec.R.resp_share x0 ct' (h.R.classical.R.cpublic cs')
      with assert (x0 == x)

let plain_dishonest (h:R.hybrid) (l:plocal) (ps:DP.prf_state) (x y e:nat)
  : Lemma (requires inv2 h l ps /\ L.mem (x, PPlain e) l.ltable)
      (ensures not (Some? (plookup y l.ltable) && R.trusted h x y))
  = let t = l.ltable in
    let co = h.R.codec in
    plookup_mem y t;
    if Some? (plookup y t) && R.paired co y x then begin
      let Some ke_y = plookup y t in
      match ke_y with
      | PInit i ek cs -> assert (L.mem (y, PInit i ek cs) t)
      | PPlain e' -> assert (L.mem (y, PPlain e') t)
      | PResp i j ct c cs -> assert (L.mem (y, PResp i j ct c cs) t)
    end

let comb_good (h:R.hybrid) (l:plocal) (ps:DP.prf_state) (x y:nat) (ke:pexp) (v:Rep.symval)
  : Lemma (requires inv2 h l ps /\ R.group h x == R.group h y /\ plookup x l.ltable == Some ke /\
        pvalue h ke y l == Some v)
      (ensures dh_val h l.ltable (H.dh_handle x y)
        ({K.value = Rep.encode v; K.honest = (Some? (plookup y l.ltable) && R.trusted h x y)}))
  = let t = l.ltable in
    let co = h.R.codec in
    let cl = h.R.classical in
    let hon = Some? (plookup y t) && R.trusted h x y in
    plookup_mem x t;
    match ke with
    | PPlain e -> plain_dishonest h l ps x y e
    | PInit i ek cs ->
      assert (L.mem (x, PInit i ek cs) t);
      assert (co.R.role x == R.Init);
      if co.R.role y = R.Resp then begin
        assert (co.R.resp_init y == x);
        let ct = co.R.resp_ct y in
        pfind_mem i ct t;
        match pfind i ct t with
        | Some k ->
          eliminate exists (w j cs':nat). L.mem (w, PResp i j ct k cs') t
          with begin
            eliminate exists (x0 ek0 cs0:nat). L.mem (x0, PInit i ek0 cs0) t /\
              w == co.R.resp_share x0 ct (cl.R.cpublic cs')
            with begin
              assert (x0 == x /\ cs0 == cs);
              assert (y == co.R.resp_share x ct (co.R.resp_cpub y));
              (if hon then begin
                let Some ke_y = plookup y t in
                hon_resp h l ps x i ek cs y ke_y
              end);
              assert (sym_wit h t (H.dh_handle x y) k (cl.R.cshared cs (co.R.resp_cpub y)) hon)
            end
          end
        | None ->
          if hon then begin
            let Some ke_y = plookup y t in
            hon_resp h l ps x i ek cs y ke_y;
            match ke_y with
            | PResp i' j' ct' c' cs' -> pfind_some i ct y j' c' cs' t
          end
      end
    | PResp i j ct k cs ->
      assert (L.mem (x, PResp i j ct k cs) t);
      eliminate exists (x0 ek cs0:nat). L.mem (x0, PInit i ek cs0) t /\
        x == co.R.resp_share x0 ct (cl.R.cpublic cs)
      with begin
        assert (co.R.role x == R.Resp);
        if co.R.role y = R.Init then begin
          assert (y == x0);
          assert (co.R.init_cpub y == cl.R.cpublic cs0);
          assert (cl.R.cshared cs (cl.R.cpublic cs0) == cl.R.cshared cs0 (cl.R.cpublic cs));
          assert (H.dh_handle x y == H.dh_handle x0 (co.R.resp_share x0 ct (cl.R.cpublic cs)));
          assert (sym_wit h t (H.dh_handle x y) k (cl.R.cshared cs (co.R.init_cpub y)) hon)
        end
      end

(* ---------------------------------------------------------------------- *)
(* Support and safety of CombineDH.                                         *)

let pset_sup (p:C.primitives) (kw:nat) (h:R.hybrid) (x y:nat) (hon:bool) (l:plocal) (ps:DP.prf_state)
  (r:secret)
  : Lemma (requires inv2 h l ps /\ dh_val h l.ltable (H.dh_handle x y) ({K.value=r; K.honest=hon}))
      (ensures D.supported (E.run (pset p x y hon l r) (istep p kw) ps) (postc (inv h) l))
  = let k = {K.algorithm=None; K.value=r} in
    let post = postc #H.handle (inv h) l in
    let aux (hd':H.handle) (st':K.state DH)
      : Lemma (ST.set_post (PG.sodh_policy.B.pattern DH) (H.dh_handle x y) hon r (l.lst.B.stores DH)
            (E.Normal (hd', st')) ==>
          post (E.Normal (E.Normal (hd', {l with lst = B.replace l.lst DH st'; raw = l.raw}), ps)))
      = introduce ST.set_post (PG.sodh_policy.B.pattern DH) (H.dh_handle x y) hon r (l.lst.B.stores DH)
            (E.Normal (hd', st')) ==>
          post (E.Normal (E.Normal (hd', {l with lst = B.replace l.lst DH st'; raw = l.raw}), ps))
        with begin
          assert_norm (PG.sodh_policy.B.pattern DH == Log.Z);
          dh_post h l ps (H.dh_handle x y) hon r hd' st'
        end in
    FStar.Classical.forall_intro_2 aux;
    local_set_sup p kw DH None (H.dh_handle x y) hon k l l.raw ps post

let comb_sup (p:C.primitives) (kw:nat) (h:R.hybrid) (x y:nat) (l:plocal) (ps:DP.prf_state)
  : Lemma (requires inv2 h l ps /\ kw == h.R.kem.KG.key_width)
      (ensures D.supported (E.run (pcombine p h x y l) (istep p kw) ps) (postc (inv h) l))
  = if R.group h x <> R.group h y then ()
    else match plookup x l.ltable with
    | None -> ()
    | Some ke ->
      match pvalue h ke y l with
      | None -> ()
      | Some v ->
        let honest = Some? (plookup y l.ltable) && R.trusted h x y in
        comb_good h l ps x y ke v;
        if honest then pset_sup p kw h x y true l ps (Rep.encode v)
        else begin
          let r = Rep.encode v in
          canon_sup p kw ps (dh_entries l.lst) r;
          let k2 (r':secret) : Lemma (cpost r ps (E.Normal (r', ps)) ==>
              D.supported (E.run (pset p x y false l r') (istep p kw) ps) (postc (inv h) l)) =
            introduce cpost r ps (E.Normal (r', ps)) ==>
              D.supported (E.run (pset p x y false l r') (istep p kw) ps) (postc (inv h) l)
            with pset_sup p kw h x y false l ps r' in
          FStar.Classical.forall_intro k2;
          ST.hoare_bind (canon kw (dh_entries l.lst) r) (pset p x y false l) (istep p kw) ps
            (cpost r ps) (postc (inv h) l)
        end

let comb_safe (p:C.primitives) (h:R.hybrid) (x y:nat) (l:plocal)
  : Lemma (safe (dh_entries l.lst) (pcombine p h x y l))
  = if R.group h x <> R.group h y then ()
    else match plookup x l.ltable with
    | None -> ()
    | Some ke ->
      match pvalue h ke y l with
      | None -> ()
      | Some v ->
        let honest = Some? (plookup y l.ltable) && R.trusted h x y in
        let es = dh_entries l.lst in
        if honest then safe_local p es (set_rep x y true (Rep.encode v)) l l.raw
        else begin
          canon_safe es h.R.kem.KG.key_width es (Rep.encode v);
          let aux (r':secret) : Lemma (safe es (pset p x y false l r')) =
            safe_local p es (set_rep x y false r') l l.raw in
          FStar.Classical.forall_intro aux;
          safe_bind es (canon h.R.kem.KG.key_width es (Rep.encode v)) (pset p x y false l)
        end
