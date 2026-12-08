module TLS.HybridSODHPRFLawComb

(* The dual-PRF simulator S2 (real check game) against S1 (ideal CCA game):
   CombineDH, and the generic law for local Core code. *)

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
open TLS.HybridSODHPRFSim
open TLS.HybridSODHPRFInv
open TLS.HybridSODHPRFLawGen

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* ---------------------------------------------------------------------- *)
(* Canonical representations.                                               *)

let rec lookup_none_mem (hd:H.raw) (es:list (Log.entry DH)) (e:Log.entry DH)
  : Lemma (requires Log.lookup hd es == None /\ L.mem e es) (ensures e.Log.source <> hd)
  = match es with
    | e'::rest -> if e = e' then () else lookup_none_mem hd rest e

let rec remove_none (hd:H.raw) (es:list (Log.entry DH))
  : Lemma (requires Log.lookup hd es == None) (ensures Log.remove hd es == es)
  = match es with [] -> () | _::rest -> remove_none hd rest

let rec canon_rho (keys:list secret) (es:list (Log.entry DH)) (r:secret)
  : Lemma (Rep.rho keys (canon_spec keys es r) == Rep.rho keys r)
  = match es with [] -> () | _::rest -> canon_rho keys rest r

let rec canon_idem (keys:list secret) (es:list (Log.entry DH)) (r:secret)
  : Lemma (canon_spec keys es (canon_spec keys es r) == canon_spec keys es r)
  = match es with
    | [] -> ()
    | e::rest ->
      if Rep.eligible e && eqv keys e.Log.value r then ()
      else (canon_rho keys rest r; canon_idem keys rest r)

let rec canon_fm (keys:list secret) (lvl:nat) (used:bool) (es:list (Log.entry DH)) (r:secret)
  : Lemma (requires canon_spec keys es r == r /\
        Log.find_mapping Log.Unlimited lvl false r used es == None)
      (ensures inj_with keys r es)
  = match es with
    | [] -> ()
    | e::rest ->
      if Rep.eligible e && eqv keys e.Log.value r then ()
      else canon_fm keys lvl used rest r

(* ---------------------------------------------------------------------- *)
(* The DH store after a Set.                                                *)

let keys_ok_install (n:nat) (s:K.state DH) (hd target:H.handle) (honest:bool) (r:secret)
  (log:Log.log DH)
  : Lemma (requires keys_ok n s.K.keys /\ rep_ok n r)
      (ensures keys_ok n (K.install s hd target honest r log).K.keys)
  = if target = hd then begin
      Rep.install_ifn s hd honest r log;
      let k' = Rep.ifn s.K.keys hd honest r in
      let per (hh:H.raw) : Lemma (match k' hh with Some st -> rep_ok n st.K.value | None -> true)
        = assert (k' hh == Rep.ifv s.K.keys hd honest r hh) in
      FStar.Classical.forall_intro per
    end

let shape_ok (keys:list secret) (hd:H.handle) (honest:bool) (r:secret) (st:K.state DH)
  : Lemma (requires store_ok (L.length keys) st /\ inj keys st.K.log.Log.entries /\
        rep_ok (L.length keys) r /\ (honest \/ canon_spec keys st.K.log.Log.entries r == r))
      (ensures (match Rep.set_shape hd honest r st with
        | Some (E.Normal (_,st')) -> store_ok (L.length keys) st' /\ inj keys st'.K.log.Log.entries
        | _ -> True))
  = let n = L.length keys in
    let es = st.K.log.Log.entries in
    if H.name_of hd <> DH || not (K.acceptable hd ({K.algorithm = None; K.value = r})) then ()
    else match Log.query hd st.K.log with
      | Some _ -> ()
      | None ->
        Log.query_none hd st.K.log;
        remove_none hd es;
        let used = L.mem r st.K.log.Log.mapped in
        Rep.collision_z (H.level hd) honest r es;
        Log.mapping_witness Log.Unlimited (H.level hd) honest r used es;
        match Log.find_mapping Log.Unlimited (H.level hd) honest r used es with
        | Some old ->
          lookup_none_mem hd es old;
          let e' : Log.entry DH = {Log.source=hd; Log.target=old.Log.target; Log.honest=honest; Log.value=r} in
          let log' : Log.log DH = {Log.entries = e'::es; Log.mapped = r::st.K.log.Log.mapped} in
          assert (Log.unq Log.Z Log.Unlimited hd honest r st.K.log == Log.Logged old.Log.target log');
          keys_ok_install n st hd old.Log.target honest r log'
        | None ->
          (if not honest then canon_fm keys (H.level hd) used es r);
          let e' : Log.entry DH = {Log.source=hd; Log.target=hd; Log.honest=honest; Log.value=r} in
          let log' : Log.log DH = {Log.entries = e'::es; Log.mapped = st.K.log.Log.mapped} in
          assert (Log.unq Log.Z Log.Unlimited hd honest r st.K.log == Log.Logged hd log');
          keys_ok_install n st hd hd honest r log'

let dh_ok (keys:list secret) (x:E.result (H.handle & B.state)) : prop =
  match x with
  | E.Win -> True
  | E.Normal (_,st) -> store_ok (L.length keys) (st.B.stores DH) /\ inj keys (dh_entries st)

let set_support (p:C.primitives) (keys:list secret) (hd:H.handle) (honest:bool) (r:secret) (s:B.state)
  : Lemma (requires store_ok (L.length keys) (s.B.stores DH) /\ inj keys (dh_entries s) /\
        rep_ok (L.length keys) r /\ (honest \/ canon_spec keys (dh_entries s) r == r))
      (ensures D.supported (B.step p PG.sodh_policy
          (B.Set DH None hd honest ({K.algorithm = None; K.value = r})) s) (dh_ok keys))
  = Rep.set_dh_step p hd honest r s;
    Rep.dh_set_shape hd honest r (s.B.stores DH);
    shape_ok keys hd honest r (s.B.stores DH);
    let o = Rep.set_shape hd honest r (s.B.stores DH) in
    D.supported_map (Rep.of_shape o) (B.lift_store s DH) (dh_ok keys)

(* ---------------------------------------------------------------------- *)
(* Local Core code on both sides.                                           *)

let gR (#a:Type0) (big:E.result (a & (plocal & DP.prf_state)) -> Tot real) (ps:DP.prf_state)
  (x:E.result (a & plocal)) : real =
  match x with E.Win -> big E.Win | E.Normal (v,n) -> big (E.Normal (v,(n,ps)))

let gL (#a:Type0) (test:E.result (a & (S.local & KG.cca_state)) -> Tot real) (users:KG.cca_state)
  (x:E.result (a & S.local)) : real =
  match x with E.Win -> test E.Win | E.Normal (v,n) -> test (E.Normal (v,(n,users)))

let rl (#a:Type0) (big:E.result (a & (plocal & DP.prf_state)) -> Tot real) (ps:DP.prf_state)
  (l:plocal) (raw:list C.input) (x:E.result (a & B.state)) : real =
  gR big ps (plift l raw x)

let ll (#a:Type0) (test:E.result (a & (S.local & KG.cca_state)) -> Tot real) (users:KG.cca_state)
  (t:S.ktable) (x:E.result (a & B.state)) : real =
  gL test users (S.lift t x)

let right_local (#a:Type0) (p:C.primitives) (h:R.hybrid) (code:O.code B.request B.response a)
  (l:plocal) (raw:list C.input) (ps:DP.prf_state) (big:E.result (a & (plocal & DP.prf_state)) -> Tot real)
  : Lemma (D.expect (E.run (plocal_run p code l raw) (cr p h) ps) (mr big) ==
      D.expect (E.run code (HC.core_step p) l.lst) (rl big ps l raw))
  = let d = D.map (plift l raw) (E.run code (HC.core_step p) l.lst) in
    assert (plocal_run p code l raw == O.sample d);
    X.sample_sound d (cr p h) ps big;
    D.expect_ext (E.run (O.sample d) (cr p h) ps) (mr big) (fun x -> big (X.merge x));
    D.expect_ext d (fun x -> match x with | E.Win -> big E.Win
         | E.Normal (value,next) -> big (E.Normal (value,(next,ps)))) (gR big ps);
    D.expect_map_as (E.run code (HC.core_step p) l.lst) (plift l raw) (gR big ps) (rl big ps l raw)

let left_local (#a:Type0) (p:C.primitives) (h:R.hybrid) (code:O.code B.request B.response a)
  (l1:S.local) (users:KG.cca_state) (test:E.result (a & (S.local & KG.cca_state)) -> Tot real)
  : Lemma (D.expect (E.run (S.local_run p code l1) (ci h) users) (mr test) ==
      D.expect (E.run code (HC.core_step p) l1.S.lst) (ll test users l1.S.ltable))
  = let d = D.map (S.lift l1.S.ltable) (E.run code (HC.core_step p) l1.S.lst) in
    assert (S.local_run p code l1 == O.sample d);
    X.sample_sound d (ci h) users test;
    D.expect_ext (E.run (O.sample d) (ci h) users) (mr test) (fun x -> test (X.merge x));
    D.expect_ext d (fun x -> match x with | E.Win -> test E.Win
         | E.Normal (value,next) -> test (E.Normal (value,(next,users)))) (gL test users);
    D.expect_map_as (E.run code (HC.core_step p) l1.S.lst) (S.lift l1.S.ltable) (gL test users)
      (ll test users l1.S.ltable)

(* ---------------------------------------------------------------------- *)
(* Set DH.                                                                  *)

let set_point (p:C.primitives) (h:R.hybrid) (l:plocal) (ps:DP.prf_state)
  (big:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (H.handle & (S.local & KG.cca_state)) -> Tot real)
  (x:E.result (H.handle & B.state))
  : Lemma (requires pinv_h h (l,ps) /\ PJ.agrees (pinv_h h) (project p) big test /\ dh_ok ps.DP.keys x)
      (ensures rl big ps l l.raw x ==
        ll test l.users (fst (project p (l,ps))).S.ltable
          (Rep.lift_res (Rep.rho ps.DP.keys) (ctable p ps.DP.keys l.raw) x))
  = match x with
    | E.Win -> assert (PJ.post_inv (pinv_h h) (E.Win #(H.handle & (plocal & DP.prf_state))))
    | E.Normal (v,st) ->
      let l' = {l with lst=st; raw=l.raw} in
      assert (pinv_h h (l',ps));
      assert (PJ.post_inv (pinv_h h) (E.Normal #(H.handle & (plocal & DP.prf_state)) (v,(l',ps))))

let set_law (p:C.primitives) (h:R.hybrid) (x y:nat) (hon:bool) (l:plocal) (ps:DP.prf_state) (r:secret)
  (big:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (H.handle & (S.local & KG.cca_state)) -> Tot real)
  : Lemma (requires pinv_h h (l,ps) /\ PJ.agrees (pinv_h h) (project p) big test /\
        rep_ok (L.length ps.DP.keys) r /\
        (hon \/ canon_spec ps.DP.keys (dh_entries l.lst) r == r) /\
        hon == (Some? (S.lookup y (fst (project p (l,ps))).S.ltable) && R.trusted h x y))
      (ensures D.expect (E.run (pset p x y hon l r) (cr p h) ps) (mr big) ==
        D.expect (E.run (S.local_run p (S.set_dh h x y (fst (project p (l,ps))).S.ltable
          (Rep.rho ps.DP.keys r)) (fst (project p (l,ps)))) (ci h) l.users) (mr test))
  = let keys = ps.DP.keys in
    let f = Rep.rho keys in
    let crypto = ctable p keys l.raw in
    let l1 = fst (project p (l,ps)) in
    let hd = H.dh_handle x y in
    let q = B.Set DH None hd hon ({K.algorithm = None; K.value = r}) in
    let q' = B.Set DH None hd hon ({K.algorithm = None; K.value = f r}) in
    right_local p h (set_rep x y hon r) l l.raw ps big;
    left_local p h (S.set_dh h x y l1.S.ltable (f r)) l1 l.users test;
    E.run_invoke #B.request #B.state #B.response q (HC.core_step p) l.lst;
    E.run_invoke #B.request #B.state #B.response q' (HC.core_step p) l1.S.lst;
    assert (S.set_dh h x y l1.S.ltable (f r) == O.invoke #B.request #B.response q');
    assert (l1.S.lst == Rep.proj f crypto l.lst);
    (if not hon then canon_agree keys (dh_entries l.lst) r);
    Rep.set_dh_map p f crypto hd hon r l.lst (ll test l.users l1.S.ltable);
    set_support p keys hd hon r l.lst;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (set_point p h l ps big test));
    D.supported_mono (HC.core_step p q l.lst) (dh_ok keys)
      (fun z -> rl big ps l l.raw z == ll test l.users l1.S.ltable (Rep.lift_res f crypto z));
    D.expect_supported_ext (HC.core_step p q l.lst) (rl big ps l l.raw)
      (fun z -> ll test l.users l1.S.ltable (Rep.lift_res f crypto z))

(* ---------------------------------------------------------------------- *)
(* The value of a combination.                                              *)

let vmap (keys:list secret) (o:option Rep.symval) : option secret =
  match o with None -> None | Some v -> Some (Rep.real_of keys v)

let dans (k:KG.kem) (users:KG.cca_state) (i ct:nat) : option secret =
  match KG.get users i with
  | Some u -> if KG.refused_ct ct u.KG.challenges then None else Some (k.KG.decaps u.KG.seed ct)
  | None -> None

let decaps_ideal (k:KG.kem) (users:KG.cca_state) (i ct:nat)
  : Lemma (KG.cca_step k true (KG.Decaps i ct) users == D.Return (E.Normal (dans k users i ct, users)))
  = match KG.get users i with
    | Some u -> ()
    | None -> ()

let value_run (h:R.hybrid) (keys:list secret) (l:plocal) (ke:pexp) (y:nat)
  : Lemma (E.run (S.sim_value h (resolve keys ke) y (L.map (resolve_entry keys) l.ltable)) (ci h) l.users ==
      D.Return (E.Normal (vmap keys (pvalue h ke y l), l.users)))
  = let c = h.R.codec in
    match ke with
    | PPlain _ -> ()
    | PInit i _ cs ->
      if c.R.role y = R.Resp then begin
        let ct = c.R.resp_ct y in
        let xv = h.R.classical.R.cshared cs (c.R.resp_cpub y) in
        find_resolve keys i ct l.ltable;
        match pfind i ct l.ltable with
        | Some _ -> ()
        | None ->
          decaps_ideal h.R.kem l.users i ct;
          E.call_normal (KG.Decaps i ct) (S.decaps_cont xv) (ci h) l.users l.users
            (dans h.R.kem l.users i ct)
      end
    | PResp _ _ _ _ _ -> ()

let pvalue_ok (h:R.hybrid) (n:nat) (ke:pexp) (y:nat) (l:plocal)
  : Lemma (requires table_ok n l.ltable /\ (match ke with PResp _ _ _ c _ -> c < n | _ -> True))
      (ensures (match pvalue h ke y l with Some v -> rep_ok n (Rep.encode v) | None -> True))
  = match ke with
    | PInit i _ _ -> pfind_ok n i (h.R.codec.R.resp_ct y) l.ltable
    | _ -> ()

(* ---------------------------------------------------------------------- *)
(* Combine.                                                                 *)

let comb_r (h:R.hybrid) (l:plocal) (keys:list secret) (x y:nat) (v:Rep.symval) : bool & secret =
  let hon = Some? (plookup y l.ltable) && R.trusted h x y in
  (hon, (if hon then Rep.encode v else canon_spec keys (dh_entries l.lst) (Rep.encode v)))

let comb_right (p:C.primitives) (h:R.hybrid) (x y:nat) (l:plocal) (ps:DP.prf_state)
  (big:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real) (ke:pexp) (v:Rep.symval)
  : Lemma (requires pinv_h h (l,ps) /\ R.group h x == R.group h y /\ plookup x l.ltable == Some ke /\
        pvalue h ke y l == Some v)
      (ensures D.expect (E.run (pcombine p h x y l) (cr p h) ps) (mr big) ==
        D.expect (E.run (pset p x y (fst (comb_r h l ps.DP.keys x y v)) l
          (snd (comb_r h l ps.DP.keys x y v))) (cr p h) ps) (mr big))
  = let keys = ps.DP.keys in
    let n = L.length keys in
    let kw = h.R.kem.KG.key_width in
    let hon = Some? (plookup y l.ltable) && R.trusted h x y in
    if hon then ()
    else begin
      let es = dh_entries l.lst in
      plookup_ok n x l.ltable;
      pvalue_ok h n ke y l;
      canon_real p kw ps es (Rep.encode v);
      E.run_bind (canon kw es (Rep.encode v)) (pset p x y false l) (cr p h) ps (mr big);
      E.expect_bind (E.run (canon kw es (Rep.encode v)) (cr p h) ps)
        (fun xs -> E.run (pset p x y false l (fst xs)) (cr p h) (snd xs)) (mr big)
    end

let comb_left (p:C.primitives) (h:R.hybrid) (x y:nat) (l1:S.local) (users:KG.cca_state)
  (test:E.result (H.handle & (S.local & KG.cca_state)) -> Tot real) (ke:S.kexp) (ov:option secret)
  : Lemma (requires R.group h x == R.group h y /\ S.lookup x l1.S.ltable == Some ke /\
        E.run (S.sim_value h ke y l1.S.ltable) (ci h) users == D.Return (E.Normal (ov, users)))
      (ensures D.expect (E.run (S.sim_combine p h x y l1) (ci h) users) (mr test) ==
        D.expect (E.run (S.combine_cont p h x y l1 ov) (ci h) users) (mr test))
  = E.run_bind (S.sim_value h ke y l1.S.ltable) (S.combine_cont p h x y l1) (ci h) users (mr test);
    E.expect_bind (E.run (S.sim_value h ke y l1.S.ltable) (ci h) users)
      (fun xs -> E.run (S.combine_cont p h x y l1 (fst xs)) (ci h) (snd xs)) (mr test)

let combine_law (p:C.primitives) (h:R.hybrid) (x y:nat) (l:plocal) (ps:DP.prf_state)
  (big:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (H.handle & (S.local & KG.cca_state)) -> Tot real)
  : Lemma (requires pinv_h h (l,ps) /\ PJ.agrees (pinv_h h) (project p) big test)
      (ensures law_at p h (pcombine p h x y l) (S.sim_combine p h x y (fst (project p (l,ps)))) (l,ps) big test)
  = let keys = ps.DP.keys in
    let n = L.length keys in
    let l1 = fst (project p (l,ps)) in
    let users = l.users in
    assert (snd (project p (l,ps)) == users);
    lookup_resolve keys x l.ltable;
    lookup_resolve keys y l.ltable;
    if R.group h x <> R.group h y then ()
    else match plookup x l.ltable with
      | None -> ()
      | Some ke ->
        value_run h keys l ke y;
        comb_left p h x y l1 users test (resolve keys ke) (vmap keys (pvalue h ke y l));
        match pvalue h ke y l with
        | None -> ()
        | Some v ->
          let (hon, r) = comb_r h l keys x y v in
          comb_right p h x y l ps big ke v;
          plookup_ok n x l.ltable;
          pvalue_ok h n ke y l;
          (if not hon then begin
            canon_ok keys (dh_entries l.lst) (Rep.encode v);
            canon_idem keys (dh_entries l.lst) (Rep.encode v)
          end);
          set_law p h x y hon l ps r big test
