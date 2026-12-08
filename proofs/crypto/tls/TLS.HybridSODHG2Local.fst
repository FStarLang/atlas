module TLS.HybridSODHG2Local

(* Local Core steps of S2 under the ideal check game, for the G2 hop:
   support of a single Set, monotonicity of the table invariant, and
   stability of the projection. *)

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
module DP = TLS.DualPRFGames
module DPC = TLS.DualPRFCheckGames
module R = TLS.HybridSODHRecord
module Rep = TLS.HybridSODHRep
module ST = TLS.HybridSODHG2Store
open TLS.HybridSODHPRFSim
open TLS.HybridSODHG2Run
open TLS.HybridSODHG2Inv

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* ---------------------------------------------------------------------- *)
(* A single Set, run locally.                                               *)

let set_q (n:name) (lvl:option nat) (hd:H.handle) (hon:bool) (k:K.tagged) : B.request =
  B.Set n lvl hd hon k

let local_set_sup (p:C.primitives) (kw:nat) (n:name) (lvl:option nat) (hd:H.handle) (hon:bool)
  (k:K.tagged) (l:plocal) (raw:list C.input) (ps:DP.prf_state)
  (post:E.result (E.result (H.handle & plocal) & DP.prf_state) -> prop)
  : Lemma (requires ST.keys_logged (l.lst.B.stores n) /\ post (E.Normal (E.Win, ps)) /\
        (forall (hd':H.handle) (st':K.state n).
          ST.set_post (PG.sodh_policy.B.pattern n) hd hon k.K.value (l.lst.B.stores n) (E.Normal (hd', st')) ==>
          post (E.Normal (E.Normal (hd', {l with lst = B.replace l.lst n st'; raw = raw}), ps))))
      (ensures D.supported (E.run (plocal_run p (O.invoke #B.request #B.response (B.Set n lvl hd hon k)) l raw)
        (istep p kw) ps) post)
  = let q = B.Set n lvl hd hon k in
    let st = l.lst.B.stores n in
    let ks = K.set false (PG.sodh_policy.B.pattern n) (PG.sodh_policy.B.mapping n) lvl hd hon k st in
    E.run_invoke #B.request #B.state #B.response q (HC.core_step p) l.lst;
    B.set_step p PG.sodh_policy n lvl hd hon k l.lst;
    assert (E.run (O.invoke #B.request #B.response q) (HC.core_step p) l.lst == D.map (B.lift_store l.lst n) ks);
    ST.set_support (PG.sodh_policy.B.pattern n) (PG.sodh_policy.B.mapping n) lvl hd hon k st;
    let f = fun (z:E.result (H.handle & K.state n)) -> plift l raw (B.lift_store l.lst n z) in
    let per (z:E.result (H.handle & K.state n))
      : Lemma (requires ST.set_post (PG.sodh_policy.B.pattern n) hd hon k.K.value st z)
          (ensures post (E.Normal (f z, ps)))
      = match z with
        | E.Win -> ()
        | E.Normal (hd', st') ->
          assert (f z == E.Normal (hd', {l with lst = B.replace l.lst n st'; raw = raw})) in
    FStar.Classical.forall_intro (FStar.Classical.move_requires per);
    D.supported_mono ks (ST.set_post (PG.sodh_policy.B.pattern n) hd hon k.K.value st)
      (fun z -> post (E.Normal (f z, ps)));
    D.supported_map ks (B.lift_store l.lst n) (fun v -> post (E.Normal (plift l raw v, ps)));
    D.supported_map (D.map (B.lift_store l.lst n) ks) (plift l raw) (fun v -> post (E.Normal (v, ps)));
    ST.hoare_osample #DPC.check_request #(E.result (H.handle & plocal)) #DP.prf_state #DPC.check_response
      (D.map (plift l raw) (E.run (O.invoke #B.request #B.response q) (HC.core_step p) l.lst)) (istep p kw) ps post

(* ---------------------------------------------------------------------- *)
(* Monotonicity of the table invariant.                                     *)

let grows (l l':plocal) : prop =
  (forall (hd:H.raw). {:pattern (sk l' hd)} Some? (sk l hd) ==> sk l' hd == sk l hd) /\
  (forall (hd:H.raw). {:pattern (dk l' hd)} Some? (dk l hd) ==> dk l' hd == dk l hd) /\
  (forall (hd:H.raw). {:pattern (Log.query hd (hlog l'))}
    Some? (Log.query hd (hlog l)) ==> Some? (Log.query hd (hlog l')))

let tab_entry_mono (l l':plocal) (pt:DP.point) (v:secret)
  : Lemma (requires grows l l' /\ tab_entry l pt v) (ensures tab_entry l' pt v)
  = let (c,a,salt,x) = pt in
    eliminate exists (lft rgt:H.raw). tab_at l c a salt x lft rgt
    with assert (tab_at l' c a salt x lft rgt)

let tab_mono (l l':plocal) (tb:list (DP.point & secret))
  : Lemma (requires grows l l' /\ tab_ok l tb) (ensures tab_ok l' tb)
  = let aux (e:DP.point & secret) : Lemma (L.mem e tb ==> tab_entry l' (fst e) (snd e)) =
      if L.mem e tb then tab_entry_mono l l' (fst e) (snd e) in
    FStar.Classical.forall_intro aux

let rec filter_ext (#a:eqtype) (f g:a -> bool) (t:list a)
  : Lemma (requires forall e. L.mem e t ==> f e == g e) (ensures L.filter f t == L.filter g t)
  = match t with [] -> () | _::rest -> filter_ext f g rest

(* ---------------------------------------------------------------------- *)
(* Code safety.                                                             *)

let safe_invoke (#a:Type0) (es:list (Log.entry DH)) (q:DPC.check_request) (k:DPC.check_response q -> check_code a)
  : Lemma (requires safe_q es q /\ (forall v. safe es (k v)))
      (ensures safe es (O.bind (O.invoke #DPC.check_request #DPC.check_response q) k))
  = safe_bind es (O.invoke #DPC.check_request #DPC.check_response q) k

let safe_local (#a:Type0) (p:C.primitives) (es:list (Log.entry DH)) (code:O.code B.request B.response a)
  (l:plocal) (raw:list C.input)
  : Lemma (safe es (plocal_run p code l raw))
  = safe_sample es (D.map (plift l raw) (E.run code (HC.core_step p) l.lst))

(* ---------------------------------------------------------------------- *)
(* Stores after a replace.                                                  *)

let replace_same (s:B.state) (n:name) (next:K.state n)
  : Lemma ((B.replace s n next).B.stores n == next)
  = ()

let replace_other (s:B.state) (n m:name) (next:K.state n)
  : Lemma (requires n <> m) (ensures (B.replace s n next).B.stores m == s.B.stores m)
  = ()

let replace_dh (l:plocal) (st':K.state DH) (raw:list C.input)
  : Lemma (let l' = {l with lst = B.replace l.lst DH st'; raw = raw} in
      l'.lst.B.stores DH == st' /\ dk l' == st'.K.keys /\ dh_entries l'.lst == st'.K.log.Log.entries /\
      sk l' == sk l /\ l'.lst.B.stores ESALT == l.lst.B.stores ESALT /\
      hlog l' == hlog l /\ l'.lst.B.stores HS == l.lst.B.stores HS)
  = let l' = {l with lst = B.replace l.lst DH st'; raw = raw} in
    replace_same l.lst DH st';
    replace_other l.lst DH ESALT st';
    replace_other l.lst DH HS st';
    assert (l'.lst.B.stores DH == st');
    assert (dk l' == st'.K.keys);
    assert (dh_entries l'.lst == st'.K.log.Log.entries);
    assert (sk l' == sk l);
    assert (hlog l' == hlog l)

let replace_esalt (l:plocal) (st':K.state ESALT) (raw:list C.input)
  : Lemma (let l' = {l with lst = B.replace l.lst ESALT st'; raw = raw} in
      l'.lst.B.stores ESALT == st' /\ sk l' == st'.K.keys /\
      dk l' == dk l /\ l'.lst.B.stores DH == l.lst.B.stores DH /\ dh_entries l'.lst == dh_entries l.lst /\
      hlog l' == hlog l /\ l'.lst.B.stores HS == l.lst.B.stores HS)
  = replace_same l.lst ESALT st';
    replace_other l.lst ESALT DH st';
    replace_other l.lst ESALT HS st'

let replace_hs (l:plocal) (st':K.state HS) (raw:list C.input)
  : Lemma (let l' = {l with lst = B.replace l.lst HS st'; raw = raw} in
      l'.lst.B.stores HS == st' /\ hlog l' == st'.K.log /\
      dk l' == dk l /\ l'.lst.B.stores DH == l.lst.B.stores DH /\ dh_entries l'.lst == dh_entries l.lst /\
      sk l' == sk l /\ l'.lst.B.stores ESALT == l.lst.B.stores ESALT)
  = replace_same l.lst HS st';
    replace_other l.lst HS DH st';
    replace_other l.lst HS ESALT st'
