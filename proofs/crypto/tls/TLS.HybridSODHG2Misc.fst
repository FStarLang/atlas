module TLS.HybridSODHG2Misc


(* G2 hop: RegisterSalt and ReadHS preserve the invariant, and the initial
   state satisfies it. *)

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
open TLS.HybridSODHPRFSim
open TLS.HybridSODHG2Run
open TLS.HybridSODHG2Inv
open TLS.HybridSODHG2Local

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* ---------------------------------------------------------------------- *)
(* RegisterSalt.                                                            *)

let salt_inj_post (st st':K.state ESALT) (hd:H.handle) (hon:bool) (v:secret) (hd':H.handle)
  : Lemma (requires salt_inj st.K.keys /\ ST.keys_logged st /\
        ST.set_post Log.R hd hon v st (E.Normal (hd', st')))
      (ensures salt_inj st'.K.keys)
  = let aux (h1 h2:H.raw) : Lemma (match st'.K.keys h1, st'.K.keys h2 with
        | Some s1, Some s2 -> s1.K.value == s2.K.value ==> h1 == h2
        | _ -> True) =
      match st'.K.keys h1, st'.K.keys h2 with
      | Some s1, Some s2 ->
        let old_fresh (o n:H.raw) : Lemma (requires Some? (st.K.keys o) /\ None? (st.K.keys n) /\ Some? (st'.K.keys n))
            (ensures (Some?.v (st'.K.keys o)).K.value <> (Some?.v (st'.K.keys n)).K.value) =
          Log.lookup_member o st.K.log.Log.entries;
          let Some e = Log.lookup o st.K.log.Log.entries in
          assert (L.mem e st.K.log.Log.entries) in
        (if Some? (st.K.keys h1) && None? (st.K.keys h2) then old_fresh h1 h2);
        (if Some? (st.K.keys h2) && None? (st.K.keys h1) then old_fresh h2 h1)
      | _ -> () in
    FStar.Classical.forall_intro_2 aux

let salt_post (h:R.hybrid) (l:plocal) (ps:DP.prf_state) (hd:H.handle) (hon:bool) (v:secret)
  (hd':H.handle) (st':K.state ESALT)
  : Lemma (requires inv2 h l ps /\ ST.set_post Log.R hd hon v (l.lst.B.stores ESALT) (E.Normal (hd', st')))
      (ensures (let l' = {l with lst = B.replace l.lst ESALT st'; raw = l.raw} in
        inv2 h l' ps /\ fproj (dh_entries l'.lst) ps == fproj (dh_entries l.lst) ps))
  = let l' = {l with lst = B.replace l.lst ESALT st'; raw = l.raw} in
    replace_esalt l st' l.raw;
    salt_inj_post (l.lst.B.stores ESALT) st' hd hon v hd';
    assert (grows l l');
    tab_mono l l' ps.DP.table

let salt_sup (p:C.primitives) (kw:nat) (h:R.hybrid) (lvl:option nat) (hd:H.handle) (hon:bool)
  (k:K.tagged) (l:plocal) (ps:DP.prf_state)
  : Lemma (requires inv2 h l ps)
      (ensures D.supported (E.run (plocal_run p (O.invoke #B.request #B.response (B.Set ESALT lvl hd hon k)) l l.raw)
        (istep p kw) ps) (postc (inv h) l))
  = let post = postc #H.handle (inv h) l in
    let aux (hd':H.handle) (st':K.state ESALT)
      : Lemma (ST.set_post (PG.sodh_policy.B.pattern ESALT) hd hon k.K.value (l.lst.B.stores ESALT) (E.Normal (hd', st')) ==>
          post (E.Normal (E.Normal (hd', {l with lst = B.replace l.lst ESALT st'; raw = l.raw}), ps)))
      = introduce ST.set_post (PG.sodh_policy.B.pattern ESALT) hd hon k.K.value (l.lst.B.stores ESALT) (E.Normal (hd', st')) ==>
          post (E.Normal (E.Normal (hd', {l with lst = B.replace l.lst ESALT st'; raw = l.raw}), ps))
        with begin
          assert_norm (PG.sodh_policy.B.pattern ESALT == Log.R);
          salt_post h l ps hd hon k.K.value hd' st'
        end in
    FStar.Classical.forall_intro_2 aux;
    local_set_sup p kw ESALT lvl hd hon k l l.raw ps post

(* ---------------------------------------------------------------------- *)
(* ReadHS and failure.                                                      *)

let read_sup (p:C.primitives) (kw:nat) (h:R.hybrid) (hd:H.handle) (l:plocal) (ps:DP.prf_state)
  : Lemma (requires inv2 h l ps)
      (ensures D.supported (E.run (plocal_run p (O.invoke #B.request #B.response (B.Get HS hd)) l l.raw)
        (istep p kw) ps) (postc (inv h) l))
  = let post = postc #(K.tagged & bool) (inv h) l in
    let q = B.Get HS hd in
    E.run_invoke #B.request #B.state #B.response q (HC.core_step p) l.lst;
    let g = K.get hd (l.lst.B.stores HS) in
    assert (E.run (O.invoke #B.request #B.response q) (HC.core_step p) l.lst ==
      D.map (fun v -> E.Normal (v, l.lst)) g);
    assert ({l with lst = l.lst; raw = l.raw} == l);
    D.supported_all g (fun v -> post (E.Normal (plift l l.raw (E.Normal (v, l.lst)), ps)));
    D.supported_map g (fun v -> E.Normal #((K.tagged & bool) & B.state) (v, l.lst))
      (fun z -> post (E.Normal (plift l l.raw z, ps)));
    D.supported_map (D.map (fun v -> E.Normal #((K.tagged & bool) & B.state) (v, l.lst)) g) (plift l l.raw)
      (fun z -> post (E.Normal (z, ps)));
    ST.hoare_osample #DPC.check_request #(E.result ((K.tagged & bool) & plocal)) #DP.prf_state #DPC.check_response
      (D.map (plift l l.raw) (E.run (O.invoke #B.request #B.response q) (HC.core_step p) l.lst)) (istep p kw) ps post

let fail_sup (#b:Type0) (p:C.primitives) (kw:nat) (h:R.hybrid) (l:plocal) (ps:DP.prf_state)
  : Lemma (D.supported (E.run (plocal_run #b p O.Fail l l.raw) (istep p kw) ps) (postc (inv h) l))
  = let post = postc #b (inv h) l in
    let d = D.map (plift l l.raw) (E.run #B.request #b #B.state #B.response O.Fail (HC.core_step p) l.lst) in
    assert (D.supported d (fun v -> post (E.Normal (v, ps))));
    ST.hoare_osample #DPC.check_request #(E.result (b & plocal)) #DP.prf_state #DPC.check_response d (istep p kw) ps post
