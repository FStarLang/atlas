module TLS.HybridSODHG2Init


(* G2 hop: the initial state satisfies the invariant. *)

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

let no_honest (#n:name) (st:K.state n) : prop =
  (forall (e:Log.entry n). L.mem e st.K.log.Log.entries ==> not e.Log.honest) /\
  (forall (hd:H.raw). match st.K.keys hd with Some s -> not s.K.honest | None -> True)

let rec remove_mem (#n:name) (h:H.raw) (es:list (Log.entry n)) (e:Log.entry n)
  : Lemma (requires L.mem e (Log.remove h es)) (ensures L.mem e es)
  = match es with
    | [] -> ()
    | e'::rest -> if e'.Log.source = h then remove_mem h rest e
      else if e = e' then () else remove_mem h rest e

let seed_ok (#n:name) (h:Log.named_handle n) (v:secret) (st:K.state n)
  : Lemma (requires ST.keys_logged st /\ no_honest st)
      (ensures ST.keys_logged (B.seed h v st) /\ no_honest (B.seed h v st))
  = let st' = B.seed h v st in
    let e : Log.entry n = {Log.source=h; Log.target=h; Log.honest=false; Log.value=v} in
    Log.lookup_put e st.K.log;
    let aux (o:H.raw) : Lemma (match st'.K.keys o with
        | None -> True
        | Some s -> (match Log.lookup o st'.K.log.Log.entries with
          | Some e -> e.Log.target == o /\ e.Log.value == s.K.value /\ e.Log.honest == s.K.honest
          | None -> False)) =
      if o = h then () else Log.lookup_put_other e o st.K.log in
    FStar.Classical.forall_intro aux;
    let aux2 (e':Log.entry n) : Lemma (L.mem e' st'.K.log.Log.entries ==> not e'.Log.honest) =
      if L.mem e' st'.K.log.Log.entries && e' <> e then remove_mem h st.K.log.Log.entries e' in
    FStar.Classical.forall_intro aux2

let rec lookup_map (#n:name) (f:secret -> secret) (h:H.raw) (es:list (Log.entry n))
  : Lemma (Log.lookup h (L.map (Rep.map_entry f) es) ==
      (match Log.lookup h es with None -> None | Some e -> Some (Rep.map_entry f e)))
  = match es with [] -> () | _::rest -> lookup_map f h rest

let rec mem_map (#n:name) (f:secret -> secret) (es:list (Log.entry n)) (e:Log.entry n)
  : Lemma (requires L.mem e (L.map (Rep.map_entry f) es))
      (ensures exists (e0:Log.entry n). L.mem e0 es /\ e == Rep.map_entry f e0)
  = match es with [] -> () | e0::rest -> if e = Rep.map_entry f e0 then () else mem_map f rest e

let map_ok (#n:name) (f:secret -> secret) (st:K.state n)
  : Lemma (requires ST.keys_logged st /\ no_honest st)
      (ensures ST.keys_logged (Rep.map_state f st) /\ no_honest (Rep.map_state f st) /\
        (forall (hd:H.raw). match (Rep.map_state f st).K.keys hd with
          | Some s -> (exists (w:secret). s.K.value == f w) | None -> True))
  = let st' = Rep.map_state f st in
    let aux (o:H.raw) : Lemma (match st'.K.keys o with
        | None -> True
        | Some s -> (match Log.lookup o st'.K.log.Log.entries with
          | Some e -> e.Log.target == o /\ e.Log.value == s.K.value /\ e.Log.honest == s.K.honest
          | None -> False) /\ (exists (w:secret). s.K.value == f w) /\ not s.K.honest) =
      lookup_map f o st.K.log.Log.entries in
    FStar.Classical.forall_intro aux;
    let aux2 (e':Log.entry n) : Lemma (L.mem e' st'.K.log.Log.entries ==> not e'.Log.honest) =
      if L.mem e' st'.K.log.Log.entries then mem_map f st.K.log.Log.entries e' in
    FStar.Classical.forall_intro aux2

let empty_ok (n:name) : Lemma (ST.keys_logged (K.empty n) /\ no_honest (K.empty n)) = ()

let dh_initial_ok () : Lemma (let st = B.initial_store DH in ST.keys_logged st /\ no_honest st) =
  empty_ok DH;
  seed_ok (H.NoDH SHA512) (zeros 512) (K.empty DH);
  seed_ok (H.NoDH SHA384) (zeros 384) (B.seed (H.NoDH SHA512) (zeros 512) (K.empty DH));
  seed_ok (H.NoDH SHA256) (zeros 256)
    (B.seed (H.NoDH SHA384) (zeros 384) (B.seed (H.NoDH SHA512) (zeros 512) (K.empty DH)))

let honest_keyed_no (#n:name) (st:K.state n)
  : Lemma (requires no_honest st) (ensures ST.honest_keyed st) = ()

let init_inv (h:R.hybrid)
  : Lemma (requires hyp h) (ensures inv h (plocal_initial, DP.prf_initial))
  = let l = plocal_initial in
    dh_initial_ok ();
    map_ok enc_conc (B.initial_store DH);
    Rep.fix_stores enc_conc B.initial DH;
    Rep.fix_stores enc_conc B.initial ESALT;
    Rep.fix_stores enc_conc B.initial HS;
    assert (B.initial_store ESALT == K.empty ESALT);
    assert (B.initial_store HS == K.empty HS);
    empty_ok ESALT; empty_ok HS;
    honest_keyed_no (l.lst.B.stores DH);
    let aux (hd:H.raw) : Lemma (match dk l hd with None -> True | Some s -> dh_val h l.ltable hd s) =
      match dk l hd with
      | None -> ()
      | Some s -> eliminate exists (w:secret). s.K.value == enc_conc w with () in
    FStar.Classical.forall_intro aux

let init_proj () : Lemma (gproj (plocal_initial, DP.prf_initial) == (plocal_initial, DP.prf_initial))
  = assert (fproj (dh_entries plocal_initial.lst) DP.prf_initial == DP.prf_initial)
