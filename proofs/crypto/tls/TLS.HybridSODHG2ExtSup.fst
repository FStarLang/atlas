module TLS.HybridSODHG2ExtSup


(* G2 hop, ExtractHS: support (the invariant is preserved, for both bits)
   and safety of the code when the DH input is dishonest. *)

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
open TLS.HybridSODHPRFSim
open TLS.HybridSODHG2Run
open TLS.HybridSODHG2Inv
open TLS.HybridSODHG2Local

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let ext_names (left right:H.raw)
  : Lemma (requires H.valid (H.Extract HS left right))
      (ensures H.name_of left == ESALT /\ H.name_of right == DH)
  = assert_norm (Dep.parents HS == (ESALT, DH))

let get_post (#n:name) (st:K.state n) (hd:H.raw) (z:K.tagged & bool) : prop =
  match st.K.keys hd with
  | Some s -> (fst z).K.value == s.K.value /\ snd z == s.K.honest
  | None -> False

let get_sup (#n:name) (hd:H.handle) (st:K.state n)
  : Lemma (D.supported (K.get hd st) (get_post st hd))
  = ()

let ulen (n:nat) (q:secret -> prop)
  : Lemma (requires forall (v:secret). L.length v == n ==> q v) (ensures D.supported (uniform n) q)
  = uniform_length n;
    D.supported_mono (uniform n) (fun x -> L.length x == n) q

(* ---------------------------------------------------------------------- *)
(* The key of the extraction.                                               *)

let kpost (ps:DP.prf_state) (a:hash_algorithm) (salt sv:secret) (z:E.result (secret & DP.prf_state)) : prop =
  match z with
  | E.Win -> True
  | E.Normal (_,ps') -> ps'.DP.keys == ps.DP.keys /\
    (forall (e:DP.point & secret). {:pattern (L.mem e ps'.DP.table)}
      L.mem e ps'.DP.table ==> L.mem e ps.DP.table \/
      (let (c,a',salt',x) = fst e in
       a' == a /\ salt' == salt /\ Rep.decode sv == Rep.Sym c x /\ L.length (snd e) == width a))

let eval_shape (p:C.primitives) (kw:nat) (c:nat) (a:hash_algorithm) (salt x:secret) (ps:DP.prf_state)
  : Lemma (E.run (O.invoke #DPC.check_request #DPC.check_response (DPC.CEval c a salt x)) (istep p kw) ps ==
      (if c < L.length ps.DP.keys then
        (match DP.lookup (c,a,salt,x) ps.DP.table with
         | Some v -> D.Return (E.Normal (v,ps))
         | None -> D.bind (uniform (width a)) (PL.ins_k ps (c,a,salt,x)))
       else D.Abort))
  = E.run_invoke #DPC.check_request #DP.prf_state #DPC.check_response (DPC.CEval c a salt x) (istep p kw) ps;
    DPC.check_step_plain p kw true c a salt x ps;
    PL.prf_eval_ideal p kw c a salt x ps

let pkey_sup (p:C.primitives) (kw:nat) (bit:bool) (a:hash_algorithm) (salt:secret)
  (stored2:K.tagged & bool) (ps:DP.prf_state)
  : Lemma (D.supported (E.run (pkey p bit a salt stored2) (istep p kw) ps)
      (kpost ps a salt (fst stored2).K.value))
  = let post = kpost ps a salt (fst stored2).K.value in
    if bit && snd stored2 then begin
      D.supported_all (uniform (width a)) (fun v -> post (E.Normal (v,ps)));
      ST.hoare_osample #DPC.check_request #secret #DP.prf_state #DPC.check_response
        (uniform (width a)) (istep p kw) ps post
    end else match Rep.decode (fst stored2).K.value with
    | Rep.Conc w -> ()
    | Rep.Sym c x ->
      eval_shape p kw c a salt x ps;
      if c < L.length ps.DP.keys then
        match DP.lookup (c,a,salt,x) ps.DP.table with
        | Some v -> ()
        | None ->
          let pt : DP.point = (c,a,salt,x) in
          ulen (width a) (fun v -> D.supported (PL.ins_k ps pt v) post);
          D.supported_bind (uniform (width a)) (PL.ins_k ps pt) post

(* ---------------------------------------------------------------------- *)
(* The HS Set.                                                              *)

let hs_post (h:R.hybrid) (l:plocal) (ps ps':DP.prf_state) (left right:H.raw) (a:hash_algorithm)
  (salt sv:secret) (raw:list C.input) (st':K.state HS)
  : Lemma (requires inv2 h l ps /\ H.valid (ext_hd left right) /\ H.algorithm (ext_hd left right) == Some a /\
        (match sk l left with Some s -> s.K.value == salt | None -> False) /\
        (match dk l right with Some s -> s.K.value == sv | None -> False) /\
        ps'.DP.keys == ps.DP.keys /\
        (forall (e:DP.point & secret). {:pattern (L.mem e ps'.DP.table)}
          L.mem e ps'.DP.table ==> L.mem e ps.DP.table \/
          (let (c,a',salt',x) = fst e in
           a' == a /\ salt' == salt /\ Rep.decode sv == Rep.Sym c x /\ L.length (snd e) == width a)) /\
        ST.persists (l.lst.B.stores HS) st' /\ Some? (Log.query (ext_hd left right) st'.K.log) /\
        ST.keys_logged st')
      (ensures (let l' = {l with lst = B.replace l.lst HS st'; raw = raw} in
        inv2 h l' ps' /\ fproj (dh_entries l'.lst) ps' == fproj (dh_entries l.lst) ps'))
  = let l' = {l with lst = B.replace l.lst HS st'; raw = raw} in
    replace_hs l st' raw;
    assert (grows l l');
    let aux (e:DP.point & secret) : Lemma (L.mem e ps'.DP.table ==> tab_entry l' (fst e) (snd e)) =
      if L.mem e ps'.DP.table then begin
        if L.mem e ps.DP.table then tab_entry_mono l l' (fst e) (snd e)
        else begin
          let (c,a',salt',x) = fst e in
          assert (tab_at l' c a salt x left right)
        end
      end in
    FStar.Classical.forall_intro aux;
    assert (tab_ok l' ps'.DP.table)

let hs_sup (p:C.primitives) (kw:nat) (h:R.hybrid) (l:plocal) (ps ps':DP.prf_state) (left right:H.raw)
  (a:hash_algorithm) (hon:bool) (salt sv key:secret) (raw:list C.input)
  : Lemma (requires inv2 h l ps /\ H.valid (ext_hd left right) /\ H.algorithm (ext_hd left right) == Some a /\
        (match sk l left with Some s -> s.K.value == salt | None -> False) /\
        (match dk l right with Some s -> s.K.value == sv | None -> False) /\
        kpost ps a salt sv (E.Normal (key, ps')))
      (ensures D.supported (E.run (pset_hs p (ext_hd left right) a hon l raw key) (istep p kw) ps')
        (postc (inv h) l))
  = let hd : H.handle = ext_hd left right in
    let post = postc #H.handle (inv h) l in
    let aux (hd':H.handle) (st':K.state HS)
      : Lemma (ST.set_post (PG.sodh_policy.B.pattern HS) hd hon key (l.lst.B.stores HS) (E.Normal (hd', st')) ==>
          post (E.Normal (E.Normal (hd', {l with lst = B.replace l.lst HS st'; raw = raw}), ps')))
      = introduce ST.set_post (PG.sodh_policy.B.pattern HS) hd hon key (l.lst.B.stores HS) (E.Normal (hd', st')) ==>
          post (E.Normal (E.Normal (hd', {l with lst = B.replace l.lst HS st'; raw = raw}), ps'))
        with hs_post h l ps ps' left right a salt sv raw st' in
    FStar.Classical.forall_intro_2 aux;
    local_set_sup p kw HS (Some (H.level hd)) hd hon ({K.algorithm=Some a; K.value=key}) l raw ps' post

(* ---------------------------------------------------------------------- *)
(* ExtractHS.                                                               *)

let ext2_sup (p:C.primitives) (kw:nat) (h:R.hybrid) (bit:bool) (left right:H.raw) (a:hash_algorithm)
  (l:plocal) (ps:DP.prf_state) (stored1 stored2:K.tagged & bool)
  : Lemma (requires inv2 h l ps /\ H.valid (ext_hd left right) /\ H.algorithm (ext_hd left right) == Some a /\
        get_post (l.lst.B.stores ESALT) left stored1 /\ get_post (l.lst.B.stores DH) right stored2)
      (ensures D.supported (E.run (pextract_2 p bit (ext_hd left right) a l stored1 stored2) (istep p kw) ps)
        (postc (inv h) l))
  = let salt = (fst stored1).K.value in
    let sv = (fst stored2).K.value in
    let raw = C.ExtractInput a salt sv :: l.raw in
    let hon = snd stored1 || snd stored2 in
    pkey_sup p kw bit a salt stored2 ps;
    let k (key:secret) (ps':DP.prf_state)
      : Lemma (kpost ps a salt sv (E.Normal (key, ps')) ==>
          D.supported (E.run (pset_hs p (ext_hd left right) a hon l raw key) (istep p kw) ps') (postc (inv h) l))
      = introduce kpost ps a salt sv (E.Normal (key, ps')) ==>
          D.supported (E.run (pset_hs p (ext_hd left right) a hon l raw key) (istep p kw) ps') (postc (inv h) l)
        with hs_sup p kw h l ps ps' left right a hon salt sv key raw in
    FStar.Classical.forall_intro_2 k;
    ST.hoare_bind (pkey p bit a salt stored2) (pset_hs p (ext_hd left right) a hon l raw) (istep p kw) ps
      (kpost ps a salt sv) (postc (inv h) l)

let ext_sup (p:C.primitives) (kw:nat) (h:R.hybrid) (bit:bool) (ml:nat) (left right:H.handle)
  (l:plocal) (ps:DP.prf_state)
  : Lemma (requires inv2 h l ps)
      (ensures D.supported (E.run (pextract p bit ml left right l) (istep p kw) ps) (postc (inv h) l))
  = let hd = H.Extract HS left right in
    let post = postc #H.handle (inv h) l in
    if not (H.valid hd) || H.level hd > ml then ()
    else match H.algorithm hd with
    | None -> ()
    | Some a ->
      ext_names left right;
      let k1 (stored1:K.tagged & bool)
        : Lemma (get_post (l.lst.B.stores ESALT) left stored1 ==>
            D.supported (E.run (pextract_1 p bit hd right a l stored1) (istep p kw) ps) post)
        = introduce get_post (l.lst.B.stores ESALT) left stored1 ==>
            D.supported (E.run (pextract_1 p bit hd right a l stored1) (istep p kw) ps) post
          with begin
            let k2 (stored2:K.tagged & bool)
              : Lemma (get_post (l.lst.B.stores DH) right stored2 ==>
                  D.supported (E.run (pextract_2 p bit hd a l stored1 stored2) (istep p kw) ps) post)
              = introduce get_post (l.lst.B.stores DH) right stored2 ==>
                  D.supported (E.run (pextract_2 p bit hd a l stored1 stored2) (istep p kw) ps) post
                with ext2_sup p kw h bit left right a l ps stored1 stored2 in
            FStar.Classical.forall_intro k2;
            get_sup right (l.lst.B.stores DH);
            D.supported_mono (K.get right (l.lst.B.stores DH)) (get_post (l.lst.B.stores DH) right)
              (fun stored2 -> D.supported (E.run (pextract_2 p bit hd a l stored1 stored2) (istep p kw) ps) post);
            ST.hoare_sample (K.get right (l.lst.B.stores (H.name_of right))) (pextract_2 p bit hd a l stored1)
              (istep p kw) ps post
          end in
      FStar.Classical.forall_intro k1;
      get_sup left (l.lst.B.stores ESALT);
      D.supported_mono (K.get left (l.lst.B.stores ESALT)) (get_post (l.lst.B.stores ESALT) left)
        (fun stored1 -> D.supported (E.run (pextract_1 p bit hd right a l stored1) (istep p kw) ps) post);
      ST.hoare_sample (K.get left (l.lst.B.stores (H.name_of left))) (pextract_1 p bit hd right a l)
        (istep p kw) ps post

(* ---------------------------------------------------------------------- *)
(* Safety when the DH input is dishonest.                                   *)

let pkey_safe (h:R.hybrid) (l:plocal) (ps:DP.prf_state) (p:C.primitives) (bit:bool) (a:hash_algorithm)
  (salt:secret) (right:H.raw) (stored2:K.tagged & bool)
  : Lemma (requires inv2 h l ps /\ get_post (l.lst.B.stores DH) right stored2 /\ snd stored2 == false)
      (ensures safe (dh_entries l.lst) (pkey p bit a salt stored2))
  = match Rep.decode (fst stored2).K.value with
    | Rep.Conc _ -> ()
    | Rep.Sym c x ->
      (if hp (dh_entries l.lst) c x then hp_unique h l ps right c x);
      safe_invoke (dh_entries l.lst) (DPC.CEval c a salt x) (fun v -> O.Ret v)

let ext2_safe (h:R.hybrid) (l:plocal) (ps:DP.prf_state) (p:C.primitives) (bit:bool) (hd right:H.handle)
  (a:hash_algorithm) (stored1 stored2:K.tagged & bool)
  : Lemma (requires inv2 h l ps /\ get_post (l.lst.B.stores DH) right stored2 /\ snd stored2 == false)
      (ensures safe (dh_entries l.lst) (pextract_2 p bit hd a l stored1 stored2))
  = let salt = (fst stored1).K.value in
    let raw = C.ExtractInput a salt (fst stored2).K.value :: l.raw in
    let es = dh_entries l.lst in
    pkey_safe h l ps p bit a salt right stored2;
    let aux (key:secret) : Lemma (safe es (pset_hs p hd a (snd stored1 || snd stored2) l raw key)) =
      safe_local p es (O.invoke #B.request #B.response
        (B.Set HS (Some (H.level hd)) hd (snd stored1 || snd stored2) {K.algorithm=Some a; K.value=key})) l raw in
    FStar.Classical.forall_intro aux;
    safe_bind es (pkey p bit a salt stored2) (pset_hs p hd a (snd stored1 || snd stored2) l raw)
