module TLS.HybridSODHG2Gen


(* G2 hop: GenerateDH.  The code is the same in both worlds, it is safe
   (it only asks for new keys), keeps the Core state, and extends the
   exponent table consistently. *)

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
(* Table extension.                                                         *)

let sub (t t':ptable) : prop = forall (e:nat & pexp). {:pattern (L.mem e t)} L.mem e t ==> L.mem e t'

let sym_wit_mono (h:R.hybrid) (t t':ptable) (hd:H.raw) (c:nat) (xv:secret) (hon:bool)
  : Lemma (requires sub t t' /\ sym_wit h t hd c xv hon) (ensures sym_wit h t' hd c xv hon)
  = eliminate exists (w i j ct cs x0 ek cs0 cpub:nat).
      L.mem (w, PResp i j ct c cs) t /\ L.mem (x0, PInit i ek cs0) t /\
      hd == H.dh_handle x0 (h.R.codec.R.resp_share x0 ct cpub) /\
      xv == h.R.classical.R.cshared cs0 cpub /\
      (hon ==> (exists (r:nat). cpub == h.R.classical.R.cpublic r))
    with begin
      assert (L.mem (w, PResp i j ct c cs) t');
      assert (L.mem (x0, PInit i ek cs0) t')
    end

let dh_ok_mono (h:R.hybrid) (t t':ptable) (k:H.raw -> option K.stored)
  : Lemma (requires sub t t' /\ dh_ok h t k) (ensures dh_ok h t' k)
  = let aux (hd:H.raw) : Lemma (match k hd with None -> True | Some s -> dh_val h t' hd s) =
      match k hd with
      | None -> ()
      | Some s ->
        (match Rep.decode s.K.value with
         | Rep.Sym c xv -> sym_wit_mono h t t' hd c xv s.K.honest
         | Rep.Conc _ -> ()) in
    FStar.Classical.forall_intro aux

let ext_inv (h:R.hybrid) (l l':plocal) (ps ps':DP.prf_state)
  : Lemma (requires inv2 h l ps /\ l'.lst == l.lst /\ ps'.DP.table == ps.DP.table /\
        sub l.ltable l'.ltable /\
        tb_init h l'.ltable (L.length l'.users) /\ tb_resp h l'.ltable (L.length ps'.DP.keys) /\
        tb_plain h l'.ltable /\ tb_uinit l'.ltable /\ tb_uresp l'.ltable)
      (ensures inv (h) (l',ps') /\ fproj (dh_entries l'.lst) ps' == fproj (dh_entries l.lst) ps')
  = dh_ok_mono h l.ltable l'.ltable (dk l);
    assert (dk l' == dk l /\ sk l' == sk l /\ hlog l' == hlog l);
    assert (grows l l');
    tab_mono l l' ps.DP.table

(* ---------------------------------------------------------------------- *)
(* The three kinds of new entries.                                          *)

let rec bad_mem (h:R.hybrid) (x:nat) (t:ptable) (s:nat) (ke:pexp)
  : Lemma (requires not (bad h x t) /\ L.mem (s, ke) t) (ensures pcand h s <> x)
  = match t with
    | (s',ke')::rest -> if (s,ke) = (s',ke') then () else bad_mem h x rest s ke

let init_tables (h:R.hybrid) (l:plocal) (ps:DP.prf_state) (seed cs:nat)
  : Lemma (requires inv2 h l ps /\ not (bad h (pinit_share h seed cs) l.ltable))
      (ensures (let l' = pinit_out h l seed cs in
        sub l.ltable l'.ltable /\ L.length l'.users == L.length l.users + 1 /\
        tb_init h l'.ltable (L.length l'.users) /\ tb_resp h l'.ltable (L.length ps.DP.keys) /\
        tb_plain h l'.ltable /\ tb_uinit l'.ltable /\ tb_uresp l'.ltable))
  = let l' = pinit_out h l seed cs in
    let t = l.ltable in
    let x = pinit_share h seed cs in
    let nu = L.length l.users in
    let ek = h.R.kem.KG.encapsulation_key seed in
    L.append_length l.users [new_user seed];
    let pl (y e:nat) : Lemma (L.mem (y, PPlain e) t /\ h.R.codec.R.role y == R.Resp ==>
        h.R.codec.R.resp_init y <> x) =
      if L.mem (y, PPlain e) t && h.R.codec.R.role y = R.Resp then bad_mem h x t y (PPlain e) in
    FStar.Classical.forall_intro_2 pl;
    let ui (x' i' ek' cs':nat) : Lemma (L.mem (x', PInit i' ek' cs') t ==> x' <> x /\ i' < nu) =
      if L.mem (x', PInit i' ek' cs') t then begin
        init_role h t nu x' i' ek' cs';
        bad_mem h x t x' (PInit i' ek' cs')
      end in
    FStar.Classical.forall_intro_4 ui;
    assert (tb_init h l'.ltable (L.length l'.users));
    assert (tb_resp h l'.ltable (L.length ps.DP.keys));
    assert (tb_plain h l'.ltable);
    assert (tb_uinit l'.ltable);
    assert (tb_uresp l'.ltable)

let rec update_length (#a:Type0) (l:list a) (i:nat) (x:a)
  : Lemma (ensures L.length (KG.update l i x) == L.length l) (decreases l)
  = match l with [] -> () | _::rest -> if i = 0 then () else update_length rest (i-1) x

let resp_tables (h:R.hybrid) (g:nat) (l:plocal) (ps:DP.prf_state) (i:nat) (u:KG.user) (coins cs:nat)
  : Lemma (requires inv2 h l ps /\ phonest_target h g l.ltable == Some i)
      (ensures (let l' = presp_out h g l i u coins (L.length ps.DP.keys) cs in
        let nk' = L.length ps.DP.keys + 1 in
        sub l.ltable l'.ltable /\ L.length l'.users == L.length l.users /\
        tb_init h l'.ltable (L.length l'.users) /\ tb_resp h l'.ltable nk' /\
        tb_plain h l'.ltable /\ tb_uinit l'.ltable /\ tb_uresp l'.ltable))
  = let c = L.length ps.DP.keys in
    let l' = presp_out h g l i u coins c cs in
    let t = l.ltable in
    let x0 = HCo.target h g in
    update_length l.users i ({u with KG.challenges = L.append u.KG.challenges [{KG.cct=pct h u coins; KG.ccoins=coins}]});
    plookup_mem x0 t;
    let Some (PInit _ ek0 cs0) = plookup x0 t in
    assert (L.mem (x0, PInit i ek0 cs0) t);
    let t' = l'.ltable in
    let ct = pct h u coins in
    let j = L.length u.KG.challenges in
    let y = h.R.codec.R.resp_share x0 ct (h.R.classical.R.cpublic cs) in
    assert (t' == (y, PResp i j ct c cs)::t);
    let rs (w i1 j1 ct1 c1 cs1:nat) : Lemma (L.mem (w, PResp i1 j1 ct1 c1 cs1) t' ==>
        c1 < c + 1 /\ (exists (x1 ek1 cs2:nat). L.mem (x1, PInit i1 ek1 cs2) t' /\
          w == h.R.codec.R.resp_share x1 ct1 (h.R.classical.R.cpublic cs1))) =
      if L.mem (w, PResp i1 j1 ct1 c1 cs1) t' then begin
        if (w, PResp i1 j1 ct1 c1 cs1) = (y, PResp i j ct c cs) then
          assert (L.mem (x0, PInit i ek0 cs0) t')
        else begin
          assert (L.mem (w, PResp i1 j1 ct1 c1 cs1) t);
          eliminate exists (x1 ek1 cs2:nat). L.mem (x1, PInit i1 ek1 cs2) t /\
            w == h.R.codec.R.resp_share x1 ct1 (h.R.classical.R.cpublic cs1)
          with assert (L.mem (x1, PInit i1 ek1 cs2) t')
        end
      end in
    let rs' (w i1 j1 ct1 c1 cs1:nat) : Lemma (L.mem (w, PResp i1 j1 ct1 c1 cs1) t' ==>
        c1 < c + 1 /\ (exists (x1 ek1 cs2:nat). L.mem (x1, PInit i1 ek1 cs2) t' /\
          w == h.R.codec.R.resp_share x1 ct1 (h.R.classical.R.cpublic cs1)))
          [SMTPat (L.mem (w, PResp i1 j1 ct1 c1 cs1) t')] = rs w i1 j1 ct1 c1 cs1 in
    assert (tb_init h l'.ltable (L.length l'.users));
    assert (tb_resp h l'.ltable (c + 1));
    assert (tb_plain h l'.ltable);
    assert (tb_uinit l'.ltable);
    assert (tb_uresp l'.ltable)

let plain_tables (h:R.hybrid) (g:nat) (l:plocal) (ps:DP.prf_state) (e:nat)
  : Lemma (requires inv2 h l ps /\ g <> h.R.codec.R.init_group /\ phonest_target h g l.ltable == None /\
        (R.record h).Core.origin ((R.record h).Core.public_share g e) == g)
      (ensures (let y = (R.record h).Core.public_share g e in
        let t' = (y, PPlain e)::l.ltable in
        sub l.ltable t' /\
        tb_init h t' (L.length l.users) /\ tb_resp h t' (L.length ps.DP.keys) /\
        tb_plain h t' /\ tb_uinit t' /\ tb_uresp t'))
  = let t = l.ltable in
    let y = R.public_share h g e in
    let t' = (y, PPlain e)::t in
    let co = h.R.codec in
    if R.responder_group co g then begin
      let x0 = g - co.R.base in
      R.generate_resp h x0 e;
      assert (HCo.target h g == x0);
      let ni (i ek cs:nat) : Lemma (~ (L.mem (x0, PInit i ek cs) t)) =
        if L.mem (x0, PInit i ek cs) t then
          plookup_init h (L.length l.users) (L.length ps.DP.keys) t t x0 i ek cs in
      FStar.Classical.forall_intro_3 ni
    end else R.generated_other h g e;
    assert (tb_plain h t');
    assert (tb_init h t' (L.length l.users));
    assert (tb_resp h t' (L.length ps.DP.keys));
    assert (tb_uinit t');
    assert (tb_uresp t')

(* ---------------------------------------------------------------------- *)
(* Support.                                                                 *)

let init_sup (p:C.primitives) (kw:nat) (h:R.hybrid) (l:plocal) (ps:DP.prf_state) (seed:nat)
  : Lemma (requires inv2 h l ps)
      (ensures D.supported (E.run (pinit_seed h true l seed) (istep p kw) ps) (postc (inv h) l))
  = let post = postc #nat (inv h) l in
    let aux (cs:nat) : Lemma (D.supported (E.run (pinit_cs h true l seed cs) (istep p kw) ps) post) =
      if bad h (pinit_share h seed cs) l.ltable then ()
      else begin
        init_tables h l ps seed cs;
        ext_inv h l (pinit_out h l seed cs) ps ps
      end in
    FStar.Classical.forall_intro aux;
    D.supported_all h.R.classical.R.csample
      (fun cs -> D.supported (E.run (pinit_cs h true l seed cs) (istep p kw) ps) post);
    ST.hoare_sample h.R.classical.R.csample (pinit_cs h true l seed) (istep p kw) ps post

let resp_sup (p:C.primitives) (kw:nat) (h:R.hybrid) (g:nat) (l:plocal) (ps:DP.prf_state)
  (i:nat) (u:KG.user) (coins:nat)
  : Lemma (requires inv2 h l ps /\ phonest_target h g l.ltable == Some i)
      (ensures D.supported (E.run (presp_coins h g l i u coins) (istep p kw) ps) (postc (inv h) l))
  = let post = postc #nat (inv h) l in
    let c = L.length ps.DP.keys in
    let k2 (key:secret) : Lemma (let ps' = {ps with DP.keys = L.append ps.DP.keys [key]} in
        D.supported (E.run (presp_c h g l i u coins c) (istep p kw) ps') post) =
      let ps' = {ps with DP.keys = L.append ps.DP.keys [key]} in
      L.append_length ps.DP.keys [key];
      let aux (cs:nat) : Lemma (D.supported (E.run (presp_cs h g l i u coins c cs) (istep p kw) ps') post) =
        resp_tables h g l ps i u coins cs;
        ext_inv h l (presp_out h g l i u coins c cs) ps ps' in
      FStar.Classical.forall_intro aux;
      D.supported_all h.R.classical.R.csample
        (fun cs -> D.supported (E.run (presp_cs h g l i u coins c cs) (istep p kw) ps') post);
      ST.hoare_sample h.R.classical.R.csample (presp_cs h g l i u coins c) (istep p kw) ps' post in
    FStar.Classical.forall_intro k2;
    let q (z:E.result (nat & DP.prf_state)) : prop = match z with
      | E.Win -> post E.Win
      | E.Normal (v,st') -> D.supported (E.run (presp_c h g l i u coins v) (istep p kw) st') post in
    D.supported_all (uniform kw) (fun key -> D.supported (nk ps key) q);
    D.supported_bind (uniform kw) (nk ps) q;
    newkey_shape p kw ps;
    ST.hoare_call #DPC.check_request #_ #DP.prf_state #DPC.check_response DPC.CNewKey
      (presp_c h g l i u coins) (istep p kw) ps post

let plain_sup (p:C.primitives) (kw:nat) (h:R.hybrid) (g:nat) (l:plocal) (ps:DP.prf_state) (e:nat)
  : Lemma (requires inv2 h l ps /\ g <> h.R.codec.R.init_group /\ phonest_target h g l.ltable == None)
      (ensures D.supported (E.run (pplain_step h g l e) (istep p kw) ps) (postc (inv h) l))
  = let y = (R.record h).Core.public_share g e in
    if (R.record h).Core.origin y <> g then ()
    else begin
      plain_tables h g l ps e;
      ext_inv h l ({l with ltable=(y,PPlain e)::l.ltable}) ps ps
    end

let gen_sup (p:C.primitives) (kw:nat) (h:R.hybrid) (g:nat) (l:plocal) (ps:DP.prf_state)
  : Lemma (requires inv2 h l ps)
      (ensures D.supported (E.run (pgenerate h true g l) (istep p kw) ps) (postc (inv h) l))
  = let post = postc #nat (inv h) l in
    if g = h.R.codec.R.init_group then begin
      FStar.Classical.forall_intro (FStar.Classical.move_requires (init_sup p kw h l ps));
      D.supported_all h.R.kem.KG.keygen
        (fun seed -> D.supported (E.run (pinit_seed h true l seed) (istep p kw) ps) post);
      ST.hoare_sample h.R.kem.KG.keygen (pinit_seed h true l) (istep p kw) ps post
    end else match phonest_target h g l.ltable with
    | Some i ->
      (match KG.get l.users i with
       | Some u ->
         FStar.Classical.forall_intro (FStar.Classical.move_requires (resp_sup p kw h g l ps i u));
         D.supported_all h.R.kem.KG.coins
           (fun coins -> D.supported (E.run (presp_coins h g l i u coins) (istep p kw) ps) post);
         ST.hoare_sample h.R.kem.KG.coins (presp_coins h g l i u) (istep p kw) ps post
       | None -> ())
    | None ->
      FStar.Classical.forall_intro (FStar.Classical.move_requires (plain_sup p kw h g l ps));
      D.supported_all ((R.record h).Core.sample_exponent g)
        (fun e -> D.supported (E.run (pplain_step h g l e) (istep p kw) ps) post);
      ST.hoare_sample ((R.record h).Core.sample_exponent g) (pplain_step h g l) (istep p kw) ps post

(* ---------------------------------------------------------------------- *)
(* Safety.                                                                  *)

let gen_safe (h:R.hybrid) (abort:bool) (g:nat) (l:plocal) (es:list (Log.entry DH))
  : Lemma (safe es (pgenerate h abort g l))
  = if g = h.R.codec.R.init_group then begin
      let a1 (seed:nat) : Lemma (safe es (pinit_seed h abort l seed)) =
        safe_sample es h.R.classical.R.csample;
        safe_bind es (O.sample h.R.classical.R.csample) (pinit_cs h abort l seed) in
      FStar.Classical.forall_intro a1;
      safe_sample es h.R.kem.KG.keygen;
      safe_bind es (O.sample h.R.kem.KG.keygen) (pinit_seed h abort l)
    end else match phonest_target h g l.ltable with
    | Some i ->
      (match KG.get l.users i with
       | Some u ->
         let a2 (coins:nat) : Lemma (safe es (presp_coins h g l i u coins)) =
           let a3 (c:nat) : Lemma (safe es (presp_c h g l i u coins c)) =
             safe_sample es h.R.classical.R.csample;
             safe_bind es (O.sample h.R.classical.R.csample) (presp_cs h g l i u coins c) in
           FStar.Classical.forall_intro a3 in
         FStar.Classical.forall_intro a2;
         safe_sample es h.R.kem.KG.coins;
         safe_bind es (O.sample h.R.kem.KG.coins) (presp_coins h g l i u)
       | None -> ())
    | None ->
      safe_sample es ((R.record h).Core.sample_exponent g);
      safe_bind es (O.sample ((R.record h).Core.sample_exponent g)) (pplain_step h g l)
