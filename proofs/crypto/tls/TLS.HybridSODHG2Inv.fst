module TLS.HybridSODHG2Inv

(* The coupling invariant of the G2 hop (bit=false vs bit=true of S2 under
   the ideal dual-PRF check game, with the initiator-collision abort), and
   its main consequence [v_unique]: an honest DH value Sym c X is stored at
   exactly one DH handle. *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module DP = TLS.DualPRFGames
module DPC = TLS.DualPRFCheckGames
module C = TLS.Crypto
module X = SSProve.Context
module P = SSProve.Projection
module PJ = TLS.HybridSODHProjection
module PL = TLS.HybridSODHPRFLaw
module R = TLS.HybridSODHRecord
module Rep = TLS.HybridSODHRep
module ST = TLS.HybridSODHG2Store
open TLS.HybridSODHPRFSim
open TLS.HybridSODHG2Run

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* Agreement of the classical component: both orders of a pair of honest
   classical seeds give the same shared value (X25519 with internal
   clamping satisfies it for all seeds). *)
let classical_agreement (cl:R.classical) : prop =
  forall (s r:nat). {:pattern (cl.R.cshared s (cl.R.cpublic r))}
    cl.R.cshared s (cl.R.cpublic r) == cl.R.cshared r (cl.R.cpublic s)

let hyp (h:R.hybrid) : prop =
  R.codec_laws h.R.codec /\ R.classical_injective h.R.classical /\ classical_agreement h.R.classical

unfold let dk (l:plocal) : H.raw -> option K.stored = (l.lst.B.stores DH).K.keys
unfold let sk (l:plocal) : H.raw -> option K.stored = (l.lst.B.stores ESALT).K.keys
unfold let hlog (l:plocal) : Log.log HS = (l.lst.B.stores HS).K.log

(* ---------------------------------------------------------------------- *)
(* The exponent table.                                                      *)

let tb_init (h:R.hybrid) (t:ptable) (nu:nat) : prop =
  forall (x i ek cs:nat). {:pattern (L.mem (x, PInit i ek cs) t)}
    L.mem (x, PInit i ek cs) t ==>
    x == h.R.codec.R.init_share ek (h.R.classical.R.cpublic cs) /\ i < nu

let tb_resp (h:R.hybrid) (t:ptable) (nk:nat) : prop =
  forall (w i j ct c cs:nat). {:pattern (L.mem (w, PResp i j ct c cs) t)}
    L.mem (w, PResp i j ct c cs) t ==>
    c < nk /\ (exists (x0 ek cs0:nat). L.mem (x0, PInit i ek cs0) t /\
      w == h.R.codec.R.resp_share x0 ct (h.R.classical.R.cpublic cs))

let tb_plain (h:R.hybrid) (t:ptable) : prop =
  forall (y e:nat). {:pattern (L.mem (y, PPlain e) t)}
    L.mem (y, PPlain e) t ==>
    h.R.codec.R.role y <> R.Init /\
    (h.R.codec.R.role y == R.Resp ==>
      (forall (i ek cs:nat). ~ (L.mem (h.R.codec.R.resp_init y, PInit i ek cs) t)))

let tb_uinit (t:ptable) : prop =
  forall (x i ek cs x' i' ek' cs':nat).
    {:pattern (L.mem (x, PInit i ek cs) t); (L.mem (x', PInit i' ek' cs') t)}
    L.mem (x, PInit i ek cs) t /\ L.mem (x', PInit i' ek' cs') t /\ (x == x' \/ i == i') ==>
    x == x' /\ i == i' /\ ek == ek' /\ cs == cs'

let tb_uresp (t:ptable) : prop =
  forall (w i j ct c cs w' i' j' ct' cs':nat).
    {:pattern (L.mem (w, PResp i j ct c cs) t); (L.mem (w', PResp i' j' ct' c cs') t)}
    L.mem (w, PResp i j ct c cs) t /\ L.mem (w', PResp i' j' ct' c cs') t ==>
    w == w' /\ i == i' /\ j == j' /\ ct == ct' /\ cs == cs'

(* ---------------------------------------------------------------------- *)
(* The DH store.                                                            *)

let sym_wit (h:R.hybrid) (t:ptable) (hd:H.raw) (c:nat) (xv:secret) (hon:bool) : prop =
  exists (w i j ct cs x0 ek cs0 cpub:nat).
    L.mem (w, PResp i j ct c cs) t /\ L.mem (x0, PInit i ek cs0) t /\
    hd == H.dh_handle x0 (h.R.codec.R.resp_share x0 ct cpub) /\
    xv == h.R.classical.R.cshared cs0 cpub /\
    (hon ==> (exists (r:nat). cpub == h.R.classical.R.cpublic r))

let dh_val (h:R.hybrid) (t:ptable) (hd:H.raw) (s:K.stored) : prop =
  (s.K.honest ==> Rep.Sym? (Rep.decode s.K.value)) /\
  (match Rep.decode s.K.value with
   | Rep.Sym c xv -> sym_wit h t hd c xv s.K.honest
   | Rep.Conc _ -> True)

let dh_ok (h:R.hybrid) (t:ptable) (k:H.raw -> option K.stored) : prop =
  forall (hd:H.raw). {:pattern (k hd)}
    (match k hd with None -> True | Some s -> dh_val h t hd s)

let salt_inj (k:H.raw -> option K.stored) : prop =
  forall (h1 h2:H.raw). {:pattern (k h1); (k h2)}
    (match k h1, k h2 with
     | Some s1, Some s2 -> s1.K.value == s2.K.value ==> h1 == h2
     | _ -> True)

(* ---------------------------------------------------------------------- *)
(* The random-function table.                                               *)

let ext_hd (lft rgt:H.raw) : H.raw = H.Extract HS lft rgt

let tab_at (l:plocal) (c:nat) (a:hash_algorithm) (salt x:secret) (lft rgt:H.raw) : prop =
  H.valid (ext_hd lft rgt) /\ H.algorithm (ext_hd lft rgt) == Some a /\
  (match sk l lft with Some s -> s.K.value == salt | None -> False) /\
  (match dk l rgt with Some s -> Rep.decode s.K.value == Rep.Sym c x | None -> False) /\
  Some? (Log.query (ext_hd lft rgt) (hlog l))

let tab_entry (l:plocal) (pt:DP.point) (v:secret) : prop =
  let (c,a,salt,x) = pt in
  L.length v == width a /\ (exists (lft rgt:H.raw). tab_at l c a salt x lft rgt)

let tab_ok (l:plocal) (tb:list (DP.point & secret)) : prop =
  forall (e:DP.point & secret). {:pattern (L.mem e tb)} L.mem e tb ==> tab_entry l (fst e) (snd e)

(* ---------------------------------------------------------------------- *)
(* The invariant.                                                           *)

let inv2 (h:R.hybrid) (l:plocal) (ps:DP.prf_state) : prop =
  hyp h /\
  tb_init h l.ltable (L.length l.users) /\
  tb_resp h l.ltable (L.length ps.DP.keys) /\
  tb_plain h l.ltable /\ tb_uinit l.ltable /\ tb_uresp l.ltable /\
  ST.keys_logged (l.lst.B.stores DH) /\ ST.keys_logged (l.lst.B.stores ESALT) /\
  ST.keys_logged (l.lst.B.stores HS) /\ ST.honest_keyed (l.lst.B.stores DH) /\
  salt_inj (sk l) /\ dh_ok h l.ltable (dk l) /\ tab_ok l ps.DP.table

let inv (h:R.hybrid) (y:plocal & DP.prf_state) : prop = inv2 h (fst y) (snd y)

(* ---------------------------------------------------------------------- *)
(* Uniqueness of honest DH values.                                          *)

let v_unique (h:R.hybrid) (l:plocal) (ps:DP.prf_state) (h1 h2:H.raw) (c:nat) (xv:secret)
  : Lemma (requires inv2 h l ps /\
        (match dk l h1 with Some s -> s.K.honest /\ Rep.decode s.K.value == Rep.Sym c xv | None -> False) /\
        (match dk l h2 with Some s -> Rep.decode s.K.value == Rep.Sym c xv | None -> False))
      (ensures h1 == h2)
  = let t = l.ltable in
    let cl = h.R.classical in
    let co = h.R.codec in
    let Some s1 = dk l h1 in
    let Some s2 = dk l h2 in
    assert (dh_val h t h1 s1);
    assert (dh_val h t h2 s2);
    assert (sym_wit h t h1 c xv true);
    assert (sym_wit h t h2 c xv s2.K.honest);
    eliminate exists (w i j ct cs x0 ek cs0 cpub:nat).
      L.mem (w, PResp i j ct c cs) t /\ L.mem (x0, PInit i ek cs0) t /\
      h1 == H.dh_handle x0 (co.R.resp_share x0 ct cpub) /\
      xv == cl.R.cshared cs0 cpub /\ (true ==> (exists (r:nat). cpub == cl.R.cpublic r))
    with begin
      eliminate exists (w' i' j' ct' cs' x0' ek' cs0' cpub':nat).
        L.mem (w', PResp i' j' ct' c cs') t /\ L.mem (x0', PInit i' ek' cs0') t /\
        h2 == H.dh_handle x0' (co.R.resp_share x0' ct' cpub') /\
        xv == cl.R.cshared cs0' cpub' /\
        (s2.K.honest ==> (exists (r:nat). cpub' == cl.R.cpublic r))
      with begin
        assert (i == i' /\ ct == ct');
        assert (x0 == x0' /\ cs0 == cs0');
        eliminate exists (r:nat). cpub == cl.R.cpublic r
        with begin
          assert (cl.R.cshared cs0 (cl.R.cpublic r) == cl.R.cshared cs0 cpub');
          assert (cpub' == cl.R.cpublic r)
        end
      end
    end

(* ---------------------------------------------------------------------- *)
(* Honest points and honest keys.                                           *)

let rec hp_intro (es:list (Log.entry DH)) (e:Log.entry DH) (c:nat) (x:secret)
  : Lemma (requires L.mem e es /\ e.Log.honest /\ Rep.decode e.Log.value == Rep.Sym c x)
      (ensures hp es c x)
  = match es with
    | e'::rest -> if e = e' then () else hp_intro rest e c x

let rec hp_elim (es:list (Log.entry DH)) (c:nat) (x:secret)
  : Lemma (requires hp es c x)
      (ensures exists (e:Log.entry DH). L.mem e es /\ e.Log.honest /\ Rep.decode e.Log.value == Rep.Sym c x)
  = match es with
    | e::rest -> if e.Log.honest && Rep.decode e.Log.value = Rep.Sym c x then () else hp_elim rest c x

(* An honest key gives an honest point. *)
let key_hp (st:K.state DH) (hd:H.raw) (c:nat) (x:secret)
  : Lemma (requires ST.keys_logged st /\
        (match st.K.keys hd with Some s -> s.K.honest /\ Rep.decode s.K.value == Rep.Sym c x | None -> False))
      (ensures hp st.K.log.Log.entries c x)
  = Log.lookup_member hd st.K.log.Log.entries;
    let Some e = Log.lookup hd st.K.log.Log.entries in
    hp_intro st.K.log.Log.entries e c x

let hkey (k:H.raw -> option K.stored) (c:nat) (x:secret) : prop =
  exists (hd:H.raw). (match k hd with Some s -> s.K.honest /\ Rep.decode s.K.value == Rep.Sym c x | None -> False)

let hp_key (st:K.state DH) (c:nat) (x:secret)
  : Lemma (requires ST.honest_keyed st /\ hp st.K.log.Log.entries c x)
      (ensures hkey st.K.keys c x)
  = hp_elim st.K.log.Log.entries c x;
    eliminate exists (e:Log.entry DH). L.mem e st.K.log.Log.entries /\ e.Log.honest /\
      Rep.decode e.Log.value == Rep.Sym c x
    with assert (L.mem e st.K.log.Log.entries)

let hp_iff (st:K.state DH) (c:nat) (x:secret)
  : Lemma (requires ST.keys_logged st /\ ST.honest_keyed st)
      (ensures hp st.K.log.Log.entries c x <==> hkey st.K.keys c x)
  = (if hp st.K.log.Log.entries c x then hp_key st c x);
    introduce hkey st.K.keys c x ==> hp st.K.log.Log.entries c x
    with begin
      eliminate exists (hd:H.raw). (match st.K.keys hd with
        | Some s -> s.K.honest /\ Rep.decode s.K.value == Rep.Sym c x | None -> False)
      with key_hp st hd c x
    end

(* A key at an honest point is the honest key. *)
let hp_unique (h:R.hybrid) (l:plocal) (ps:DP.prf_state) (hd:H.raw) (c:nat) (x:secret)
  : Lemma (requires inv2 h l ps /\ hp (dh_entries l.lst) c x /\
        (match dk l hd with Some s -> Rep.decode s.K.value == Rep.Sym c x | None -> False))
      (ensures (match dk l hd with Some s -> s.K.honest | None -> False))
  = hp_key (l.lst.B.stores DH) c x;
    eliminate exists (h1:H.raw). (match dk l h1 with
        | Some s -> s.K.honest /\ Rep.decode s.K.value == Rep.Sym c x | None -> False)
    with v_unique h l ps h1 hd c x

(* ---------------------------------------------------------------------- *)
(* Exponent-table lemmas.                                                   *)

let rec plookup_mem (x:nat) (t:ptable)
  : Lemma (match plookup x t with Some ke -> L.mem (x, ke) t | None -> True)
  = match t with [] -> () | _::rest -> plookup_mem x rest

let rec pfind_mem (i ct:nat) (t:ptable)
  : Lemma (match pfind i ct t with
      | Some c -> exists (w j cs:nat). L.mem (w, PResp i j ct c cs) t
      | None -> True)
  = match t with
    | [] -> ()
    | (w,PResp i' j ct' c cs)::rest ->
      if i' = i && ct' = ct then assert (L.mem (w, PResp i j ct c cs) t)
      else begin
        pfind_mem i ct rest;
        match pfind i ct rest with
        | Some c' ->
          eliminate exists (w j cs:nat). L.mem (w, PResp i j ct c' cs) rest
          with assert (L.mem (w, PResp i j ct c' cs) t)
        | None -> ()
      end
    | _::rest ->
      pfind_mem i ct rest;
      match pfind i ct rest with
      | Some c' ->
        eliminate exists (w j cs:nat). L.mem (w, PResp i j ct c' cs) rest
        with assert (L.mem (w, PResp i j ct c' cs) t)
      | None -> ()

let rec pfind_some (i ct w j c cs:nat) (t:ptable)
  : Lemma (requires L.mem (w, PResp i j ct c cs) t) (ensures Some? (pfind i ct t))
  = match t with
    | (w', PResp i' _ ct' _ _)::rest ->
      if i' = i && ct' = ct then () else pfind_some i ct w j c cs rest
    | _::rest -> pfind_some i ct w j c cs rest

let init_role (h:R.hybrid) (t:ptable) (nu x i ek cs:nat)
  : Lemma (requires hyp h /\ tb_init h t nu /\ L.mem (x, PInit i ek cs) t)
      (ensures h.R.codec.R.role x == R.Init)
  = ()

let resp_role (h:R.hybrid) (t:ptable) (nk w i j ct c cs:nat)
  : Lemma (requires hyp h /\ tb_resp h t nk /\ L.mem (w, PResp i j ct c cs) t)
      (ensures h.R.codec.R.role w == R.Resp)
  = ()

(* The first entry of an initiator share is its PInit entry. *)
let rec plookup_init (h:R.hybrid) (nu nk:nat) (t0 t:ptable) (x i ek cs:nat)
  : Lemma (requires hyp h /\ tb_init h t0 nu /\ tb_resp h t0 nk /\ tb_plain h t0 /\ tb_uinit t0 /\
        (forall e. L.mem e t ==> L.mem e t0) /\ L.mem (x, PInit i ek cs) t)
      (ensures plookup x t == Some (PInit i ek cs))
  = match t with
    | (y, ke)::rest ->
      if y = x then begin
        assert (L.mem (x, PInit i ek cs) t0);
        match ke with
        | PInit i' ek' cs' -> assert (L.mem (x, PInit i' ek' cs') t0)
        | PPlain e -> assert (L.mem (x, PPlain e) t0)
        | PResp i' j ct c cs' -> assert (L.mem (x, PResp i' j ct c cs') t0)
      end
      else plookup_init h nu nk t0 rest x i ek cs
