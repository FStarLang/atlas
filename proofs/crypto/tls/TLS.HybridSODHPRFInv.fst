module TLS.HybridSODHPRFInv

(* Invariants and run lemmas for the dual-PRF simulator S2
   (TLS.HybridSODHPRFSim) against the REAL dual-PRF check game. *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module F = SSProve.Function
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module KG = TLS.KEMGames
module DP = TLS.DualPRFGames
module DPC = TLS.DualPRFCheckGames
module R = TLS.HybridSODHRecord
module S = TLS.HybridSODHSim
module Rep = TLS.HybridSODHRep
open TLS.HybridSODHPRFSim

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* ---------------------------------------------------------------------- *)
(* Lists.                                                                   *)

let rec split_append (a x:secret)
  : Lemma (ensures L.splitAt (L.length a) (L.append a x) == (a,x)) (decreases a)
  = match a with
    | [] -> ()
    | _::rest -> split_append rest x

let rec split_parts (n:nat) (w:secret)
  : Lemma (ensures (let (a,x) = L.splitAt n w in
      L.append a x == w /\ (L.length w >= n ==> L.length a == n)))
      (decreases w)
  = match w with
    | [] -> ()
    | _::rest -> if n = 0 then () else split_parts (n - 1) rest

let rec append_inj (a b x y:secret)
  : Lemma (requires L.length a == L.length b /\ L.append a x == L.append b y)
      (ensures a == b /\ x == y)
      (decreases a)
  = match a, b with
    | [], [] -> ()
    | _::ra, _::rb -> append_inj ra rb x y

let rec append_length (a x:secret)
  : Lemma (ensures L.length (L.append a x) == L.length a + L.length x) (decreases a)
  = match a with
    | [] -> ()
    | _::rest -> append_length rest x

(* ---------------------------------------------------------------------- *)
(* Invariants.                                                              *)

let rep_ok (n:nat) (v:secret) : bool =
  match Rep.decode v with
  | Rep.Sym c _ -> c < n
  | Rep.Conc _ -> true

let rec log_ok (n:nat) (es:list (Log.entry DH)) : bool =
  match es with
  | [] -> true
  | e::rest -> rep_ok n e.Log.value && log_ok n rest

let rec list_ok (n:nat) (vs:list secret) : bool =
  match vs with
  | [] -> true
  | v::rest -> rep_ok n v && list_ok n rest

let keys_ok (n:nat) (k:H.raw -> option K.stored) : prop =
  forall (hh:H.raw). {:pattern (k hh)}
    (match k hh with Some st -> rep_ok n st.K.value | None -> true)

let store_ok (n:nat) (st:K.state DH) : prop =
  keys_ok n st.K.keys /\ log_ok n st.K.log.Log.entries /\ list_ok n st.K.log.Log.mapped

let input_ok (n:nat) (x:C.input) : bool =
  match x with
  | C.ExtractInput _ _ v -> rep_ok n v
  | _ -> true

let rec raw_ok (n:nat) (raw:list C.input) : bool =
  match raw with
  | [] -> true
  | x::rest -> input_ok n x && raw_ok n rest

let rec table_ok (n:nat) (t:ptable) : bool =
  match t with
  | [] -> true
  | (_,PResp _ _ _ c _)::rest -> c < n && table_ok n rest
  | _::rest -> table_ok n rest

let rec widths (kw:nat) (keys:list secret) : bool =
  match keys with
  | [] -> true
  | k::rest -> L.length k = kw && widths kw rest

let rec inj_with (keys:list secret) (v:secret) (es:list (Log.entry DH)) : prop =
  match es with
  | [] -> True
  | e::rest ->
    (Rep.eligible e ==> (Rep.rho keys e.Log.value == Rep.rho keys v ==> e.Log.value == v)) /\
    inj_with keys v rest

let rec inj (keys:list secret) (es:list (Log.entry DH)) : prop =
  match es with
  | [] -> True
  | e::rest -> (Rep.eligible e ==> inj_with keys e.Log.value rest) /\ inj keys rest

let pinv (kw:nat) (y:plocal & DP.prf_state) : prop =
  let l = fst y in
  let keys = (snd y).DP.keys in
  let n = L.length keys in
  widths kw keys /\ table_ok n l.ltable /\ store_ok n (l.lst.B.stores DH) /\
  raw_ok n l.raw /\ inj keys (dh_entries l.lst)

(* ---------------------------------------------------------------------- *)
(* Keys.                                                                    *)

let rec widths_index (kw:nat) (keys:list secret) (c:nat)
  : Lemma (requires widths kw keys /\ c < L.length keys)
      (ensures L.length (L.index keys c) == kw)
  = match keys with
    | _::rest -> if c = 0 then () else widths_index kw rest (c - 1)

let rec widths_snoc (kw:nat) (keys:list secret) (k:secret)
  : Lemma (requires widths kw keys /\ L.length k == kw)
      (ensures widths kw (L.append keys [k]))
  = match keys with
    | [] -> ()
    | _::rest -> widths_snoc kw rest k

let rec index_snoc (keys:list secret) (k:secret) (c:nat)
  : Lemma (requires c <= L.length keys)
      (ensures L.length (L.append keys [k]) == L.length keys + 1 /\
        L.index (L.append keys [k]) c == (if c = L.length keys then k else L.index keys c))
  = FStar.List.Tot.Properties.append_length keys [k];
    match keys with
    | [] -> ()
    | _::rest -> if c = 0 then () else index_snoc rest k (c - 1)

let key_of_snoc (keys:list secret) (k:secret) (c:nat)
  : Lemma (requires c <= L.length keys)
      (ensures Rep.key_of (L.append keys [k]) c == (if c = L.length keys then k else Rep.key_of keys c))
  = index_snoc keys k c

let rho_snoc (keys:list secret) (k:secret) (v:secret)
  : Lemma (requires rep_ok (L.length keys) v)
      (ensures Rep.rho (L.append keys [k]) v == Rep.rho keys v)
  = match Rep.decode v with
    | Rep.Conc _ -> ()
    | Rep.Sym c _ -> key_of_snoc keys k c

(* ---------------------------------------------------------------------- *)
(* Equality tests and canonicalization in the real check game.             *)

let eqv (keys:list secret) (a b:secret) : bool = Rep.rho keys a = Rep.rho keys b

unfold let real_step (p:C.primitives) (kw:nat) = DPC.check_step p kw false

let sym_conc_real (#b:Type0) (p:C.primitives) (kw:nat) (ps:DP.prf_state) (c:nat) (x w:secret)
  (k:bool -> check_code b)
  : Lemma (requires widths kw ps.DP.keys /\ c < L.length ps.DP.keys)
      (ensures E.run (O.bind (sym_conc kw c x w) k) (real_step p kw) ps ==
        E.run (k (L.append (Rep.key_of ps.DP.keys c) x = w)) (real_step p kw) ps)
  = let keys = ps.DP.keys in
    let kc = Rep.key_of keys c in
    widths_index kw keys c;
    if L.length w >= kw && snd (L.splitAt kw w) = x then begin
      split_parts kw w;
      let (a,_) = L.splitAt kw w in
      (if L.append kc x = w then append_inj kc a x x);
      E.call_normal (DPC.CCheck c a) (fun y -> O.bind (O.Ret y) k) (real_step p kw) ps ps (L.index keys c = a)
    end else begin
      if L.append kc x = w then begin
        append_length kc x;
        split_append kc x
      end
    end

let eq_test_real (#b:Type0) (p:C.primitives) (kw:nat) (ps:DP.prf_state) (a r:secret)
  (k:bool -> check_code b)
  : Lemma (requires widths kw ps.DP.keys /\ rep_ok (L.length ps.DP.keys) a /\
        rep_ok (L.length ps.DP.keys) r)
      (ensures E.run (O.bind (eq_test kw a r) k) (real_step p kw) ps ==
        E.run (k (eqv ps.DP.keys a r)) (real_step p kw) ps)
  = let keys = ps.DP.keys in
    match Rep.decode a, Rep.decode r with
    | Rep.Conc _, Rep.Conc _ -> ()
    | Rep.Sym c x, Rep.Conc w -> sym_conc_real p kw ps c x w k
    | Rep.Conc w, Rep.Sym c x -> sym_conc_real p kw ps c x w k
    | Rep.Sym c x, Rep.Sym d y ->
      widths_index kw keys c;
      widths_index kw keys d;
      let kc = Rep.key_of keys c in
      let kd = Rep.key_of keys d in
      (if L.append kc x = L.append kd y then append_inj kc kd x y);
      if x = y then
        E.call_normal (DPC.CSame c d) (fun z -> O.bind (O.Ret z) k) (real_step p kw) ps ps
          (L.index keys c = L.index keys d)
      else ()

let rec canon_spec (keys:list secret) (es:list (Log.entry DH)) (r:secret) : secret =
  match es with
  | [] -> r
  | e::rest -> if Rep.eligible e && eqv keys e.Log.value r then e.Log.value else canon_spec keys rest r

let rec canon_real (p:C.primitives) (kw:nat) (ps:DP.prf_state) (es:list (Log.entry DH)) (r:secret)
  : Lemma (requires widths kw ps.DP.keys /\ log_ok (L.length ps.DP.keys) es /\
        rep_ok (L.length ps.DP.keys) r)
      (ensures E.run (canon kw es r) (real_step p kw) ps ==
        D.Return (E.Normal (canon_spec ps.DP.keys es r,ps)))
      (decreases es)
  = match es with
    | [] -> ()
    | e::rest ->
      if Rep.eligible e then begin
        eq_test_real p kw ps e.Log.value r (canon_k kw e rest r);
        if eqv ps.DP.keys e.Log.value r then () else canon_real p kw ps rest r
      end else canon_real p kw ps rest r

let rec canon_ok (keys:list secret) (es:list (Log.entry DH)) (r:secret)
  : Lemma (requires log_ok (L.length keys) es /\ rep_ok (L.length keys) r)
      (ensures rep_ok (L.length keys) (canon_spec keys es r) /\
        Rep.rho keys (canon_spec keys es r) == Rep.rho keys r)
  = match es with
    | [] -> ()
    | _::rest -> canon_ok keys rest r

(* ---------------------------------------------------------------------- *)
(* Injectivity and the renaming condition.                                  *)

let rec inj_with_mem (keys:list secret) (v:secret) (es:list (Log.entry DH)) (e:Log.entry DH)
  : Lemma (requires inj_with keys v es /\ L.memP e es /\ Rep.eligible e /\
        Rep.rho keys e.Log.value == Rep.rho keys v)
      (ensures e.Log.value == v)
  = match es with
    | e'::rest -> FStar.Classical.or_elim
        #(e == e') #(L.memP e rest) #(fun _ -> e.Log.value == v)
        (fun _ -> ()) (fun _ -> inj_with_mem keys v rest e)

let rec inj_mem (keys:list secret) (es:list (Log.entry DH)) (e1 e2:Log.entry DH)
  : Lemma (requires inj keys es /\ L.memP e1 es /\ L.memP e2 es /\ Rep.eligible e1 /\
        Rep.eligible e2 /\ Rep.rho keys e1.Log.value == Rep.rho keys e2.Log.value)
      (ensures e1.Log.value == e2.Log.value)
  = match es with
    | e::rest ->
      if FStar.IndefiniteDescription.strong_excluded_middle (e1 == e) then begin
        if FStar.IndefiniteDescription.strong_excluded_middle (e2 == e) then ()
        else inj_with_mem keys e.Log.value rest e2
      end else if FStar.IndefiniteDescription.strong_excluded_middle (e2 == e) then
        inj_with_mem keys e.Log.value rest e1
      else inj_mem keys rest e1 e2

(* The canonical value: an eligible witness with an equal value, if any. *)
let rec canon_cases (keys:list secret) (es:list (Log.entry DH)) (r:secret)
  : Lemma (ensures
      (canon_spec keys es r == r /\
        (forall (e:Log.entry DH). L.memP e es /\ Rep.eligible e ==>
          Rep.rho keys e.Log.value =!= Rep.rho keys r)) \/
      (exists (e0:Log.entry DH). L.memP e0 es /\ Rep.eligible e0 /\
        canon_spec keys es r == e0.Log.value /\ Rep.rho keys e0.Log.value == Rep.rho keys r))
  = match es with
    | [] -> ()
    | e::rest -> canon_cases keys rest r

let rec agree_none (keys:list secret) (es:list (Log.entry DH)) (r:secret)
  : Lemma (requires forall (e:Log.entry DH). L.memP e es /\ Rep.eligible e ==>
          Rep.rho keys e.Log.value =!= Rep.rho keys r)
      (ensures Rep.agree (Rep.rho keys) es r)
  = match es with
    | [] -> ()
    | _::rest -> agree_none keys rest r

let rec agree_some (keys:list secret) (all es:list (Log.entry DH)) (e0:Log.entry DH)
  : Lemma (requires inj keys all /\ L.memP e0 all /\ Rep.eligible e0 /\
        (forall (e:Log.entry DH). L.memP e es ==> L.memP e all))
      (ensures Rep.agree (Rep.rho keys) es e0.Log.value)
  = match es with
    | [] -> ()
    | e::rest ->
      (if Rep.eligible e && Rep.rho keys e.Log.value = Rep.rho keys e0.Log.value
       then inj_mem keys all e e0);
      agree_some keys all rest e0

let canon_agree (keys:list secret) (es:list (Log.entry DH)) (r:secret)
  : Lemma (requires inj keys es)
      (ensures Rep.agree (Rep.rho keys) es (canon_spec keys es r))
  = canon_cases keys es r;
    FStar.Classical.or_elim
      #(canon_spec keys es r == r /\
        (forall (e:Log.entry DH). L.memP e es /\ Rep.eligible e ==>
          Rep.rho keys e.Log.value =!= Rep.rho keys r))
      #(exists (e0:Log.entry DH). L.memP e0 es /\ Rep.eligible e0 /\
        canon_spec keys es r == e0.Log.value /\ Rep.rho keys e0.Log.value == Rep.rho keys r)
      #(fun _ -> Rep.agree (Rep.rho keys) es (canon_spec keys es r))
      (fun _ -> agree_none keys es r)
      (fun _ ->
        FStar.Classical.exists_elim (Rep.agree (Rep.rho keys) es (canon_spec keys es r))
          #(Log.entry DH)
          #(fun e0 -> L.memP e0 es /\ Rep.eligible e0 /\
            canon_spec keys es r == e0.Log.value /\ Rep.rho keys e0.Log.value == Rep.rho keys r)
          ()
          (fun e0 -> agree_some keys es es e0))

(* ---------------------------------------------------------------------- *)
(* Growth of the key list.                                                  *)

let rec log_ok_mono (n:nat) (es:list (Log.entry DH))
  : Lemma (requires log_ok n es) (ensures log_ok (n + 1) es)
  = match es with [] -> () | _::rest -> log_ok_mono n rest

let rec list_ok_mono (n:nat) (vs:list secret)
  : Lemma (requires list_ok n vs) (ensures list_ok (n + 1) vs)
  = match vs with [] -> () | _::rest -> list_ok_mono n rest

let rec raw_ok_mono (n:nat) (raw:list C.input)
  : Lemma (requires raw_ok n raw) (ensures raw_ok (n + 1) raw)
  = match raw with [] -> () | _::rest -> raw_ok_mono n rest

let rec table_ok_mono (n:nat) (t:ptable)
  : Lemma (requires table_ok n t) (ensures table_ok (n + 1) t)
  = match t with [] -> () | _::rest -> table_ok_mono n rest

let store_ok_mono (n:nat) (st:K.state DH)
  : Lemma (requires store_ok n st) (ensures store_ok (n + 1) st)
  = log_ok_mono n st.K.log.Log.entries;
    list_ok_mono n st.K.log.Log.mapped

let rec inj_with_snoc (keys:list secret) (k v:secret) (es:list (Log.entry DH))
  : Lemma (requires log_ok (L.length keys) es /\ rep_ok (L.length keys) v /\ inj_with keys v es)
      (ensures inj_with (L.append keys [k]) v es)
  = rho_snoc keys k v;
    match es with
    | [] -> ()
    | e::rest -> rho_snoc keys k e.Log.value; inj_with_snoc keys k v rest

let rec inj_snoc (keys:list secret) (k:secret) (es:list (Log.entry DH))
  : Lemma (requires log_ok (L.length keys) es /\ inj keys es)
      (ensures inj (L.append keys [k]) es)
  = match es with
    | [] -> ()
    | e::rest ->
      (if Rep.eligible e then inj_with_snoc keys k e.Log.value rest);
      inj_snoc keys k rest

let rec resolve_snoc (keys:list secret) (k:secret) (t:ptable)
  : Lemma (requires table_ok (L.length keys) t)
      (ensures L.map (resolve_entry (L.append keys [k])) t == L.map (resolve_entry keys) t)
  = match t with
    | [] -> ()
    | (_,ke)::rest ->
      (match ke with PResp _ _ _ c _ -> key_of_snoc keys k c | _ -> ());
      resolve_snoc keys k rest

let rec ctable_snoc (p:C.primitives) (keys:list secret) (k:secret) (raw:list C.input)
  : Lemma (requires raw_ok (L.length keys) raw)
      (ensures ctable p (L.append keys [k]) raw == ctable p keys raw)
  = match raw with
    | [] -> ()
    | x::rest ->
      (match x with C.ExtractInput _ _ v -> rho_snoc keys k v | _ -> ());
      ctable_snoc p keys k rest

let rec map_entries_ext (f g:secret -> secret) (es:list (Log.entry DH))
  : Lemma (requires forall (e:Log.entry DH). L.memP e es ==> f e.Log.value == g e.Log.value)
      (ensures L.map (Rep.map_entry f) es == L.map (Rep.map_entry g) es)
  = match es with [] -> () | _::rest -> map_entries_ext f g rest

let rec map_list_ext (f g:secret -> secret) (vs:list secret)
  : Lemma (requires forall (v:secret). L.memP v vs ==> f v == g v)
      (ensures L.map f vs == L.map g vs)
  = match vs with [] -> () | _::rest -> map_list_ext f g rest

let map_keys_eta (f:secret -> secret) (k:H.raw -> option K.stored)
  : Lemma (Rep.map_keys f k == (fun (hh:H.raw) -> Rep.map_keys f k hh))
  = assert (Rep.map_keys f k == (fun (hh:H.raw) -> Rep.map_keys f k hh))
      by (FStar.Tactics.norm [delta_only [`%Rep.map_keys]]; FStar.Tactics.trefl ())

let map_keys_ext (f g:secret -> secret) (k:H.raw -> option K.stored)
  : Lemma (requires forall (hh:H.raw). (match k hh with Some st -> f st.K.value == g st.K.value | None -> True))
      (ensures Rep.map_keys f k == Rep.map_keys g k)
  = let aux (hh:H.raw) : Lemma (Rep.map_keys f k hh == Rep.map_keys g k hh)
      = match k hh with Some st -> () | None -> () in
    FStar.Classical.forall_intro aux;
    F.abstract_ext #H.raw #(fun _ -> option K.stored) (Rep.map_keys f k) (Rep.map_keys g k);
    map_keys_eta f k;
    map_keys_eta g k

let map_state_ext (f g:secret -> secret) (d:K.state DH)
  : Lemma (requires
      (forall (hh:H.raw). (match d.K.keys hh with Some st -> f st.K.value == g st.K.value | None -> True)) /\
      (forall (e:Log.entry DH). L.memP e d.K.log.Log.entries ==> f e.Log.value == g e.Log.value) /\
      (forall (v:secret). L.memP v d.K.log.Log.mapped ==> f v == g v))
      (ensures Rep.map_state f d == Rep.map_state g d)
  = map_keys_ext f g d.K.keys;
    map_entries_ext f g d.K.log.Log.entries;
    map_list_ext f g d.K.log.Log.mapped

let rec log_ok_mem (n:nat) (es:list (Log.entry DH)) (e:Log.entry DH)
  : Lemma (requires log_ok n es /\ L.memP e es) (ensures rep_ok n e.Log.value)
  = match es with
    | e'::rest -> FStar.Classical.or_elim #(e == e') #(L.memP e rest) #(fun _ -> rep_ok n e.Log.value)
        (fun _ -> ()) (fun _ -> log_ok_mem n rest e)

let rec list_ok_mem (n:nat) (vs:list secret) (v:secret)
  : Lemma (requires list_ok n vs /\ L.memP v vs) (ensures rep_ok n v)
  = match vs with
    | v'::rest -> FStar.Classical.or_elim #(v == v') #(L.memP v rest) #(fun _ -> rep_ok n v)
        (fun _ -> ()) (fun _ -> list_ok_mem n rest v)

let map_state_snoc (keys:list secret) (k:secret) (d:K.state DH)
  : Lemma (requires store_ok (L.length keys) d)
      (ensures Rep.map_state (Rep.rho (L.append keys [k])) d == Rep.map_state (Rep.rho keys) d)
  = let n = L.length keys in
    let a1 (hh:H.raw) : Lemma (match d.K.keys hh with
        | Some st -> Rep.rho (L.append keys [k]) st.K.value == Rep.rho keys st.K.value | None -> True)
      = match d.K.keys hh with Some st -> rho_snoc keys k st.K.value | None -> () in
    let a2 (e:Log.entry DH) : Lemma (L.memP e d.K.log.Log.entries ==>
        Rep.rho (L.append keys [k]) e.Log.value == Rep.rho keys e.Log.value)
      = FStar.Classical.move_requires (log_ok_mem n d.K.log.Log.entries) e;
        if rep_ok n e.Log.value then rho_snoc keys k e.Log.value in
    let a3 (v:secret) : Lemma (L.memP v d.K.log.Log.mapped ==>
        Rep.rho (L.append keys [k]) v == Rep.rho keys v)
      = FStar.Classical.move_requires (list_ok_mem n d.K.log.Log.mapped) v;
        if rep_ok n v then rho_snoc keys k v in
    FStar.Classical.forall_intro a1;
    FStar.Classical.forall_intro a2;
    FStar.Classical.forall_intro a3;
    map_state_ext (Rep.rho (L.append keys [k])) (Rep.rho keys) d

let proj_snoc (keys:list secret) (k:secret) (crypto:C.table) (s:B.state)
  : Lemma (requires store_ok (L.length keys) (s.B.stores DH))
      (ensures Rep.proj (Rep.rho (L.append keys [k])) crypto s == Rep.proj (Rep.rho keys) crypto s)
  = map_state_snoc keys k (s.B.stores DH)

let project_snoc (p:C.primitives) (kw:nat) (l:plocal) (ps:DP.prf_state) (k:secret)
  : Lemma (requires pinv kw (l,ps))
      (ensures project p (l,{ps with DP.keys = L.append ps.DP.keys [k]}) == project p (l,ps))
  = let keys = ps.DP.keys in
    resolve_snoc keys k l.ltable;
    ctable_snoc p keys k l.raw;
    proj_snoc keys k (ctable p keys l.raw) l.lst

let pinv_snoc (kw:nat) (l:plocal) (ps:DP.prf_state) (k:secret)
  : Lemma (requires pinv kw (l,ps) /\ L.length k == kw)
      (ensures pinv kw (l,{ps with DP.keys = L.append ps.DP.keys [k]}))
  = let keys = ps.DP.keys in
    let n = L.length keys in
    FStar.List.Tot.Properties.append_length keys [k];
    widths_snoc kw keys k;
    table_ok_mono n l.ltable;
    store_ok_mono n (l.lst.B.stores DH);
    raw_ok_mono n l.raw;
    inj_snoc keys k (dh_entries l.lst)

(* ---------------------------------------------------------------------- *)
(* Tables under resolution.                                                 *)

let rec lookup_resolve (keys:list secret) (x:nat) (t:ptable)
  : Lemma (S.lookup x (L.map (resolve_entry keys) t) ==
      (match plookup x t with None -> None | Some ke -> Some (resolve keys ke)))
  = match t with [] -> () | _::rest -> lookup_resolve keys x rest

let rec find_resolve (keys:list secret) (i ct:nat) (t:ptable)
  : Lemma (S.find_challenge i ct (L.map (resolve_entry keys) t) ==
      (match pfind i ct t with None -> None | Some c -> Some (Rep.key_of keys c)))
  = match t with [] -> () | _::rest -> find_resolve keys i ct rest

let honest_target_resolve (h:R.hybrid) (keys:list secret) (g:nat) (t:ptable)
  : Lemma (S.honest_target h g (L.map (resolve_entry keys) t) == phonest_target h g t)
  = lookup_resolve keys (TLS.HybridSODHCorrectness.target h g) t

let rec pfind_ok (n:nat) (i ct:nat) (t:ptable)
  : Lemma (requires table_ok n t)
      (ensures (match pfind i ct t with Some c -> c < n | None -> True))
  = match t with [] -> () | _::rest -> pfind_ok n i ct rest

let rec plookup_ok (n:nat) (x:nat) (t:ptable)
  : Lemma (requires table_ok n t)
      (ensures (match plookup x t with Some (PResp _ _ _ c _) -> c < n | _ -> True))
  = match t with [] -> () | _::rest -> plookup_ok n x rest
