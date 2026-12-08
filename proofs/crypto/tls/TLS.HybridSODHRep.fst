module TLS.HybridSODHRep

(* Symbolic DH values for the dual-PRF reduction of the hybrid SODH proof.

   The dual-PRF reduction cannot compute the DH value K_c ++ X of an entry
   whose KEM key K_c is a dual-PRF key.  It stores instead a *representation*
   (a tagged encoding, itself a secret):
     encode (Conc w)   = true  :: w                   (a concrete value)
     encode (Sym c X)  = false :: unary c ++ X        (K_c ++ X, K_c unknown)
   and [rho keys] maps a representation to the value it stands for.

   This module proves that the Core DH store (pattern Z, mapping Unlimited,
   no idealization) commutes with renaming its values by any function f,
   provided that, for a dishonest insertion, f does not create or destroy
   equalities between the new value and the eligible mapping witnesses
   (dishonest, canonical entries) [agree]. *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module F = SSProve.Function
module P = SSProve.Projection
module A = SSProve.Access
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module PG = TLS.PrimitiveGames

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* ---------------------------------------------------------------------- *)
(* Encoding.                                                                *)

type symval =
  | Conc : secret -> symval
  | Sym : nat -> secret -> symval

let rec unary (c:nat) : Tot secret (decreases c) =
  if c = 0 then [false] else true :: unary (c - 1)

let rec ununary (s:secret) : Tot (option (nat & secret)) (decreases s) =
  match s with
  | [] -> None
  | false :: rest -> Some (0, rest)
  | true :: rest ->
    (match ununary rest with
     | None -> None
     | Some (c, r) -> Some (c + 1, r))

let rec ununary_unary (c:nat) (x:secret)
  : Lemma (ensures ununary (L.append (unary c) x) == Some (c, x)) (decreases c)
  = if c = 0 then () else ununary_unary (c - 1) x

let encode (v:symval) : secret =
  match v with
  | Conc w -> true :: w
  | Sym c x -> false :: L.append (unary c) x

let decode (s:secret) : symval =
  match s with
  | true :: w -> Conc w
  | false :: rest ->
    (match ununary rest with
     | Some (c, x) -> Sym c x
     | None -> Conc [])
  | [] -> Conc []

let decode_encode (v:symval) : Lemma (decode (encode v) == v) [SMTPat (decode (encode v))]
  = match v with
    | Conc _ -> ()
    | Sym c x -> ununary_unary c x

let encode_injective (v w:symval) : Lemma (encode v == encode w ==> v == w)
  = decode_encode v; decode_encode w

let key_of (keys:list secret) (c:nat) : secret =
  if c < L.length keys then L.index keys c else []

let real_of (keys:list secret) (v:symval) : secret =
  match v with
  | Conc w -> w
  | Sym c x -> L.append (key_of keys c) x

let rho (keys:list secret) (s:secret) : secret = real_of keys (decode s)

let rho_encode (keys:list secret) (v:symval)
  : Lemma (rho keys (encode v) == real_of keys v) [SMTPat (rho keys (encode v))]
  = ()

(* ---------------------------------------------------------------------- *)
(* Renaming the values of a store.                                          *)

let map_stored (f:secret -> secret) (o:option K.stored) : option K.stored =
  match o with
  | None -> None
  | Some st -> Some ({K.value = f st.K.value; K.honest = st.K.honest})

let map_entry (#n:name) (f:secret -> secret) (e:Log.entry n) : Log.entry n =
  {Log.source = e.Log.source; Log.target = e.Log.target; Log.honest = e.Log.honest;
   Log.value = f e.Log.value}

let map_log (#n:name) (f:secret -> secret) (l:Log.log n) : Log.log n =
  {Log.entries = L.map (map_entry f) l.Log.entries; Log.mapped = L.map f l.Log.mapped}

let map_keys (f:secret -> secret) (k:H.raw -> option K.stored) : H.raw -> option K.stored =
  fun h -> map_stored f (k h)

let map_state (#n:name) (f:secret -> secret) (s:K.state n) : K.state n =
  {K.keys = map_keys f s.K.keys; K.log = map_log f s.K.log}

let map_answer (#n:name) (f:secret -> secret) (a:Log.answer n) : Log.answer n =
  match a with
  | Log.Logged t l -> Log.Logged t (map_log f l)
  | Log.Rejected -> Log.Rejected
  | Log.Won -> Log.Won

let eligible (#n:name) (e:Log.entry n) : bool = e.Log.source = e.Log.target && not e.Log.honest

(* The renaming condition for a dishonest insertion of [r]. *)
let rec agree (#n:name) (f:secret -> secret) (entries:list (Log.entry n)) (r:secret) : prop =
  match entries with
  | [] -> True
  | e :: rest ->
    (eligible e ==> (e.Log.value == r <==> f e.Log.value == f r)) /\ agree f rest r

let rec lookup_map (#n:name) (f:secret -> secret) (h:H.raw) (entries:list (Log.entry n))
  : Lemma (Log.lookup h (L.map (map_entry f) entries) ==
      (match Log.lookup h entries with None -> None | Some e -> Some (map_entry f e)))
  = match entries with
    | [] -> ()
    | _ :: rest -> lookup_map f h rest

let query_map (#n:name) (f:secret -> secret) (h:H.raw) (l:Log.log n)
  : Lemma (Log.query h (map_log f l) == Log.query h l)
  = lookup_map f h l.Log.entries

let rec remove_map (#n:name) (f:secret -> secret) (h:H.raw) (entries:list (Log.entry n))
  : Lemma (Log.remove h (L.map (map_entry f) entries) == L.map (map_entry f) (Log.remove h entries))
  = match entries with
    | [] -> ()
    | _ :: rest -> remove_map f h rest

let put_map (#n:name) (f:secret -> secret) (e:Log.entry n) (l:Log.log n)
  : Lemma (Log.put (map_entry f e) (map_log f l) == map_log f (Log.put e l))
  = remove_map f e.Log.source l.Log.entries

let rec find_mapping_map (#n:name) (f:secret -> secret) (level:nat) (honest:bool)
  (r:secret) (used used':bool) (entries:list (Log.entry n))
  : Lemma (requires honest \/ agree f entries r)
      (ensures Log.find_mapping Log.Unlimited level honest (f r) used' (L.map (map_entry f) entries) ==
        (match Log.find_mapping Log.Unlimited level honest r used entries with
         | None -> None
         | Some e -> Some (map_entry f e)))
  = match entries with
    | [] -> ()
    | _ :: rest -> find_mapping_map f level honest r used used' rest

let rec collision_z (#n:name) (level:nat) (honest:bool) (key:secret) (entries:list (Log.entry n))
  : Lemma (Log.collision_action Log.Z level honest key entries == Log.Allow)
  = match entries with
    | [] -> ()
    | _ :: rest -> collision_z level honest key rest

let unq_map (#n:name) (f:secret -> secret) (h:Log.named_handle n) (honest:bool) (r:secret)
  (l:Log.log n)
  : Lemma (requires honest \/ agree f l.Log.entries r)
      (ensures Log.unq Log.Z Log.Unlimited h honest (f r) (map_log f l) ==
        map_answer f (Log.unq Log.Z Log.Unlimited h honest r l))
  = find_mapping_map f (H.level h) honest r (L.mem r l.Log.mapped) (L.mem (f r) (L.map f l.Log.mapped))
      l.Log.entries;
    collision_z (H.level h) honest r l.Log.entries;
    collision_z (H.level h) honest (f r) (L.map (map_entry f) l.Log.entries);
    match Log.find_mapping Log.Unlimited (H.level h) honest r (L.mem r l.Log.mapped) l.Log.entries with
    | Some old ->
      put_map f ({Log.source = h; Log.target = old.Log.target; Log.honest = honest; Log.value = r}) l
    | None ->
      put_map f ({Log.source = h; Log.target = h; Log.honest = honest; Log.value = r}) l

let ifv (k:H.raw -> option K.stored) (h:H.handle) (honest:bool) (key:secret) (other:H.raw)
  : option K.stored =
  if other = h then Some ({K.value = key; K.honest = honest}) else k other

let ifn (k:H.raw -> option K.stored) (h:H.handle) (honest:bool) (key:secret)
  : H.raw -> option K.stored =
  fun other -> ifv k h honest key other

let install_ifn (#n:name) (s:K.state n) (h:H.handle) (honest:bool) (key:secret) (log:Log.log n)
  : Lemma (K.install s h h honest key log == {K.keys = ifn s.K.keys h honest key; K.log = log})
  = assert (K.install s h h honest key log == {K.keys = ifn s.K.keys h honest key; K.log = log})
      by (FStar.Tactics.norm [delta_only [`%ifn; `%ifv]]; FStar.Tactics.trefl ())

let install_other (#n:name) (s:K.state n) (h target:H.handle) (honest:bool) (key:secret) (log:Log.log n)
  : Lemma (requires target <> h) (ensures K.install s h target honest key log == {K.keys = s.K.keys; K.log = log})
  = ()

let ifn_g2 (f:secret -> secret) (k:H.raw -> option K.stored) (h:H.handle) (honest:bool)
  (key:secret) (o:H.raw) : option K.stored =
  map_stored f (ifv k h honest key o)

let ifn_map (f:secret -> secret) (k:H.raw -> option K.stored) (h:H.handle) (honest:bool) (key:secret)
  : Lemma (ifn (map_keys f k) h honest (f key) == map_keys f (ifn k h honest key))
  = F.abstract_ext (ifv (map_keys f k) h honest (f key)) (ifn_g2 f k h honest key);
    assert (ifn (map_keys f k) h honest (f key) == (fun (o:H.raw) -> ifv (map_keys f k) h honest (f key) o))
      by (FStar.Tactics.norm [delta_only [`%ifn]]; FStar.Tactics.trefl ());
    assert (map_keys f (ifn k h honest key) == (fun (o:H.raw) -> ifn_g2 f k h honest key o))
      by (FStar.Tactics.norm [delta_only [`%ifn; `%map_keys; `%ifn_g2]]; FStar.Tactics.trefl ())

let install_map (#n:name) (f:secret -> secret) (s:K.state n) (h target:H.handle) (honest:bool)
  (key:secret) (log:Log.log n)
  : Lemma (K.install (map_state f s) h target honest (f key) (map_log f log) ==
      map_state f (K.install s h target honest key log))
  = if target = h then begin
      install_ifn (map_state f s) h honest (f key) (map_log f log);
      install_ifn s h honest key log;
      ifn_map f s.K.keys h honest key
    end else begin
      install_other (map_state f s) h target honest (f key) (map_log f log);
      install_other s h target honest key log
    end

let map_set_result (#n:name) (f:secret -> secret) (x:E.result (H.handle & K.state n))
  : E.result (H.handle & K.state n) =
  match x with
  | E.Win -> E.Win
  | E.Normal (t, s) -> E.Normal (t, map_state f s)

(* The DH store's [set] (as used by sodh_policy) and its renaming. *)
let dh_set (#n:name) (h:H.handle) (honest:bool) (v:secret) (s:K.state n)
  : D.dist (E.result (H.handle & K.state n)) =
  K.set false Log.Z Log.Unlimited None h honest ({K.algorithm = None; K.value = v}) s

(* [K.set] without sampling yields an abort or a point. *)
let set_shape (#n:name) (h:H.handle) (honest:bool) (v:secret) (s:K.state n) : option (E.result (H.handle & K.state n)) =
  if H.name_of h <> n || not (K.acceptable h ({K.algorithm = None; K.value = v})) then None
  else match Log.query h s.K.log with
    | Some target -> Some (E.Normal (target, s))
    | None ->
      match Log.unq Log.Z Log.Unlimited h honest v s.K.log with
      | Log.Rejected -> None
      | Log.Won -> Some E.Win
      | Log.Logged target log -> Some (E.Normal (target, K.install s h target honest v log))

let of_shape (#a:Type0) (o:option a) : D.dist a =
  match o with None -> D.Abort | Some x -> D.Return x

let dh_set_shape (#n:name) (h:H.handle) (honest:bool) (v:secret) (s:K.state n)
  : Lemma (dh_set h honest v s == of_shape (set_shape h honest v s))
  = ()

let set_shape_map (#n:name) (f:secret -> secret) (h:H.handle) (honest:bool) (r:secret) (s:K.state n)
  : Lemma (requires honest \/ agree f s.K.log.Log.entries r)
      (ensures set_shape h honest (f r) (map_state f s) ==
        (match set_shape h honest r s with None -> None | Some x -> Some (map_set_result f x)))
  = query_map f h s.K.log;
    if H.name_of h <> n || not (K.acceptable h ({K.algorithm = None; K.value = r})) then ()
    else match Log.query h s.K.log with
      | Some _ -> ()
      | None ->
        unq_map f h honest r s.K.log;
        match Log.unq Log.Z Log.Unlimited h honest r s.K.log with
        | Log.Rejected | Log.Won -> ()
        | Log.Logged target log -> install_map f s h target honest r log

(* ---------------------------------------------------------------------- *)
(* The Core state with its DH store renamed.                                *)

let fix (f:secret -> secret) (s:B.state) : B.state =
  B.replace s DH (map_state f (s.B.stores DH))

let fix_stores (f:secret -> secret) (s:B.state) (n:name)
  : Lemma ((fix f s).B.stores n == (if n = DH then map_state f (s.B.stores DH) else s.B.stores n))
  = ()

let fix_replace_dh (f:secret -> secret) (s:B.state) (next:K.state DH)
  : Lemma (fix f (B.replace s DH next) == B.replace (fix f s) DH (map_state f next))
  = B.replace_twice s DH (map_state f (s.B.stores DH)) (map_state f next);
    B.replace_twice s DH next (map_state f next)

let stores_ext (s t:B.state)
  : Lemma (requires (forall (n:name). s.B.stores n == t.B.stores n) /\
      s.B.crypto == t.B.crypto /\ s.B.exponents == t.B.exponents /\
      s.B.stores == (fun (n:name) -> s.B.stores n) /\ t.B.stores == (fun (n:name) -> t.B.stores n))
      (ensures s == t)
  = F.abstract_ext #name #(fun n -> K.state n) s.B.stores t.B.stores

let fix_eta (f:secret -> secret) (s:B.state)
  : Lemma ((fix f s).B.stores == (fun (n:name) -> (fix f s).B.stores n))
  = assert ((fix f s).B.stores == (fun (n:name) -> (fix f s).B.stores n))
      by (FStar.Tactics.norm [delta_only [`%fix; `%B.replace]]; FStar.Tactics.trefl ())

let replace_eta' (s:B.state) (m:name) (next:K.state m)
  : Lemma ((B.replace s m next).B.stores == (fun (n:name) -> (B.replace s m next).B.stores n))
  = assert ((B.replace s m next).B.stores == (fun (n:name) -> (B.replace s m next).B.stores n))
      by (FStar.Tactics.norm [delta_only [`%B.replace]]; FStar.Tactics.trefl ())

let fix_replace_other (f:secret -> secret) (s:B.state) (n:name) (next:K.state n)
  : Lemma (requires n <> DH)
      (ensures fix f (B.replace s n next) == B.replace (fix f s) n next)
  = fix_eta f (B.replace s n next);
    replace_eta' (fix f s) n next;
    stores_ext (fix f (B.replace s n next)) (B.replace (fix f s) n next)

(* Renaming by f, then overwriting the crypto table. *)
let proj (f:secret -> secret) (crypto:C.table) (s:B.state) : B.state =
  {fix f s with B.crypto = crypto}

let lift_res (#a:Type0) (f:secret -> secret) (crypto:C.table) (x:E.result (a & B.state))
  : E.result (a & B.state) = P.result (proj f crypto) x

(* Set DH under sodh_policy commutes with the renaming. *)
let set_dh_step (p:C.primitives) (h:H.handle) (honest:bool) (v:secret) (s:B.state)
  : Lemma (B.step p PG.sodh_policy (B.Set DH None h honest ({K.algorithm = None; K.value = v})) s ==
      D.map (B.lift_store s DH) (dh_set h honest v (s.B.stores DH)))
  = B.set_step p PG.sodh_policy DH None h honest ({K.algorithm = None; K.value = v}) s

let replace_crypto (s:B.state) (c:C.table) (n:name) (next:K.state n)
  : Lemma (B.replace ({s with B.crypto = c}) n next == {B.replace s n next with B.crypto = c})
  = assert (B.replace ({s with B.crypto = c}) n next == {B.replace s n next with B.crypto = c})
      by (FStar.Tactics.norm [delta_only [`%B.replace]]; FStar.Tactics.trefl ())

let lift_store_map (f:secret -> secret) (crypto:C.table) (s:B.state)
  (x:E.result (H.handle & K.state DH))
  : Lemma (B.lift_store (proj f crypto s) DH (map_set_result f x) ==
      lift_res f crypto (B.lift_store s DH x))
  = match x with
    | E.Win -> ()
    | E.Normal (t, next) ->
      fix_replace_dh f s next;
      replace_crypto (fix f s) crypto DH (map_state f next)

let set_dh_map (p:C.primitives) (f:secret -> secret) (crypto:C.table) (h:H.handle) (honest:bool)
  (r:secret) (s:B.state) (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma (requires honest \/ agree f (s.B.stores DH).K.log.Log.entries r)
      (ensures
        D.expect (B.step p PG.sodh_policy (B.Set DH None h honest ({K.algorithm = None; K.value = r})) s)
          (fun x -> test (lift_res f crypto x)) ==
        D.expect (B.step p PG.sodh_policy (B.Set DH None h honest ({K.algorithm = None; K.value = f r}))
          (proj f crypto s)) test)
  = let s' = proj f crypto s in
    set_dh_step p h honest r s;
    set_dh_step p h honest (f r) s';
    assert (s'.B.stores DH == map_state f (s.B.stores DH));
    dh_set_shape h honest r (s.B.stores DH);
    dh_set_shape h honest (f r) (s'.B.stores DH);
    set_shape_map f h honest r (s.B.stores DH);
    match set_shape h honest r (s.B.stores DH) with
    | None -> ()
    | Some x -> lift_store_map f crypto s x
