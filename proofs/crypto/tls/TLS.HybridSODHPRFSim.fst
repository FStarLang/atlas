module TLS.HybridSODHPRFSim

(* The dual-PRF reduction of the hybrid SODH proof: a simulator S2 for the
   game G1_b = (S1_b against the ideal CCA game) that uses the dual-PRF
   check game of TLS.DualPRFCheckGames instead of the uniform challenge
   keys.

   - S2 runs the CCA game itself (key generation, encapsulation coins,
     decapsulation), except that the uniform challenge key of a responder is
     a dual-PRF key [c] obtained by [CNewKey].
   - Its Core state stores, in the DH store, *representations* (see
     TLS.HybridSODHRep) of the DH values: [Sym c X] stands for K_c ++ X.
   - A dishonest DH value is canonicalized with check queries before it is
     stored, so that the DH store's aliasing (pattern Z, mapping Unlimited)
     on representations agrees with the aliasing on values.
   - ExtractHS on a [Sym c X] value queries [CEval c a salt X].
   - [abort] adds the initiator-collision abort used by the guess hop. *)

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
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module KG = TLS.KEMGames
module DP = TLS.DualPRFGames
module DPC = TLS.DualPRFCheckGames
module R = TLS.HybridSODHRecord
module HC = TLS.HybridSODHCorrectness
module S = TLS.HybridSODHSim
module Rep = TLS.HybridSODHRep

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type pexp =
  | PPlain : e:nat -> pexp
  | PInit : i:nat -> ek:nat -> cs:nat -> pexp
  | PResp : i:nat -> j:nat -> ct:nat -> c:nat -> cs:nat -> pexp

type ptable = list (nat & pexp)

noeq type plocal = {
  lst:B.state;
  ltable:ptable;
  users:KG.cca_state;
  raw:list C.input
}

let enc_conc (w:secret) : secret = Rep.encode (Rep.Conc w)

let plocal_initial : plocal =
  {lst=Rep.fix enc_conc B.initial; ltable=[]; users=[]; raw=[]}

let rec plookup (x:nat) (t:ptable) : option pexp =
  match t with
  | [] -> None
  | (y,ke)::rest -> if y = x then Some ke else plookup x rest

let rec pfind (i ct:nat) (t:ptable) : option nat =
  match t with
  | [] -> None
  | (_,PResp i' _ ct' c _)::rest -> if i' = i && ct' = ct then Some c else pfind i ct rest
  | _::rest -> pfind i ct rest

type check_code (a:Type0) = O.code DPC.check_request DPC.check_response a

(* ---------------------------------------------------------------------- *)
(* Local Core code.                                                         *)

let plift (#a:Type0) (l:plocal) (raw:list C.input) (x:E.result (a & B.state)) : E.result (a & plocal) =
  match x with
  | E.Win -> E.Win
  | E.Normal (v,st) -> E.Normal (v,{l with lst=st; raw=raw})

let plocal_run (#a:Type0) (p:C.primitives) (code:O.code B.request B.response a) (l:plocal)
  (raw:list C.input) : check_code (E.result (a & plocal)) =
  O.sample (D.map (plift l raw) (E.run code (HC.core_step p) l.lst))

(* ---------------------------------------------------------------------- *)
(* Generate.                                                                *)

let new_user (seed:nat) : KG.user = {KG.seed=seed; KG.challenges=[]}

let pcand (h:R.hybrid) (s:nat) : nat =
  if h.R.codec.R.role s = R.Resp then h.R.codec.R.resp_init s else s

let rec bad (h:R.hybrid) (x:nat) (t:ptable) : bool =
  match t with
  | [] -> false
  | (s,_)::rest -> pcand h s = x || bad h x rest

let pinit_share (h:R.hybrid) (seed cs:nat) : nat =
  h.R.codec.R.init_share (h.R.kem.KG.encapsulation_key seed) (h.R.classical.R.cpublic cs)

let pinit_out (h:R.hybrid) (l:plocal) (seed cs:nat) : plocal =
  {l with ltable=(pinit_share h seed cs,
      PInit (L.length l.users) (h.R.kem.KG.encapsulation_key seed) cs)::l.ltable;
    users=L.append l.users [new_user seed]}

let pinit_cs (h:R.hybrid) (abort:bool) (l:plocal) (seed cs:nat) : check_code (E.result (nat & plocal)) =
  let x = pinit_share h seed cs in
  if abort && bad h x l.ltable then O.Fail
  else O.Ret (E.Normal (x,pinit_out h l seed cs))

let pinit_seed (h:R.hybrid) (abort:bool) (l:plocal) (seed:nat) : check_code (E.result (nat & plocal)) =
  O.bind (O.sample h.R.classical.R.csample) (pinit_cs h abort l seed)

let phonest_target (h:R.hybrid) (g:nat) (t:ptable) : option nat =
  if R.responder_group h.R.codec g then
    match plookup (HC.target h g) t with
    | Some (PInit i _ _) -> Some i
    | _ -> None
  else None

let pct (h:R.hybrid) (u:KG.user) (coins:nat) : nat =
  fst (h.R.kem.KG.encaps (h.R.kem.KG.encapsulation_key u.KG.seed) coins)

let presp_out (h:R.hybrid) (g:nat) (l:plocal) (i:nat) (u:KG.user) (coins c cs:nat) : plocal =
  let ct = pct h u coins in
  {l with ltable=(h.R.codec.R.resp_share (HC.target h g) ct (h.R.classical.R.cpublic cs),
      PResp i (L.length u.KG.challenges) ct c cs)::l.ltable;
    users=KG.add_challenge l.users i u {KG.cct=ct; KG.ccoins=coins}}

let presp_y (h:R.hybrid) (g:nat) (u:KG.user) (coins cs:nat) : nat =
  h.R.codec.R.resp_share (HC.target h g) (pct h u coins) (h.R.classical.R.cpublic cs)

let presp_cs (h:R.hybrid) (g:nat) (l:plocal) (i:nat) (u:KG.user) (coins c cs:nat)
  : check_code (E.result (nat & plocal)) =
  O.Ret (E.Normal (presp_y h g u coins cs,presp_out h g l i u coins c cs))

let presp_c (h:R.hybrid) (g:nat) (l:plocal) (i:nat) (u:KG.user) (coins c:nat)
  : check_code (E.result (nat & plocal)) =
  O.bind (O.sample h.R.classical.R.csample) (presp_cs h g l i u coins c)

let presp_coins (h:R.hybrid) (g:nat) (l:plocal) (i:nat) (u:KG.user) (coins:nat)
  : check_code (E.result (nat & plocal)) =
  O.Call DPC.CNewKey (presp_c h g l i u coins)

let pplain_step (h:R.hybrid) (g:nat) (l:plocal) (e:nat) : check_code (E.result (nat & plocal)) =
  let y = (R.record h).Core.public_share g e in
  if (R.record h).Core.origin y <> g then O.Fail
  else O.Ret (E.Normal (y,{l with ltable=(y,PPlain e)::l.ltable}))

let pgenerate (h:R.hybrid) (abort:bool) (g:nat) (l:plocal) : check_code (E.result (nat & plocal)) =
  if g = h.R.codec.R.init_group then
    O.bind (O.sample h.R.kem.KG.keygen) (pinit_seed h abort l)
  else match phonest_target h g l.ltable with
    | Some i ->
      (match KG.get l.users i with
       | Some u -> O.bind (O.sample h.R.kem.KG.coins) (presp_coins h g l i u)
       | None -> O.Fail)
    | None -> O.bind (O.sample ((R.record h).Core.sample_exponent g)) (pplain_step h g l)

(* ---------------------------------------------------------------------- *)
(* Combine.                                                                 *)

(* The representation of the DH value of (exponent ke, peer y). *)
let pvalue (h:R.hybrid) (ke:pexp) (y:nat) (l:plocal) : option Rep.symval =
  let c = h.R.codec in
  match ke with
  | PPlain e -> Some (Rep.Conc (R.shared h e y))
  | PInit i _ cs ->
    if c.R.role y = R.Resp then
      let xv = h.R.classical.R.cshared cs (c.R.resp_cpub y) in
      let ct = c.R.resp_ct y in
      match pfind i ct l.ltable with
      | Some k -> Some (Rep.Sym k xv)
      | None ->
        (match KG.get l.users i with
         | Some u ->
           if KG.refused_ct ct u.KG.challenges then None
           else Some (Rep.Conc (R.combine_secret (h.R.kem.KG.decaps u.KG.seed ct) xv))
         | None -> None)
    else Some (Rep.Conc (h.R.mixed cs y))
  | PResp _ _ _ k cs ->
    if c.R.role y = R.Init
    then Some (Rep.Sym k (h.R.classical.R.cshared cs (c.R.init_cpub y)))
    else Some (Rep.Conc (h.R.mixed cs y))

(* Equality of the values of two representations, through check queries. *)
let sym_conc (kw c:nat) (x w:secret) : check_code bool =
  if L.length w >= kw && snd (L.splitAt kw w) = x
  then O.invoke #DPC.check_request #DPC.check_response (DPC.CCheck c (fst (L.splitAt kw w)))
  else O.Ret false

let eq_test (kw:nat) (a b:secret) : check_code bool =
  match Rep.decode a, Rep.decode b with
  | Rep.Conc w, Rep.Conc w' -> O.Ret (w = w')
  | Rep.Sym c x, Rep.Conc w -> sym_conc kw c x w
  | Rep.Conc w, Rep.Sym c x -> sym_conc kw c x w
  | Rep.Sym c x, Rep.Sym d y ->
    if x = y then O.invoke #DPC.check_request #DPC.check_response (DPC.CSame c d) else O.Ret false

let rec canon (kw:nat) (entries:list (Log.entry DH)) (r:secret) : Tot (check_code secret) (decreases %[entries; 0]) =
  match entries with
  | [] -> O.Ret r
  | e::rest ->
    if Rep.eligible e
    then O.bind (eq_test kw e.Log.value r) (canon_k kw e rest r)
    else canon kw rest r
and canon_k (kw:nat) (e:Log.entry DH) (rest:list (Log.entry DH)) (r:secret) (b:bool)
  : Tot (check_code secret) (decreases %[rest; 1]) =
  if b then O.Ret e.Log.value else canon kw rest r

let dh_entries (s:B.state) : list (Log.entry DH) = (s.B.stores DH).K.log.Log.entries

let set_rep (x y:nat) (honest:bool) (r:secret) : O.code B.request B.response H.handle =
  O.invoke #B.request #B.response
    (B.Set DH None (H.dh_handle x y) honest {K.algorithm=None; K.value=r})

let pset (p:C.primitives) (x y:nat) (honest:bool) (l:plocal) (r:secret)
  : check_code (E.result (H.handle & plocal)) =
  plocal_run p (set_rep x y honest r) l l.raw

let pcombine (p:C.primitives) (h:R.hybrid) (x y:nat) (l:plocal)
  : check_code (E.result (H.handle & plocal)) =
  if R.group h x <> R.group h y then O.Fail
  else match plookup x l.ltable with
    | None -> O.Fail
    | Some ke ->
      match pvalue h ke y l with
      | None -> O.Fail
      | Some v ->
        let honest = Some? (plookup y l.ltable) && R.trusted h x y in
        if honest then pset p x y true l (Rep.encode v)
        else O.bind (canon h.R.kem.KG.key_width (dh_entries l.lst) (Rep.encode v)) (pset p x y false l)

(* ---------------------------------------------------------------------- *)
(* ExtractHS.                                                               *)

let pkey (p:C.primitives) (bit:bool) (a:hash_algorithm) (salt:secret) (stored2:K.tagged & bool)
  : check_code secret =
  if bit && snd stored2 then O.sample (uniform (width a))
  else match Rep.decode (fst stored2).K.value with
    | Rep.Conc w -> O.Ret (p.C.extract a salt w <: secret)
    | Rep.Sym c x -> O.invoke #DPC.check_request #DPC.check_response (DPC.CEval c a salt x)

let pset_hs (p:C.primitives) (hd:H.handle) (a:hash_algorithm) (honest:bool) (l:plocal)
  (raw:list C.input) (key:secret) : check_code (E.result (H.handle & plocal)) =
  plocal_run p (O.invoke #B.request #B.response
    (B.Set HS (Some (H.level hd)) hd honest {K.algorithm=Some a; K.value=key})) l raw

let pextract_2 (p:C.primitives) (bit:bool) (hd:H.handle) (a:hash_algorithm) (l:plocal)
  (stored1 stored2:K.tagged & bool) : check_code (E.result (H.handle & plocal)) =
  let salt = (fst stored1).K.value in
  let raw = C.ExtractInput a salt (fst stored2).K.value :: l.raw in
  O.bind (pkey p bit a salt stored2) (pset_hs p hd a (snd stored1 || snd stored2) l raw)

let pextract_1 (p:C.primitives) (bit:bool) (hd right:H.handle) (a:hash_algorithm) (l:plocal)
  (stored1:K.tagged & bool) : check_code (E.result (H.handle & plocal)) =
  O.bind (O.sample (K.get right (l.lst.B.stores (H.name_of right)))) (pextract_2 p bit hd a l stored1)

let pextract (p:C.primitives) (bit:bool) (ml:nat) (left right:H.handle) (l:plocal)
  : check_code (E.result (H.handle & plocal)) =
  let hd = H.Extract HS left right in
  if not (H.valid hd) || H.level hd > ml then O.Fail
  else match H.algorithm hd with
    | None -> O.Fail
    | Some a ->
      O.bind (O.sample (K.get left (l.lst.B.stores (H.name_of left)))) (pextract_1 p bit hd right a l)

(* ---------------------------------------------------------------------- *)
(* The simulator.                                                           *)

let psim (p:C.primitives) (h:R.hybrid) (ml:nat) (bit abort:bool)
  (q:PG.sodh_request) (l:plocal) : check_code (E.result (PG.sodh_response q & plocal)) =
  match q as q' returns check_code (E.result (PG.sodh_response q' & plocal)) with
  | PG.GenerateDH g -> pgenerate h abort g l
  | PG.CombineDH x y -> pcombine p h x y l
  | PG.ExtractHS left right -> pextract p bit ml left right l
  | PG.RegisterSalt _ _ _ | PG.ReadHS _ ->
    plocal_run p (PG.sodh_implementation (R.record h) ml bit q) l l.raw

(* ---------------------------------------------------------------------- *)
(* Projection onto S1's state (local, CCA state).                           *)

let resolve (keys:list secret) (ke:pexp) : S.kexp =
  match ke with
  | PPlain e -> S.KPlain e
  | PInit i ek cs -> S.KInit i ek cs
  | PResp i j ct c cs -> S.KResp i j ct (Rep.key_of keys c) cs

let resolve_entry (keys:list secret) (xe:nat & pexp) : nat & S.kexp =
  (fst xe,resolve keys (snd xe))

let rho_input (keys:list secret) (x:C.input) : C.input =
  match x with
  | C.ExtractInput a salt v -> C.ExtractInput a salt (Rep.rho keys v)
  | _ -> x

let rec ctable (p:C.primitives) (keys:list secret) (raw:list C.input) : C.table =
  match raw with
  | [] -> []
  | x::rest ->
    let y = rho_input keys x in
    C.record y (C.evaluate p y) (ctable p keys rest)

let project (p:C.primitives) (y:plocal & DP.prf_state) : S.local & KG.cca_state =
  let l = fst y in
  let keys = (snd y).DP.keys in
  ({S.lst=Rep.proj (Rep.rho keys) (ctable p keys l.raw) l.lst;
    S.ltable=L.map (resolve_entry keys) l.ltable}, l.users)
