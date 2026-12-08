module TLS.DualPRFCheckReduction

(* Reduction from the plain multi-key dual-PRF game (TLS.DualPRFGames) to
   the dual-PRF game with key checks (TLS.DualPRFCheckGames).

   Two explicit reductions [r1] and [r2] (both against the plain dPRF game):

   r1 A: forwards NewKey/Eval, answers CCheck i k with false and CSame i j
         with i = j (range checks against its own key counter).
   r2 A: as r1, but answers CCheck i k by evaluating key i at a fresh point
         z = 0^(m+1) (m >= every suffix length queried so far) under
         HKDF-Extract(SHA256, salt = []) and comparing with
         p.extract SHA256 [] (k ++ z); on a match it stops and outputs true.
         The output of r2 is "a match occurred" (the bit of A is ignored).

   Hops (n = query bound of A):
     check_real(A)  ~  r1 real      up to Pr_T[Win]  (identical until a key
                                      collision at NewKey or a CCheck match,
                                      game T)
     r1 real        ~  r1 ideal     eps1             (dPRF)
     r1 ideal       =  check_ideal(A)
     Pr_T[Win]     <=  Pr[r2 real] + n * n * 2^-w   (key collisions)
     Pr[r2 real]   <=  Pr[r2 ideal] + eps2          (dPRF)
     Pr[r2 ideal]  <=  n * 2^-256                   (fresh uniform point)

   No premise on HMAC is needed: a real CCheck i k with K_i = k always
   matches, and a match on K_i <> k only makes T stop earlier. *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module X = SSProve.Context
module G = SSProve.Game
module ST = SSProve.Stopping
module QB = SSProve.QueryBound
module Hoare = SSProve.Hoare
module W = SSProve.Word
module P = SSProve.Projection
module C = TLS.Crypto
module DP = TLS.DualPRFGames
module DPC = TLS.DualPRFCheckGames
module T = TLS.DualPRFCheckTools
module PL = TLS.HybridSODHPRFLaw
module PJ = TLS.HybridSODHProjection
module CC = TLS.HybridSODHCCA

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* ---------------------------------------------------------------------- *)
(* The reductions.                                                          *)

(* (number of keys, bound on the suffix lengths used so far) *)
type local = nat & nat

let local0 : local = (0,0)

let fresh_suffix (m:nat) : secret = zeros (m+1)

let probe (p:C.primitives) (k:secret) (m:nat) : secret =
  p.C.extract SHA256 [] (L.append k (fresh_suffix m))

let upd (l:local) (x:DPC.check_request) : local =
  match x with
  | DPC.CNewKey -> (fst l + 1, snd l)
  | DPC.CEval _ _ _ suffix -> (fst l, (if L.length suffix > snd l then L.length suffix else snd l))
  | DPC.CCheck _ _ -> (fst l, snd l + 1)
  | DPC.CSame _ _ -> l

type pcode (a:Type0) = O.code DP.prf_request DP.prf_response a

let k_check (p:C.primitives) (k:secret) (l':local) (m:nat) (v:secret)
  : pcode (E.result (bool & local)) =
  if v = probe p k m then O.Ret E.Win else O.Ret (E.Normal (false, l'))

let impl (p:C.primitives) (detect:bool) (x:DPC.check_request) (l:local)
  : pcode (E.result (DPC.check_response x & local)) =
  match x as x' returns pcode (E.result (DPC.check_response x' & local)) with
  | DPC.CNewKey -> X.forward #DP.prf_request #local #DP.prf_response DP.PNewKey (upd l DPC.CNewKey)
  | DPC.CEval i a salt suffix ->
    X.forward #DP.prf_request #local #DP.prf_response (DP.PEval i a salt suffix) (upd l (DPC.CEval i a salt suffix))
  | DPC.CCheck i k ->
    if i < fst l then
      (if detect then O.Call (DP.PEval i SHA256 [] (fresh_suffix (snd l))) (k_check p k (upd l (DPC.CCheck i k)) (snd l))
       else O.Ret (E.Normal (false, upd l (DPC.CCheck i k))))
    else O.Fail
  | DPC.CSame i j ->
    if i < fst l && j < fst l then O.Ret (E.Normal (i = j, l)) else O.Fail

let silence (adversary:O.code DPC.check_request DPC.check_response bool)
  : O.code DPC.check_request DPC.check_response bool =
  O.bind adversary (fun _ -> O.Ret false)

let r1 (p:C.primitives) (adversary:O.code DPC.check_request DPC.check_response bool)
  : pcode bool =
  O.bind (X.reduce adversary (impl p false) local0) (fun o -> O.Ret (E.resolve false o))

let r2 (p:C.primitives) (adversary:O.code DPC.check_request DPC.check_response bool)
  : pcode bool =
  O.bind (X.reduce (silence adversary) (impl p true) local0) (fun o -> O.Ret (E.resolve true o))

(* ---------------------------------------------------------------------- *)
(* Handlers on (local & prf_state).                                         *)

type st = local & DP.prf_state

let att (#a #lo #ex:Type0) (l:lo) (z:E.result (a & ex)) : E.result (a & (lo & ex)) =
  match z with E.Win -> E.Win | E.Normal (v,s) -> E.Normal (v,(l,s))

let lift (p:C.primitives) (w:nat) (bit:bool) (x:DPC.check_request) (y:st)
  : D.dist (E.result (DPC.check_response x & st)) =
  D.map (att (upd (fst y) x)) (DPC.check_step p w bit x (snd y))

let hr (p:C.primitives) (w:nat) (detect bit:bool) (x:DPC.check_request) (y:st)
  : D.dist (E.result (DPC.check_response x & st)) =
  X.interpret (impl p detect) (DP.prf_step p w bit) x y

let hr_def (p:C.primitives) (w:nat) (detect bit:bool) (x:DPC.check_request) (y:st)
  : Lemma (hr p w detect bit x y == D.map X.merge (E.run (impl p detect x (fst y)) (DP.prf_step p w bit) (snd y)))
  = ()

(* A forwarded call is the lifted step. *)
let fwd_g (#q #lo #ex:Type0) (#r:q -> Type0) (req:q) (l:lo) (step:E.handler q r ex) (vs:r req & ex)
  : D.dist (E.result (E.result (r req & lo) & ex)) =
  E.run (O.Ret #q #r (E.Normal #(r req & lo) (fst vs,l))) step (snd vs)

let fwd (#q #lo #ex:Type0) (#r:q -> Type0) (req:q) (l:lo) (step:E.handler q r ex) (s:ex)
  : Lemma (D.map X.merge (E.run (X.forward #q #lo #r req l) step s) == D.map (att l) (step req s))
  = assert (E.run (X.forward #q #lo #r req l) step s == E.bind (step req s) (fwd_g req l step))
      by (FStar.Tactics.norm [delta_only [`%X.forward; `%E.run; `%fwd_g]; zeta; iota];
          FStar.Tactics.trefl ());
    D.bind_assoc (step req s) (E.finish (fwd_g req l step)) (fun z -> D.Return (X.merge z));
    D.bind_ext (step req s) (fun o -> D.bind (E.finish (fwd_g req l step) o) (fun z -> D.Return (X.merge z)))
      (fun o -> D.Return (att l o))

(* ---------------------------------------------------------------------- *)
(* Per-request forms.                                                       *)

let snoc (s:DP.prf_state) (key:secret) : DP.prf_state = {s with DP.keys = L.append s.DP.keys [key]}

let nk (s:DP.prf_state) (key:secret) : D.dist (E.result (nat & DP.prf_state)) =
  D.Return (E.Normal #(nat & DP.prf_state) (L.length s.DP.keys, snoc s key))

let nk_att (l':local) (s:DP.prf_state) (key:secret) : D.dist (E.result (nat & st)) =
  D.Return (E.Normal #(nat & st) (L.length s.DP.keys, (l', snoc s key)))

let newkey_step (p:C.primitives) (w:nat) (bit:bool) (s:DP.prf_state)
  : Lemma (DP.prf_step p w bit DP.PNewKey s == D.bind (uniform w) (nk s))
  = assert (DP.prf_step p w bit DP.PNewKey s == D.bind (uniform w) (nk s))
      by (FStar.Tactics.norm [delta_only [`%DP.prf_step; `%nk; `%snoc]; iota; zeta];
          FStar.Tactics.trefl ())

let newkey_lift (p:C.primitives) (w:nat) (bit:bool) (l':local) (s:DP.prf_state)
  : Lemma (D.map (att l') (DP.prf_step p w bit DP.PNewKey s) == D.bind (uniform w) (nk_att l' s))
  = newkey_step p w bit s;
    D.bind_assoc (uniform w) (nk s) (fun z -> D.Return (att #nat l' z));
    D.bind_ext (uniform w) (fun key -> D.bind (nk s key) (fun z -> D.Return (att #nat l' z))) (nk_att l' s)

let hr_newkey (p:C.primitives) (w:nat) (detect bit:bool) (y:st)
  : Lemma (hr p w detect bit DPC.CNewKey y ==
      D.bind (uniform w) (nk_att (upd (fst y) DPC.CNewKey) (snd y)))
  = assert (hr p w detect bit DPC.CNewKey y ==
      D.map X.merge (E.run (X.forward #DP.prf_request #local #DP.prf_response DP.PNewKey (upd (fst y) DPC.CNewKey))
        (DP.prf_step p w bit) (snd y)))
      by (FStar.Tactics.norm [delta_only [`%hr; `%impl; `%X.interpret]; iota; zeta]; FStar.Tactics.trefl ());
    fwd #DP.prf_request #local #DP.prf_state #DP.prf_response DP.PNewKey (upd (fst y) DPC.CNewKey)
      (DP.prf_step p w bit) (snd y);
    newkey_lift p w bit (upd (fst y) DPC.CNewKey) (snd y)

let lift_newkey (p:C.primitives) (w:nat) (bit:bool) (y:st)
  : Lemma (lift p w bit DPC.CNewKey y ==
      D.bind (uniform w) (nk_att (upd (fst y) DPC.CNewKey) (snd y)))
  = assert (lift p w bit DPC.CNewKey y ==
      D.map (att #nat (upd (fst y) DPC.CNewKey)) (DP.prf_step p w bit DP.PNewKey (snd y)))
      by (FStar.Tactics.norm [delta_only [`%lift; `%DPC.check_step]; iota; zeta];
          FStar.Tactics.trefl ());
    newkey_lift p w bit (upd (fst y) DPC.CNewKey) (snd y)

let hr_eval0 (p:C.primitives) (w:nat) (detect bit:bool) (i:nat) (a:hash_algorithm) (salt suffix:secret) (y:st)
  : Lemma (hr p w detect bit (DPC.CEval i a salt suffix) y ==
      D.map (att (upd (fst y) (DPC.CEval i a salt suffix))) (DP.prf_step p w bit (DP.PEval i a salt suffix) (snd y)))
  = assert (hr p w detect bit (DPC.CEval i a salt suffix) y ==
      D.map X.merge (E.run (X.forward #DP.prf_request #local #DP.prf_response (DP.PEval i a salt suffix)
        (upd (fst y) (DPC.CEval i a salt suffix))) (DP.prf_step p w bit) (snd y)))
      by (FStar.Tactics.norm [delta_only [`%hr; `%impl; `%X.interpret]; iota; zeta]; FStar.Tactics.trefl ());
    fwd #DP.prf_request #local #DP.prf_state #DP.prf_response (DP.PEval i a salt suffix)
      (upd (fst y) (DPC.CEval i a salt suffix)) (DP.prf_step p w bit) (snd y)

let hr_eval (p:C.primitives) (w:nat) (detect bit:bool) (i:nat) (a:hash_algorithm) (salt suffix:secret) (y:st)
  : Lemma (hr p w detect bit (DPC.CEval i a salt suffix) y ==
      D.map #(E.result (secret & DP.prf_state)) #(E.result (secret & st))
        (att #secret (upd (fst y) (DPC.CEval i a salt suffix))) (DP.prf_step p w bit (DP.PEval i a salt suffix) (snd y)))
  = assert (hr p w detect bit (DPC.CEval i a salt suffix) y ==
      D.map #(E.result (secret & DP.prf_state)) #(E.result (secret & st))
        (att #secret (upd (fst y) (DPC.CEval i a salt suffix))) (DP.prf_step p w bit (DP.PEval i a salt suffix) (snd y)))
      by (FStar.Tactics.apply_lemma (`hr_eval0))

let lift_eval (p:C.primitives) (w:nat) (bit:bool) (i:nat) (a:hash_algorithm) (salt suffix:secret) (y:st)
  : Lemma (lift p w bit (DPC.CEval i a salt suffix) y ==
      D.map (att (upd (fst y) (DPC.CEval i a salt suffix))) (DP.prf_step p w bit (DP.PEval i a salt suffix) (snd y)))
  = assert (lift p w bit (DPC.CEval i a salt suffix) y ==
      D.map (att #secret (upd (fst y) (DPC.CEval i a salt suffix))) (DP.prf_step p w bit (DP.PEval i a salt suffix) (snd y)))
      by (FStar.Tactics.norm [delta_only [`%lift; `%DPC.check_step]; iota; zeta];
          FStar.Tactics.trefl ())

let hr_check_plain (p:C.primitives) (w:nat) (bit:bool) (i:nat) (k:secret) (y:st)
  : Lemma (hr p w false bit (DPC.CCheck i k) y ==
      (if i < fst (fst y) then D.Return (E.Normal #(bool & st) (false, (upd (fst y) (DPC.CCheck i k), snd y)))
       else D.Abort))
  = ()

let hr_same (p:C.primitives) (w:nat) (detect bit:bool) (i j:nat) (y:st)
  : Lemma (hr p w detect bit (DPC.CSame i j) y ==
      (if i < fst (fst y) && j < fst (fst y) then D.Return (E.Normal #(bool & st) (i = j, y))
       else D.Abort))
  = ()

let lift_check (p:C.primitives) (w:nat) (i:nat) (k:secret) (y:st)
  : Lemma (lift p w false (DPC.CCheck i k) y ==
      (if i < L.length (snd y).DP.keys
       then D.Return (E.Normal #(bool & st) (L.index (snd y).DP.keys i = k, (upd (fst y) (DPC.CCheck i k), snd y)))
       else D.Abort))
  = ()

let lift_same (p:C.primitives) (w:nat) (i j:nat) (y:st)
  : Lemma (lift p w false (DPC.CSame i j) y ==
      (if i < L.length (snd y).DP.keys && j < L.length (snd y).DP.keys
       then D.Return (E.Normal #(bool & st) (L.index (snd y).DP.keys i = L.index (snd y).DP.keys j, y))
       else D.Abort))
  = ()

let check_real (p:C.primitives) (w:nat) (i:nat) (k:secret) (y:st) : D.dist (E.result (bool & st)) =
  let l = fst y in
  let s = snd y in
  if i < fst l && i < L.length s.DP.keys then
    (if probe p (L.index s.DP.keys i) (snd l) = probe p k (snd l) then D.Return E.Win
     else D.Return (E.Normal (false, (upd l (DPC.CCheck i k), s))))
  else D.Abort

let hr_check_real (p:C.primitives) (w:nat) (i:nat) (k:secret) (y:st)
  : Lemma (hr p w true false (DPC.CCheck i k) y == check_real p w i k y)
  = ()

(* ---------------------------------------------------------------------- *)
(* Game T: the real r2 game, also stopping on a key collision at NewKey.    *)

let tnew_k (y:st) (key:secret) : D.dist (E.result (nat & st)) =
  if L.mem key (snd y).DP.keys then D.Return E.Win else nk_att (upd (fst y) DPC.CNewKey) (snd y) key

let th (p:C.primitives) (w:nat) (x:DPC.check_request) (y:st)
  : D.dist (E.result (DPC.check_response x & st)) =
  match x as x' returns D.dist (E.result (DPC.check_response x' & st)) with
  | DPC.CNewKey -> D.bind (uniform w) (tnew_k y)
  | DPC.CEval i a salt suffix -> hr p w true false (DPC.CEval i a salt suffix) y
  | DPC.CCheck i k -> hr p w true false (DPC.CCheck i k) y
  | DPC.CSame i j -> hr p w true false (DPC.CSame i j) y

(* ---------------------------------------------------------------------- *)
(* Key lists.                                                               *)

let distinct (ks:list secret) : prop =
  forall (i j:nat). (i < L.length ks /\ j < L.length ks) ==> (L.index ks i == L.index ks j ==> i == j)

let inv2 (y:st) : prop = fst (fst y) == L.length (snd y).DP.keys /\ distinct (snd y).DP.keys

let rec index_snoc (ks:list secret) (k:secret) (c:nat)
  : Lemma (requires c <= L.length ks)
      (ensures L.length (L.append ks [k]) == L.length ks + 1 /\
        L.index (L.append ks [k]) c == (if c = L.length ks then k else L.index ks c))
  = FStar.List.Tot.Properties.append_length ks [k];
    match ks with
    | [] -> ()
    | _::rest -> if c = 0 then () else index_snoc rest k (c - 1)

let rec index_mem (ks:list secret) (c:nat)
  : Lemma (requires c < L.length ks) (ensures L.mem (L.index ks c) ks)
  = match ks with
    | _::rest -> if c = 0 then () else index_mem rest (c - 1)

let distinct_snoc (ks:list secret) (k:secret)
  : Lemma (requires distinct ks /\ not (L.mem k ks))
      (ensures distinct (L.append ks [k]) /\ L.length (L.append ks [k]) == L.length ks + 1)
  = FStar.List.Tot.Properties.append_length ks [k];
    let aux (i j:nat) : Lemma
      ((i < L.length (L.append ks [k]) /\ j < L.length (L.append ks [k])) ==>
        (L.index (L.append ks [k]) i == L.index (L.append ks [k]) j ==> i == j))
      = if i < L.length (L.append ks [k]) && j < L.length (L.append ks [k]) then (
          index_snoc ks k i;
          index_snoc ks k j;
          if i < L.length ks then index_mem ks i;
          if j < L.length ks then index_mem ks j
        ) in
    FStar.Classical.forall_intro_2 aux

(* ---------------------------------------------------------------------- *)
(* T preserves inv2; lift false and hr false false both stop to T.         *)

let tnew_preserves (y:st) (key:secret)
  : Lemma (requires inv2 y) (ensures D.supported (tnew_k y key) (T.post_inv #(DPC.check_response DPC.CNewKey) inv2))
  = if L.mem key (snd y).DP.keys then ()
    else distinct_snoc (snd y).DP.keys key

let real_eval (p:C.primitives) (w:nat) (i:nat) (a:hash_algorithm) (salt suffix:secret) (s:DP.prf_state)
  : Lemma (DP.prf_step p w false (DP.PEval i a salt suffix) s ==
      (if i < L.length s.DP.keys
       then D.Return (E.Normal #(secret & DP.prf_state)
         ((p.C.extract a salt (L.append (L.index s.DP.keys i) suffix) <: secret), s))
       else D.Abort))
  = ()

let th_newkey (p:C.primitives) (w:nat) (y:st)
  : Lemma (th p w DPC.CNewKey y == D.bind (uniform w) (tnew_k y))
  = assert (th p w DPC.CNewKey y == D.bind (uniform w) (tnew_k y))
      by (FStar.Tactics.norm [delta_only [`%th]; iota; zeta]; FStar.Tactics.trefl ())

let th_preserves (p:C.primitives) (w:nat) (x:DPC.check_request) (y:st)
  : Lemma (requires inv2 y) (ensures D.supported (th p w x y) (T.post_inv #(DPC.check_response x) inv2))
  = match x with
    | DPC.CNewKey ->
      FStar.Classical.forall_intro (FStar.Classical.move_requires (tnew_preserves y));
      D.supported_all (uniform w) (fun key -> D.supported (tnew_k y key) (T.post_inv #(DPC.check_response DPC.CNewKey) inv2));
      D.supported_bind (uniform w) (tnew_k y) (T.post_inv #(DPC.check_response DPC.CNewKey) inv2);
      th_newkey p w y
    | DPC.CEval i a salt suffix ->
      hr_eval p w true false i a salt suffix y;
      real_eval p w i a salt suffix (snd y)
    | DPC.CCheck i k -> hr_check_real p w i k y
    | DPC.CSame i j -> hr_same p w true false i j y

let newkey_stops (w:nat) (y:st)
  : Lemma (ST.stops (D.bind (uniform w) (nk_att (upd (fst y) DPC.CNewKey) (snd y))) (D.bind (uniform w) (tnew_k y)))
  = let aux (key:secret) : Lemma (ST.stops (nk_att (upd (fst y) DPC.CNewKey) (snd y) key) (tnew_k y key))
      = if L.mem key (snd y).DP.keys then ST.now (nk_att (upd (fst y) DPC.CNewKey) (snd y) key)
        else ST.self (nk_att (upd (fst y) DPC.CNewKey) (snd y) key) in
    FStar.Classical.forall_intro aux;
    ST.shared_bind (uniform w) (nk_att (upd (fst y) DPC.CNewKey) (snd y)) (tnew_k y)

let stops_law0 (p:C.primitives) (w:nat) (x:DPC.check_request) (y:st)
  : Lemma (requires inv2 y)
      (ensures ST.stops (lift p w false x y) (th p w x y) /\
        D.supported (th p w x y) (T.post_inv #(DPC.check_response x) inv2))
  = th_preserves p w x y;
    match x with
    | DPC.CNewKey -> lift_newkey p w false y; newkey_stops w y; th_newkey p w y
    | DPC.CEval i a salt suffix ->
      hr_eval p w true false i a salt suffix y;
      lift_eval p w false i a salt suffix y;
      ST.self (lift p w false x y)
    | DPC.CCheck i k ->
      lift_check p w i k y;
      hr_check_real p w i k y;
      if i < L.length (snd y).DP.keys &&
         probe p (L.index (snd y).DP.keys i) (snd (fst y)) = probe p k (snd (fst y))
      then ST.now (lift p w false x y)
      else ST.self (lift p w false x y)
    | DPC.CSame i j ->
      lift_same p w i j y;
      hr_same p w true false i j y;
      ST.self (lift p w false x y)

let stops_law1 (p:C.primitives) (w:nat) (x:DPC.check_request) (y:st)
  : Lemma (requires inv2 y)
      (ensures ST.stops (hr p w false false x y) (th p w x y) /\
        D.supported (th p w x y) (T.post_inv #(DPC.check_response x) inv2))
  = th_preserves p w x y;
    match x with
    | DPC.CNewKey -> hr_newkey p w false false y; newkey_stops w y; th_newkey p w y
    | DPC.CEval i a salt suffix ->
      hr_eval p w true false i a salt suffix y;
      hr_eval p w false false i a salt suffix y;
      ST.self (hr p w false false x y)
    | DPC.CCheck i k ->
      hr_check_plain p w false i k y;
      hr_check_real p w i k y;
      if i < L.length (snd y).DP.keys &&
         probe p (L.index (snd y).DP.keys i) (snd (fst y)) = probe p k (snd (fst y))
      then ST.now (hr p w false false x y)
      else ST.self (hr p w false false x y)
    | DPC.CSame i j ->
      hr_same p w false false i j y;
      hr_same p w true false i j y;
      ST.self (hr p w false false x y)

(* ---------------------------------------------------------------------- *)
(* Projection laws: check real = lift false; check ideal = hr false true.  *)

let true_inv (y:st) : prop = True

let att_snd (#a:Type0) (l':local) (z:E.result (a & DP.prf_state))
  : Lemma (P.result #a snd (att l' z) == z)
  = match z with E.Win -> () | E.Normal _ -> ()

let law0 (p:C.primitives) (w:nat) (x:DPC.check_request) (y:st)
  (big:E.result (DPC.check_response x & st) -> Tot real)
  (test:E.result (DPC.check_response x & DP.prf_state) -> Tot real)
  : Lemma (requires true_inv y /\ PJ.agrees true_inv snd big test)
      (ensures D.expect (lift p w false x y) big == D.expect (DPC.check_step p w false x (snd y)) test)
  = assert (D.expect (lift p w false x y) big ==
      D.expect (D.map (att #(DPC.check_response x) (upd (fst y) x)) (DPC.check_step p w false x (snd y))) big)
      by (FStar.Tactics.norm [delta_only [`%lift]]; FStar.Tactics.trefl ());
    D.expect_map (DPC.check_step p w false x (snd y)) (att #(DPC.check_response x) (upd (fst y) x)) big;
    let per (z:E.result (DPC.check_response x & DP.prf_state))
      : Lemma (big (att #(DPC.check_response x) (upd (fst y) x) z) == test z)
      = att_snd (upd (fst y) x) z; assert (PJ.post_inv true_inv (att #(DPC.check_response x) (upd (fst y) x) z)) in
    FStar.Classical.forall_intro per;
    D.expect_ext (DPC.check_step p w false x (snd y)) (fun z -> big (att #(DPC.check_response x) (upd (fst y) x) z)) test

let inv1 (y:st) : prop = fst (fst y) == L.length (snd y).DP.keys

let same_keys (#a:Type0) (s:DP.prf_state) (z:E.result (a & DP.prf_state)) : prop =
  match z with E.Win -> True | E.Normal (_,s') -> s'.DP.keys == s.DP.keys

let eval_keys (p:C.primitives) (w:nat) (bit:bool) (i:nat) (a:hash_algorithm) (salt suffix:secret)
  (s:DP.prf_state)
  : Lemma (D.supported (DP.prf_step p w bit (DP.PEval i a salt suffix) s) (same_keys #secret s))
  = if i < L.length s.DP.keys then (
      if bit then (
        PL.prf_eval_ideal p w i a salt suffix s;
        match DP.lookup (i,a,salt,suffix) s.DP.table with
        | Some _ -> ()
        | None ->
          D.supported_all (uniform (width a))
            (fun v -> D.supported (PL.ins_k s (i,a,salt,suffix) v) (same_keys #secret s));
          D.supported_bind (uniform (width a)) (PL.ins_k s (i,a,salt,suffix)) (same_keys #secret s))
      else real_eval p w i a salt suffix s)
    else real_eval p w i a salt suffix s

let law2_newkey (p:C.primitives) (w:nat) (y:st)
  (big:E.result (nat & st) -> Tot real)
  (test:E.result (nat & DP.prf_state) -> Tot real)
  : Lemma (requires inv1 y /\ PJ.agrees inv1 snd big test)
      (ensures D.expect (hr p w false true DPC.CNewKey y) big ==
        D.expect (DPC.check_step p w true DPC.CNewKey (snd y)) test)
  = let l' = upd (fst y) DPC.CNewKey in
    let s = snd y in
    hr_newkey p w false true y;
    DPC.check_step_plain p w true 0 SHA256 [] [] s;
    newkey_step p w true s;
    D.expect_bind (uniform w) (nk_att l' s) big;
    D.expect_bind (uniform w) (nk s) test;
    let per (key:secret) : Lemma (D.expect (nk_att l' s key) big == D.expect (nk s key) test)
      = FStar.List.Tot.Properties.append_length s.DP.keys [key];
        assert (PJ.post_inv inv1 (E.Normal #(nat & st) (L.length s.DP.keys, (l', snoc s key)))) in
    FStar.Classical.forall_intro per;
    D.expect_ext (uniform w) (fun key -> D.expect (nk_att l' s key) big) (fun key -> D.expect (nk s key) test)

let expect_att (#a:Type0) (l':local) (d:D.dist (E.result (a & DP.prf_state))) (s:DP.prf_state)
  (big:E.result (a & st) -> Tot real) (test:E.result (a & DP.prf_state) -> Tot real)
  : Lemma (requires D.supported d (same_keys #a s) /\ fst l' == L.length s.DP.keys /\ PJ.agrees inv1 snd big test)
      (ensures D.expect (D.map (att #a l') d) big == D.expect d test)
  = D.expect_map d (att #a l') big;
    let per (z:E.result (a & DP.prf_state)) : Lemma (requires same_keys s z)
      (ensures big (att #a l' z) == test z)
      = att_snd l' z;
        match z with
        | E.Win -> ()
        | E.Normal (_,s') -> assert (PJ.post_inv inv1 (att #a l' z)) in
    FStar.Classical.forall_intro (FStar.Classical.move_requires per);
    D.supported_mono d (same_keys s) (fun z -> big (att #a l' z) == test z);
    D.expect_supported_ext d (fun z -> big (att #a l' z)) test

let law2_eval (p:C.primitives) (w:nat) (i:nat) (a:hash_algorithm) (salt suffix:secret) (y:st)
  (big:E.result (secret & st) -> Tot real)
  (test:E.result (secret & DP.prf_state) -> Tot real)
  : Lemma (requires inv1 y /\ PJ.agrees inv1 snd big test)
      (ensures D.expect (hr p w false true (DPC.CEval i a salt suffix) y) big ==
        D.expect (DPC.check_step p w true (DPC.CEval i a salt suffix) (snd y)) test)
  = hr_eval p w false true i a salt suffix y;
    assert (D.map (att #(DP.prf_response (DP.PEval i a salt suffix)) (upd (fst y) (DPC.CEval i a salt suffix)))
        (DP.prf_step p w true (DP.PEval i a salt suffix) (snd y)) ==
      D.map (att #secret (upd (fst y) (DPC.CEval i a salt suffix)))
        (DP.prf_step p w true (DP.PEval i a salt suffix) (snd y)))
      by (FStar.Tactics.norm [delta_only [`%DP.prf_response]; iota]; FStar.Tactics.trefl ());
    DPC.check_step_plain p w true i a salt suffix (snd y);
    eval_keys p w true i a salt suffix (snd y);
    expect_att #secret (upd (fst y) (DPC.CEval i a salt suffix)) (DP.prf_step p w true (DP.PEval i a salt suffix) (snd y))
      (snd y) big test

let law2 (p:C.primitives) (w:nat) (x:DPC.check_request) (y:st)
  (big:E.result (DPC.check_response x & st) -> Tot real)
  (test:E.result (DPC.check_response x & DP.prf_state) -> Tot real)
  : Lemma (requires inv1 y /\ PJ.agrees inv1 snd big test)
      (ensures D.expect (hr p w false true x y) big == D.expect (DPC.check_step p w true x (snd y)) test)
  = match x with
    | DPC.CNewKey -> law2_newkey p w y big test
    | DPC.CEval i a salt suffix -> law2_eval p w i a salt suffix y big test
    | DPC.CCheck i k ->
      hr_check_plain p w true i k y;
      assert (PJ.post_inv inv1 (E.Normal #(bool & st) (false, (upd (fst y) (DPC.CCheck i k), snd y))))
    | DPC.CSame i j ->
      hr_same p w false true i j y;
      assert (PJ.post_inv inv1 (E.Normal #(bool & st) (i = j, y)))

(* ---------------------------------------------------------------------- *)
(* Game equations.                                                          *)

let y0 : st = (local0, DP.prf_initial)

let hr_eta (p:C.primitives) (w:nat) (detect bit:bool)
  : Lemma (hr p w detect bit == X.interpret (impl p detect) (DP.prf_step p w bit))
  = assert (hr p w detect bit == X.interpret (impl p detect) (DP.prf_step p w bit))
      by (FStar.Tactics.norm [delta_only [`%hr]]; FStar.Tactics.trefl ())

let ind (b:bool) : bool = b

let check_real_eq (p:C.primitives) (w:nat) (adv:O.code DPC.check_request DPC.check_response bool)
  : Lemma (D.probability (DPC.check_observe p w false adv false) (fun b -> b) ==
      T.vprob adv (lift p w false) y0 false)
  = PJ.observe adv (DPC.check_step p w false) (lift p w false) snd true_inv (law0 p w) y0 false
      (D.indicator (fun b -> b))

let check_ideal_eq (p:C.primitives) (w:nat) (adv:O.code DPC.check_request DPC.check_response bool)
  : Lemma (D.probability (DPC.check_observe p w true adv false) (fun b -> b) ==
      T.vprob adv (hr p w false true) y0 false)
  = PJ.observe adv (DPC.check_step p w true) (hr p w false true) snd inv1 (law2 p w) y0 false
      (D.indicator (fun b -> b))

let r1_eq (p:C.primitives) (w:nat) (bit:bool) (adv:O.code DPC.check_request DPC.check_response bool)
  : Lemma (D.probability (DP.prf_observe p w bit (r1 p adv) false) (fun b -> b) ==
      T.vprob adv (hr p w false bit) y0 false)
  = PL.reduce_observe adv (impl p false) (DP.prf_step p w bit) local0 DP.prf_initial false
      (D.indicator (fun b -> b));
    hr_eta p w false bit

let stops_th0 (p:C.primitives) (w:nat) (adv:O.code DPC.check_request DPC.check_response bool)
  : Lemma (ST.stops (E.run adv (lift p w false) y0) (E.run adv (th p w) y0))
  = T.stops_run adv (lift p w false) (th p w) inv2 (stops_law0 p w) y0

let stops_th1 (p:C.primitives) (w:nat) (adv:O.code DPC.check_request DPC.check_response bool)
  : Lemma (ST.stops (E.run adv (hr p w false false) y0) (E.run adv (th p w) y0))
  = T.stops_run adv (hr p w false false) (th p w) inv2 (stops_law1 p w) y0

let real_gap (p:C.primitives) (w:nat) (adv:O.code DPC.check_request DPC.check_response bool)
  : Lemma (G.gap_le (T.vprob adv (lift p w false) y0 false) (T.vprob adv (hr p w false false) y0 false)
      (T.pwin (E.run adv (th p w) y0)))
  = stops_th0 p w adv;
    stops_th1 p w adv;
    T.stops_gap adv (lift p w false) (th p w) y0;
    T.stops_gap adv (hr p w false false) (th p w) y0

(* ---------------------------------------------------------------------- *)
(* T versus the real r2 game: extra wins only on NewKey key collisions.    *)

let th_eval (p:C.primitives) (w:nat) (i:nat) (a:hash_algorithm) (salt suffix:secret) (y:st)
  : Lemma (th p w (DPC.CEval i a salt suffix) y == hr p w true false (DPC.CEval i a salt suffix) y)
  = assert (th p w (DPC.CEval i a salt suffix) y == hr p w true false (DPC.CEval i a salt suffix) y)
      by (FStar.Tactics.norm [delta_only [`%th]; iota; zeta]; FStar.Tactics.trefl ())

let th_check (p:C.primitives) (w:nat) (i:nat) (k:secret) (y:st)
  : Lemma (th p w (DPC.CCheck i k) y == hr p w true false (DPC.CCheck i k) y)
  = assert (th p w (DPC.CCheck i k) y == hr p w true false (DPC.CCheck i k) y)
      by (FStar.Tactics.norm [delta_only [`%th]; iota; zeta]; FStar.Tactics.trefl ())

let th_same (p:C.primitives) (w:nat) (i j:nat) (y:st)
  : Lemma (th p w (DPC.CSame i j) y == hr p w true false (DPC.CSame i j) y)
  = assert (th p w (DPC.CSame i j) y == hr p w true false (DPC.CSame i j) y)
      by (FStar.Tactics.norm [delta_only [`%th]; iota; zeta]; FStar.Tactics.trefl ())

let count_le (c:nat) (y:st) : prop = fst (fst y) <= c

let th_count (p:C.primitives) (w:nat) (x:DPC.check_request) (y:st)
  : Lemma (D.supported (th p w x y) (T.post_inv #(DPC.check_response x) (count_le (fst (fst y) + 1))))
  = match x with
    | DPC.CNewKey ->
      th_newkey p w y;
      D.supported_all (uniform w)
        (fun key -> D.supported (tnew_k y key) (T.post_inv #(DPC.check_response DPC.CNewKey) (count_le (fst (fst y) + 1))));
      D.supported_bind (uniform w) (tnew_k y) (T.post_inv #(DPC.check_response DPC.CNewKey) (count_le (fst (fst y) + 1)))
    | DPC.CEval i a salt suffix ->
      th_eval p w i a salt suffix y;
      hr_eval p w true false i a salt suffix y;
      real_eval p w i a salt suffix (snd y)
    | DPC.CCheck i k -> th_check p w i k y; hr_check_real p w i k y
    | DPC.CSame i j -> th_same p w i j y; hr_same p w true false i j y

let inv_f (n:nat) (b:nat) (y:st) : prop = inv2 y /\ fst (fst y) + b <= n

let th_support_f (p:C.primitives) (w:nat) (n:nat) (x:DPC.check_request) (b:nat) (y:st)
  : Lemma (requires inv_f n (b+1) y)
      (ensures D.supported (th p w x y) (T.post_inv #(DPC.check_response x) (inv_f n b)))
  = th_preserves p w x y;
    th_count p w x y;
    D.supported_conj (th p w x y) (T.post_inv #(DPC.check_response x) inv2)
      (T.post_inv #(DPC.check_response x) (count_le (fst (fst y) + 1)));
    D.supported_mono (th p w x y)
      (fun z -> T.post_inv #(DPC.check_response x) inv2 z /\ T.post_inv #(DPC.check_response x) (count_le (fst (fst y) + 1)) z)
      (T.post_inv #(DPC.check_response x) (inv_f n b))

let newkey_extra (w:nat) (y:st) (f:ST.test (nat & st))
  : Lemma (D.expect (D.bind (uniform w) (tnew_k y)) (ST.resolve f 1.0R) <=.
      D.expect (D.bind (uniform w) (nk_att (upd (fst y) DPC.CNewKey) (snd y))) (ST.resolve f 1.0R) +.
      of_int (L.length (snd y).DP.keys) *. W.point_mass w)
  = let g = ST.resolve f 1.0R in
    let l' = upd (fst y) DPC.CNewKey in
    D.expect_bind (uniform w) (tnew_k y) g;
    D.expect_bind (uniform w) (nk_att l' (snd y)) g;
    let per (key:secret) : Lemma (D.expect (tnew_k y key) g <=.
        D.expect (nk_att l' (snd y) key) g +. D.indicator (fun k -> L.mem k (snd y).DP.keys) key)
      = () in
    FStar.Classical.forall_intro per;
    D.supported_all (uniform w) (fun key -> D.expect (tnew_k y key) g <=.
        D.expect (nk_att l' (snd y) key) g +. D.indicator (fun k -> L.mem k (snd y).DP.keys) key);
    D.expect_mono (uniform w) (fun key -> D.expect (tnew_k y key) g)
      (fun key -> D.expect (nk_att l' (snd y) key) g +. D.indicator (fun k -> L.mem k (snd y).DP.keys) key);
    D.expect_add (uniform w) (fun key -> D.expect (nk_att l' (snd y) key) g)
      (D.indicator (fun k -> L.mem k (snd y).DP.keys));
    T.mem_prob w (snd y).DP.keys

let law_f (p:C.primitives) (w:nat) (n:nat) (x:DPC.check_request) (b:nat) (y:st) (f:ST.test (DPC.check_response x & st))
  : Lemma (requires inv_f n (b+1) y)
      (ensures D.expect (th p w x y) (ST.resolve f 1.0R) <=.
        D.expect (hr p w true false x y) (ST.resolve f 1.0R) +. of_int n *. W.point_mass w /\
        D.supported (th p w x y) (T.post_inv #(DPC.check_response x) (inv_f n b)))
  = th_support_f p w n x b y;
    W.point_mass_bounds w;
    match x with
    | DPC.CNewKey ->
      th_newkey p w y;
      hr_newkey p w true false y;
      newkey_extra w y f;
      FStar.Math.Lemmas.lemma_mult_le_right 1 0 0;
      assert (of_int (L.length (snd y).DP.keys) *. W.point_mass w <=. of_int n *. W.point_mass w)
    | DPC.CEval i a salt suffix -> th_eval p w i a salt suffix y
    | DPC.CCheck i k -> th_check p w i k y
    | DPC.CSame i j -> th_same p w i j y

let t_extra (p:C.primitives) (w:nat) (n:nat) (adv:O.code DPC.check_request DPC.check_response bool)
  : Lemma (requires QB.bounded adv n)
      (ensures T.pwin (E.run adv (th p w) y0) <=.
        T.pwin (E.run adv (hr p w true false) y0) +. of_int n *. (of_int n *. W.point_mass w))
  = W.point_mass_bounds w;
    T.win_extra adv (th p w) (hr p w true false) (inv_f n) (of_int n *. W.point_mass w) (law_f p w n) n y0

(* ---------------------------------------------------------------------- *)
(* The r2 games.                                                            *)

let prf_winless (p:C.primitives) (w:nat) (bit:bool) : Lemma (CC.winless (DP.prf_step p w bit)) =
  let aux (x:DP.prf_request) (s:DP.prf_state)
    : Lemma (D.supported (DP.prf_step p w bit x s) CC.normal) =
    match x with
    | DP.PNewKey -> newkey_step p w bit s; CC.bind_normal (uniform w) (nk s)
    | DP.PEval i a salt suffix ->
      if i < L.length s.DP.keys && bit then
        match DP.lookup (i,a,salt,suffix) s.DP.table with
        | Some _ -> PL.prf_eval_ideal p w i a salt suffix s
        | None ->
          PL.prf_eval_ideal p w i a salt suffix s;
          CC.bind_normal (uniform (width a)) (PL.ins_k s (i,a,salt,suffix))
      else real_eval p w i a salt suffix s in
  FStar.Classical.forall_intro_2 aux

let silence_eq (adv:O.code DPC.check_request DPC.check_response bool)
  : Lemma (silence adv == O.bind adv (fun _ -> O.Ret #DPC.check_request #DPC.check_response false))
  = assert (silence adv == O.bind adv (fun _ -> O.Ret #DPC.check_request #DPC.check_response false))
      by (FStar.Tactics.norm [delta_only [`%silence]]; FStar.Tactics.trefl ())

let r2_eq (p:C.primitives) (w:nat) (bit:bool) (adv:O.code DPC.check_request DPC.check_response bool)
  : Lemma (D.probability (DP.prf_observe p w bit (r2 p adv) false) (fun b -> b) ==
      T.pwin (E.run adv (hr p w true bit) y0))
  = prf_winless p w bit;
    CC.observe_winless (r2 p adv) (DP.prf_step p w bit) DP.prf_initial false true (D.indicator (fun b -> b));
    PL.reduce_observe (silence adv) (impl p true) (DP.prf_step p w bit) local0 DP.prf_initial true
      (D.indicator (fun b -> b));
    hr_eta p w true bit;
    silence_eq adv;
    T.silence_win adv (hr p w true bit) y0

(* ---------------------------------------------------------------------- *)
(* The ideal r2 game: a detected CCheck queries a fresh point.             *)

let rec fresh_t (m:nat) (t:list (DP.point & secret)) : Tot bool (decreases t) =
  match t with
  | [] -> true
  | ((_,_,_,sfx),_)::rest -> L.length sfx <= m && fresh_t m rest

let rec fresh_lookup (m:nat) (t:list (DP.point & secret)) (pt:DP.point)
  : Lemma (requires fresh_t m t /\ (let (_,_,_,sfx) = pt in L.length sfx > m))
      (ensures DP.lookup pt t == None) (decreases t)
  = match t with [] -> () | _::rest -> fresh_lookup m rest pt

let rec fresh_mono (m m':nat) (t:list (DP.point & secret))
  : Lemma (requires fresh_t m t /\ m <= m') (ensures fresh_t m' t) (decreases t)
  = match t with [] -> () | _::rest -> fresh_mono m m' rest

let rec zeros_length (n:nat) : Lemma (L.length (zeros n) == n) =
  if n = 0 then () else zeros_length (n-1)

let cpt (i:nat) (m:nat) : DP.point = (i, SHA256, [], fresh_suffix m)

let kc (p:C.primitives) (w:nat) (k:secret) (l':local) (m:nat) (vs:secret & DP.prf_state)
  : D.dist (E.result (E.result (bool & local) & DP.prf_state)) =
  E.run (k_check p k l' m (fst vs)) (DP.prf_step p w true) (snd vs)

let kci (p:C.primitives) (k:secret) (i:nat) (y:st) (v:secret) : D.dist (E.result (bool & st)) =
  if v = probe p k (snd (fst y)) then D.Return E.Win
  else D.Return (E.Normal (false, (upd (fst y) (DPC.CCheck i k),
    {snd y with DP.table = (cpt i (snd (fst y)), v)::(snd y).DP.table})))

let hr_check_ideal0 (p:C.primitives) (w:nat) (i:nat) (k:secret) (y:st)
  : Lemma (hr p w true true (DPC.CCheck i k) y ==
      D.map X.merge (E.run #DP.prf_request #(E.result (bool & local)) #DP.prf_state #DP.prf_response
        (if i < fst (fst y)
         then O.Call (DP.PEval i SHA256 [] (fresh_suffix (snd (fst y)))) (k_check p k (upd (fst y) (DPC.CCheck i k)) (snd (fst y)))
         else O.Fail) (DP.prf_step p w true) (snd y)))
  = assert (hr p w true true (DPC.CCheck i k) y ==
      D.map X.merge (E.run #DP.prf_request #(E.result (bool & local)) #DP.prf_state #DP.prf_response
        (if i < fst (fst y)
         then O.Call (DP.PEval i SHA256 [] (fresh_suffix (snd (fst y)))) (k_check p k (upd (fst y) (DPC.CCheck i k)) (snd (fst y)))
         else O.Fail) (DP.prf_step p w true) (snd y)))
      by (FStar.Tactics.norm [delta_only [`%hr; `%impl; `%X.interpret]; iota; zeta];
          FStar.Tactics.trefl ())

let run_call (p:C.primitives) (w:nat) (i:nat) (k:secret) (l':local) (m:nat) (s:DP.prf_state)
  : Lemma (E.run #DP.prf_request #(E.result (bool & local)) #DP.prf_state #DP.prf_response
        (O.Call (DP.PEval i SHA256 [] (fresh_suffix m)) (k_check p k l' m)) (DP.prf_step p w true) s ==
      E.bind (DP.prf_step p w true (DP.PEval i SHA256 [] (fresh_suffix m)) s) (kc p w k l' m))
  = assert (E.run #DP.prf_request #(E.result (bool & local)) #DP.prf_state #DP.prf_response
        (O.Call (DP.PEval i SHA256 [] (fresh_suffix m)) (k_check p k l' m)) (DP.prf_step p w true) s ==
      E.bind (DP.prf_step p w true (DP.PEval i SHA256 [] (fresh_suffix m)) s) (kc p w k l' m))
      by (FStar.Tactics.norm [delta_only [`%kc]]; FStar.Tactics.trefl ())

let width_sha256 () : Lemma (width SHA256 == 256) = ()

let kci_point (p:C.primitives) (w:nat) (k:secret) (i:nat) (y:st) (v:secret)
  : Lemma (D.bind (PL.ins_k (snd y) (cpt i (snd (fst y))) v)
        (fun x -> D.bind (E.finish (kc p w k (upd (fst y) (DPC.CCheck i k)) (snd (fst y))) x)
          (fun z -> D.Return (X.merge z))) == kci p k i y v)
  = ()

let hr_check_ideal (p:C.primitives) (w:nat) (i:nat) (k:secret) (y:st)
  : Lemma (requires fresh_t (snd (fst y)) (snd y).DP.table)
      (ensures hr p w true true (DPC.CCheck i k) y ==
        (if i < fst (fst y) && i < L.length (snd y).DP.keys
         then D.bind (uniform 256) (kci p k i y) else D.Abort))
  = let l = fst y in
    let s = snd y in
    let m = snd l in
    let l' = upd l (DPC.CCheck i k) in
    hr_check_ideal0 p w i k y;
    if i < fst l then (
      run_call p w i k l' m s;
      PL.prf_eval_ideal p w i SHA256 [] (fresh_suffix m) s;
      if i < L.length s.DP.keys then (
        zeros_length (m+1);
        fresh_lookup m s.DP.table (cpt i m);
        width_sha256 ();
        D.bind_assoc (D.bind (uniform 256) (PL.ins_k s (cpt i m))) (E.finish (kc p w k l' m))
          (fun z -> D.Return (X.merge z));
        D.bind_assoc (uniform 256) (PL.ins_k s (cpt i m))
          (fun x -> D.bind (E.finish (kc p w k l' m) x) (fun z -> D.Return (X.merge z)));
        FStar.Classical.forall_intro (kci_point p w k i y);
        D.bind_ext (uniform 256)
          (fun v -> D.bind (PL.ins_k s (cpt i m) v)
            (fun x -> D.bind (E.finish (kc p w k l' m) x) (fun z -> D.Return (X.merge z))))
          (kci p k i y)
      ) else ()
    ) else ()

let inv_i (b:nat) (y:st) : prop = fresh_t (snd (fst y)) (snd y).DP.table

let pwin_zero (#a:Type0) (d:D.dist (E.result a))
  : Lemma (requires D.supported d CC.normal) (ensures T.pwin d == 0.0R)
  = D.supported_mono d CC.normal (fun z -> T.win_ind z == 0.0R);
    D.expect_supported_ext d T.win_ind (fun _ -> 0.0R);
    T.zero_expect d (fun _ -> 0.0R)

let good (#a:Type0) (b:nat) (z:E.result (a & st)) : prop = CC.normal z /\ T.post_inv (inv_i b) z

let good_split (#a:Type0) (b:nat) (d:D.dist (E.result (a & st)))
  : Lemma (requires D.supported d (good b))
      (ensures T.pwin d == 0.0R /\ D.supported d (T.post_inv (inv_i b)))
  = D.supported_mono d (good b) CC.normal;
    D.supported_mono d (good b) (T.post_inv (inv_i b));
    pwin_zero d

let ev_ok (s:DP.prf_state) (pt:DP.point) (z:E.result (secret & DP.prf_state)) : prop =
  match z with
  | E.Win -> False
  | E.Normal (_,s') -> s'.DP.table == s.DP.table \/
      (Cons? s'.DP.table /\ fst (L.hd s'.DP.table) == pt /\ L.tl s'.DP.table == s.DP.table)

let eval_table (p:C.primitives) (w:nat) (i:nat) (a:hash_algorithm) (salt suffix:secret) (s:DP.prf_state)
  : Lemma (D.supported (DP.prf_step p w true (DP.PEval i a salt suffix) s) (ev_ok s (i,a,salt,suffix)))
  = PL.prf_eval_ideal p w i a salt suffix s;
    if i < L.length s.DP.keys then
      match DP.lookup (i,a,salt,suffix) s.DP.table with
      | Some _ -> ()
      | None ->
        D.supported_all (uniform (width a))
          (fun v -> D.supported (PL.ins_k s (i,a,salt,suffix) v) (ev_ok s (i,a,salt,suffix)));
        D.supported_bind (uniform (width a)) (PL.ins_k s (i,a,salt,suffix)) (ev_ok s (i,a,salt,suffix))

let law_i_eval (p:C.primitives) (w:nat) (i:nat) (a:hash_algorithm) (salt suffix:secret) (b:nat) (y:st)
  : Lemma (requires inv_i (b+1) y)
      (ensures D.supported (hr p w true true (DPC.CEval i a salt suffix) y) (good #secret b))
  = hr_eval p w true true i a salt suffix y;
    eval_table p w i a salt suffix (snd y);
    let per (z:E.result (secret & DP.prf_state))
      : Lemma (requires ev_ok (snd y) (i,a,salt,suffix) z) (ensures good #secret b (att #secret (upd (fst y) (DPC.CEval i a salt suffix)) z))
      = match z with
        | E.Normal (_,s') ->
          fresh_mono (snd (fst y)) (snd (upd (fst y) (DPC.CEval i a salt suffix))) (snd y).DP.table;
          (match s'.DP.table with
           | [] -> ()
           | _::_ -> ())
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires per);
    D.supported_mono (DP.prf_step p w true (DP.PEval i a salt suffix) (snd y)) (ev_ok (snd y) (i,a,salt,suffix))
      (fun z -> good #secret b (att #secret (upd (fst y) (DPC.CEval i a salt suffix)) z));
    D.supported_map #(E.result (secret & DP.prf_state)) #(E.result (secret & st))
      (DP.prf_step p w true (DP.PEval i a salt suffix) (snd y)) (att #secret (upd (fst y) (DPC.CEval i a salt suffix))) (good #secret b)

let law_i_newkey (p:C.primitives) (w:nat) (b:nat) (y:st)
  : Lemma (requires inv_i (b+1) y)
      (ensures D.supported (hr p w true true DPC.CNewKey y) (good #nat b))
  = hr_newkey p w true true y;
    D.supported_all (uniform w)
      (fun key -> D.supported (nk_att (upd (fst y) DPC.CNewKey) (snd y) key) (good #nat b));
    D.supported_bind (uniform w) (nk_att (upd (fst y) DPC.CNewKey) (snd y)) (good #nat b)

let kci_good (p:C.primitives) (k:secret) (i:nat) (b:nat) (y:st) (v:secret)
  : Lemma (requires inv_i (b+1) y) (ensures D.supported (kci p k i y v) (T.post_inv #bool (inv_i b)))
  = zeros_length (snd (fst y) + 1);
    fresh_mono (snd (fst y)) (snd (fst y) + 1) (snd y).DP.table

let kci_win (p:C.primitives) (k:secret) (i:nat) (y:st) (v:secret)
  : Lemma (T.pwin (kci p k i y v) == D.indicator (fun v -> v = probe p k (snd (fst y))) v)
  = ()

let law_i_check (p:C.primitives) (w:nat) (i:nat) (k:secret) (b:nat) (y:st)
  : Lemma (requires inv_i (b+1) y)
      (ensures T.pwin (hr p w true true (DPC.CCheck i k) y) <=. W.point_mass 256 /\
        D.supported (hr p w true true (DPC.CCheck i k) y) (T.post_inv #bool (inv_i b)))
  = hr_check_ideal p w i k y;
    W.point_mass_bounds 256;
    if i < fst (fst y) && i < L.length (snd y).DP.keys then (
      FStar.Classical.forall_intro (FStar.Classical.move_requires (kci_good p k i b y));
      D.supported_all (uniform 256) (fun v -> D.supported (kci p k i y v) (T.post_inv #bool (inv_i b)));
      D.supported_bind (uniform 256) (kci p k i y) (T.post_inv #bool (inv_i b));
      D.expect_bind (uniform 256) (kci p k i y) T.win_ind;
      FStar.Classical.forall_intro (kci_win p k i y);
      D.expect_ext (uniform 256) (fun v -> D.expect (kci p k i y v) T.win_ind)
        (D.indicator (fun v -> v = probe p k (snd (fst y))));
      T.point_prob 256 (probe p k (snd (fst y)))
    ) else ()

let law_i (p:C.primitives) (w:nat) (x:DPC.check_request) (b:nat) (y:st)
  : Lemma (requires inv_i (b+1) y)
      (ensures T.pwin (hr p w true true x y) <=. W.point_mass 256 /\
        D.supported (hr p w true true x y) (T.post_inv #(DPC.check_response x) (inv_i b)))
  = W.point_mass_bounds 256;
    match x with
    | DPC.CNewKey -> law_i_newkey p w b y; good_split #nat b (hr p w true true DPC.CNewKey y)
    | DPC.CEval i a salt suffix ->
      law_i_eval p w i a salt suffix b y;
      good_split #(DPC.check_response (DPC.CEval i a salt suffix)) b (hr p w true true (DPC.CEval i a salt suffix) y)
    | DPC.CCheck i k -> law_i_check p w i k b y
    | DPC.CSame i j -> hr_same p w true true i j y

let ideal_win (p:C.primitives) (w:nat) (n:nat) (adv:O.code DPC.check_request DPC.check_response bool)
  : Lemma (requires QB.bounded adv n)
      (ensures T.pwin (E.run adv (hr p w true true) y0) <=. of_int n *. W.point_mass 256)
  = W.point_mass_bounds 256;
    T.win_bound adv (hr p w true true) inv_i (W.point_mass 256) (law_i p w) n y0

(* ---------------------------------------------------------------------- *)
(* Main theorem.                                                            *)

let check_bound (w n:nat) (eps1 eps2:real) : real =
  eps1 +. eps2 +. of_int n *. (of_int n *. W.point_mass w) +. of_int n *. W.point_mass 256

let check_from_plain (p:C.primitives) (w:nat) (n:nat)
  (adv:O.code DPC.check_request DPC.check_response bool) (eps1 eps2:real)
  : Lemma (requires QB.bounded adv n /\
        DP.dual_prf_secure p w (r1 p adv) eps1 /\
        DP.dual_prf_secure p w (r2 p adv) eps2)
      (ensures DPC.dual_prf_check_secure p w adv (check_bound w n eps1 eps2))
  = check_real_eq p w adv;
    check_ideal_eq p w adv;
    r1_eq p w false adv;
    r1_eq p w true adv;
    real_gap p w adv;
    t_extra p w n adv;
    r2_eq p w false adv;
    r2_eq p w true adv;
    ideal_win p w n adv;
    T.pwin_bounds (E.run adv (th p w) y0)

(* The same bound with explicit powers of two. *)
let point_mass_inv (w:nat) : Lemma (W.point_mass w == 1.0R /. of_int (pow2 w))
  = T.point_mass_pow w

let check_bound_pow (w n:nat) (eps1 eps2:real)
  : Lemma (check_bound w n eps1 eps2 ==
      eps1 +. eps2 +. of_int (n * n) /. of_int (pow2 w) +. of_int n /. of_int (pow2 256))
  = point_mass_inv w;
    point_mass_inv 256
