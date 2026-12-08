module TLS.HybridSODHGuess

(* The guess hop of the hybrid SODH proof: under the ideal dual-PRF check
   game, the S2 reduction without the initiator-collision abort and the one
   with it differ by at most n * (n * guess), where [guess] bounds the
   probability that key generation outputs any fixed encapsulation key
   ([ek_min_entropy]).

   The abort fires when a newly generated initiator share x equals the
   candidate initiator (the share itself, or the initiator a responder
   share targets) of an existing table entry.  By the codec law
   init_ek (init_share ek cpub) = ek, this needs the fresh ek to equal a
   fixed value, so a call with table size t loses at most t * guess.  Every
   call grows the table by at most one entry; the potential argument of
   TLS.HybridSODHPotential with phi = |table| * guess then gives the bound. *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module G = SSProve.Game
module X = SSProve.Context
module QB = SSProve.QueryBound
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module PG = TLS.PrimitiveGames
module HC = TLS.HybridSODHCorrectness
module Rep = TLS.HybridSODHRep
module Core = TLS.Core
module KG = TLS.KEMGames
module DP = TLS.DualPRFGames
module DPC = TLS.DualPRFCheckGames
module R = TLS.HybridSODHRecord
module Dom = TLS.HybridSODHDomination
module Pot = TLS.HybridSODHPotential
module CC = TLS.HybridSODHCCA
module PL = TLS.HybridSODHPRFLaw
open TLS.HybridSODHPRFSim

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* Min-entropy of the encapsulation key: no fixed value is hit with
   probability more than [guess]. *)
let ek_min_entropy (k:KG.kem) (guess:real) : prop =
  0.0R <=. guess /\
  (forall (v:nat). D.probability k.KG.keygen (fun seed -> k.KG.encapsulation_key seed = v) <=. guess)

(* ---------------------------------------------------------------------- *)
(* Return predicates of code, independent of the handler.                   *)

let rec rets (#q #a:Type0) (#r:q -> Type0) (c:O.code q r a) (pp:a -> prop) : Tot prop (decreases c) =
  match c with
  | O.Ret v -> pp v
  | O.Fail -> True
  | O.Flip cl cr | O.Choose _ cl cr -> rets cl pp /\ rets cr pp
  | O.Call x k -> forall (y:r x). rets (k y) pp

let out_ok (#a #s:Type0) (pp:a -> prop) (z:E.result (a & s)) : prop =
  match z with E.Win -> True | E.Normal vs -> pp (fst vs)

let rec rets_run (#q #a #s:Type0) (#r:q -> Type0)
  (c:O.code q r a) (pp:a -> prop) (step:E.handler q r s) (st:s)
  : Lemma (requires rets c pp) (ensures D.supported (E.run c step st) (out_ok pp)) (decreases c)
  = match c with
    | O.Ret _ | O.Fail -> ()
    | O.Flip cl cr | O.Choose _ cl cr -> rets_run cl pp step st; rets_run cr pp step st
    | O.Call x k ->
      let next = fun (vs:r x & s) -> E.run (k (fst vs)) step (snd vs) in
      assert (E.run (O.Call x k) step st ==
        D.bind (step x st) (E.finish (fun vs -> E.run (k (fst vs)) step (snd vs))))
        by (FStar.Tactics.trefl ());
      let per (z:E.result (r x & s)) : Lemma (D.supported (E.finish next z) (out_ok pp))
        = match z with
          | E.Win -> ()
          | E.Normal (v,st') -> rets_run (k v) pp step st' in
      FStar.Classical.forall_intro per;
      D.supported_all (step x st) (fun z -> D.supported (E.finish next z) (out_ok pp));
      D.supported_bind (step x st) (E.finish next) (out_ok pp)

let rec rets_sample (#q #a:Type0) (#r:q -> Type0) (d:D.dist a) (pp:a -> prop)
  : Lemma (requires D.supported d pp) (ensures rets #q #a #r (O.sample d) pp) (decreases d)
  = match d with
    | D.Return _ | D.Abort -> ()
    | D.Choice dl dr | D.Weighted _ dl dr -> rets_sample #q #a #r dl pp; rets_sample #q #a #r dr pp

let rec rets_bind (#q #a #b:Type0) (#r:q -> Type0) (c:O.code q r a) (k:a -> O.code q r b) (pp:b -> prop)
  : Lemma (requires forall v. rets (k v) pp) (ensures rets (O.bind c k) pp) (decreases c)
  = match c with
    | O.Ret _ | O.Fail -> ()
    | O.Flip cl cr | O.Choose _ cl cr -> rets_bind cl k pp; rets_bind cr k pp
    | O.Call x cont ->
      let aux (y:r x) : Lemma (rets (O.bind (cont y) k) pp) = rets_bind (cont y) k pp in
      FStar.Classical.forall_intro aux;
      assert (O.bind (O.Call x cont) k == O.Call x (fun y -> O.bind (cont y) k))
        by (FStar.Tactics.trefl ())

(* ---------------------------------------------------------------------- *)
(* Every S2 call adds at most one table entry.                              *)

let grows1 (#a:Type0) (t:ptable) (z:E.result (a & plocal)) : prop =
  match z with E.Win -> True | E.Normal vs -> L.length (snd vs).ltable <= L.length t + 1

let run_grows (#a:Type0) (p:C.primitives) (code:O.code B.request B.response a) (l:plocal)
  (raw:list C.input)
  : Lemma (rets (plocal_run p code l raw) (grows1 l.ltable))
  = let d = E.run code (HC.core_step p) l.lst in
    D.supported_all d (fun x -> grows1 l.ltable (plift l raw x));
    D.supported_map d (plift l raw) (grows1 l.ltable);
    rets_sample #DPC.check_request #_ #DPC.check_response (D.map (plift l raw) d) (grows1 l.ltable)

let rets_all (#q #a #b:Type0) (#r:q -> Type0) (d:D.dist a) (k:a -> O.code q r b) (pp:b -> prop)
  : Lemma (requires forall v. rets (k v) pp) (ensures rets (O.bind (O.sample d) k) pp)
  = rets_bind (O.sample d) k pp

let init_grows (h:R.hybrid) (abort:bool) (l:plocal) (seed:nat)
  : Lemma (rets (pinit_seed h abort l seed) (grows1 l.ltable))
  = rets_all h.R.classical.R.csample (pinit_cs h abort l seed) (grows1 l.ltable)

let resp_grows (h:R.hybrid) (g:nat) (l:plocal) (i:nat) (u:KG.user) (coins:nat)
  : Lemma (rets (presp_coins h g l i u coins) (grows1 l.ltable))
  = let aux (c:nat) : Lemma (rets (presp_c h g l i u coins c) (grows1 l.ltable)) =
      rets_all h.R.classical.R.csample (presp_cs h g l i u coins c) (grows1 l.ltable) in
    FStar.Classical.forall_intro aux

let generate_grows (h:R.hybrid) (abort:bool) (g:nat) (l:plocal)
  : Lemma (rets (pgenerate h abort g l) (grows1 l.ltable))
  = if g = h.R.codec.R.init_group then begin
      FStar.Classical.forall_intro (init_grows h abort l);
      rets_all h.R.kem.KG.keygen (pinit_seed h abort l) (grows1 l.ltable)
    end
    else match phonest_target h g l.ltable with
    | Some i ->
      (match KG.get l.users i with
       | Some u ->
         FStar.Classical.forall_intro (resp_grows h g l i u);
         rets_all h.R.kem.KG.coins (presp_coins h g l i u) (grows1 l.ltable)
       | None -> ())
    | None -> rets_all ((R.record h).Core.sample_exponent g) (pplain_step h g l) (grows1 l.ltable)

let combine_grows (p:C.primitives) (h:R.hybrid) (x y:nat) (l:plocal)
  : Lemma (rets (pcombine p h x y l) (grows1 l.ltable))
  = if R.group h x <> R.group h y then ()
    else match plookup x l.ltable with
    | None -> ()
    | Some ke ->
      match pvalue h ke y l with
      | None -> ()
      | Some v ->
        let honest = Some? (plookup y l.ltable) && R.trusted h x y in
        if honest then run_grows p (set_rep x y true (Rep.encode v)) l l.raw
        else begin
          let aux (r:secret) : Lemma (rets (pset p x y false l r) (grows1 l.ltable)) =
            run_grows p (set_rep x y false r) l l.raw in
          FStar.Classical.forall_intro aux;
          rets_bind (canon h.R.kem.KG.key_width (dh_entries l.lst) (Rep.encode v)) (pset p x y false l)
            (grows1 l.ltable)
        end

let extract2_grows (p:C.primitives) (bit:bool) (hd:H.handle) (a:hash_algorithm) (l:plocal)
  (stored1 stored2:K.tagged & bool)
  : Lemma (rets (pextract_2 p bit hd a l stored1 stored2) (grows1 l.ltable))
  = let salt = (fst stored1).K.value in
    let raw = C.ExtractInput a salt (fst stored2).K.value :: l.raw in
    let aux (key:secret)
      : Lemma (rets (pset_hs p hd a (snd stored1 || snd stored2) l raw key) (grows1 l.ltable)) =
      run_grows p (O.invoke #B.request #B.response
        (B.Set HS (Some (H.level hd)) hd (snd stored1 || snd stored2) {K.algorithm=Some a; K.value=key})) l raw in
    FStar.Classical.forall_intro aux;
    rets_bind (pkey p bit a salt stored2) (pset_hs p hd a (snd stored1 || snd stored2) l raw)
      (grows1 l.ltable)

let extract_grows (p:C.primitives) (bit:bool) (ml:nat) (left right:H.handle) (l:plocal)
  : Lemma (rets (pextract p bit ml left right l) (grows1 l.ltable))
  = let hd = H.Extract HS left right in
    if not (H.valid hd) || H.level hd > ml then ()
    else match H.algorithm hd with
    | None -> ()
    | Some a ->
      let aux1 (stored1:K.tagged & bool)
        : Lemma (rets (pextract_1 p bit hd right a l stored1) (grows1 l.ltable)) =
        FStar.Classical.forall_intro (extract2_grows p bit hd a l stored1);
        rets_all (K.get right (l.lst.B.stores (H.name_of right))) (pextract_2 p bit hd a l stored1)
          (grows1 l.ltable) in
      FStar.Classical.forall_intro aux1;
      rets_all (K.get left (l.lst.B.stores (H.name_of left))) (pextract_1 p bit hd right a l)
        (grows1 l.ltable)

let psim_grows (p:C.primitives) (h:R.hybrid) (ml:nat) (bit abort:bool) (q:PG.sodh_request) (l:plocal)
  : Lemma (rets (psim p h ml bit abort q l) (grows1 l.ltable))
  = match q with
    | PG.GenerateDH g -> generate_grows h abort g l
    | PG.CombineDH x y -> combine_grows p h x y l
    | PG.ExtractHS left right -> extract_grows p bit ml left right l
    | PG.RegisterSalt _ _ _ | PG.ReadHS _ ->
      run_grows p (PG.sodh_implementation (R.record h) ml bit q) l l.raw

(* ---------------------------------------------------------------------- *)
(* The lifted handlers and the potential.                                   *)

let gstep (p:C.primitives) (h:R.hybrid) (ml:nat) (bit abort:bool)
  : E.handler PG.sodh_request PG.sodh_response (plocal & DP.prf_state) =
  X.interpret (psim p h ml bit abort) (DPC.check_step p h.R.kem.KG.key_width true)

let phi (guess:real) (st:(plocal & DP.prf_state)) : real = of_int (L.length (fst st).ltable) *. guess

let scale_mono (a b:int) (g:real)
  : Lemma (requires a <= b /\ 0.0R <=. g) (ensures of_int a *. g <=. of_int b *. g)
  = Pot.prod_nonneg (of_int b -. of_int a) g;
    assert ((of_int b *. g) -. (of_int a *. g) == (of_int b -. of_int a) *. g)

let phi_nonneg (guess:real) (st:(plocal & DP.prf_state)) : Lemma (requires 0.0R <=. guess) (ensures 0.0R <=. phi guess st)
  = Pot.prod_nonneg (of_int (L.length (fst st).ltable)) guess

let is_init (h:R.hybrid) (q:PG.sodh_request) : bool =
  match q with PG.GenerateDH g -> g = h.R.codec.R.init_group | _ -> false

let same_code (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool) (q:PG.sodh_request) (l:plocal)
  : Lemma (requires not (is_init h q))
      (ensures psim p h ml bit true q l == psim p h ml bit false q l)
  = ()

let gstep_eq (p:C.primitives) (h:R.hybrid) (ml:nat) (bit abort:bool) (q:PG.sodh_request) (st:(plocal & DP.prf_state))
  : Lemma (gstep p h ml bit abort q st ==
      D.map X.merge (E.run (psim p h ml bit abort q (fst st)) (DPC.check_step p h.R.kem.KG.key_width true) (snd st)))
  = assert (gstep p h ml bit abort q st ==
      D.map X.merge (E.run (psim p h ml bit abort q (fst st)) (DPC.check_step p h.R.kem.KG.key_width true) (snd st)))
      by (FStar.Tactics.norm [delta_only [`%gstep; `%X.interpret]]; FStar.Tactics.trefl ())

let phi_m (#a:Type0) (guess:real) (x:E.result (E.result (a & plocal) & DP.prf_state)) : real =
  Pot.phi_at (phi guess) (X.merge x)

let growth (p:C.primitives) (h:R.hybrid) (ml:nat) (bit abort:bool) (guess:real)
  (q:PG.sodh_request) (st:(plocal & DP.prf_state))
  : Lemma (requires 0.0R <=. guess)
      (ensures D.expect (gstep p h ml bit abort q st) (Pot.phi_at (phi guess)) <=. phi guess st +. guess)
  = let l = fst st in
    let step = DPC.check_step p h.R.kem.KG.key_width true in
    let d = E.run (psim p h ml bit abort q l) step (snd st) in
    let c = phi guess st +. guess in
    phi_nonneg guess st;
    psim_grows p h ml bit abort q l;
    rets_run (psim p h ml bit abort q l) (grows1 l.ltable) step (snd st);
    let rr = E.run (psim p h ml bit abort q (fst st)) (DPC.check_step p h.R.kem.KG.key_width true) (snd st) in
    D.expect_map rr X.merge (Pot.phi_at (phi guess));
    D.expect_ext rr (fun x -> Pot.phi_at (phi guess) (X.merge x)) (phi_m guess);
    let pw (x:E.result (E.result (PG.sodh_response q & plocal) & DP.prf_state))
      : Lemma (out_ok (grows1 l.ltable) x ==> phi_m guess x <=. Pot.const_fn c x)
      = match x with
        | E.Normal (E.Normal (v,l'),s') ->
          if L.length l'.ltable <= L.length l.ltable + 1
          then scale_mono (L.length l'.ltable) (L.length l.ltable + 1) guess
          else ()
        | _ -> () in
    FStar.Classical.forall_intro pw;
    Pot.mono_on d (out_ok (grows1 l.ltable)) (phi_m guess) (Pot.const_fn c);
    assert (D.expect d (phi_m guess) <=. D.expect d (Pot.const_fn c));
    Pot.expect_const d c

(* ---------------------------------------------------------------------- *)
(* The initiator generation call.                                           *)

let cstep (p:C.primitives) (h:R.hybrid) = DPC.check_step p h.R.kem.KG.key_width true

let mf (#a:Type0) (f:E.result (a & (plocal & DP.prf_state)) -> Tot real)
  (x:E.result (E.result (a & plocal) & DP.prf_state)) : real = f (X.merge x)

let jfun (h:R.hybrid) (abort:bool) (l:plocal) (s:DP.prf_state)
  (f:E.result (nat & (plocal & DP.prf_state)) -> Tot real) (seed cs:nat) : real =
  if abort && bad h (pinit_share h seed cs) l.ltable then 0.0R
  else f (E.Normal (pinit_share h seed cs, (pinit_out h l seed cs, s)))

let ifun (h:R.hybrid) (abort:bool) (l:plocal) (s:DP.prf_state)
  (f:E.result (nat & (plocal & DP.prf_state)) -> Tot real) (seed:nat) : real =
  D.expect h.R.classical.R.csample (jfun h abort l s f seed)

let gstep_expect (p:C.primitives) (h:R.hybrid) (ml:nat) (bit abort:bool) (q:PG.sodh_request)
  (st:plocal & DP.prf_state) (f:E.result (PG.sodh_response q & (plocal & DP.prf_state)) -> Tot real)
  : Lemma (D.expect (gstep p h ml bit abort q st) f ==
      D.expect (E.run (psim p h ml bit abort q (fst st)) (cstep p h) (snd st)) (mf f))
  = let rr = E.run (psim p h ml bit abort q (fst st)) (DPC.check_step p h.R.kem.KG.key_width true) (snd st) in
    D.expect_map rr X.merge f;
    D.expect_ext rr (fun x -> f (X.merge x)) (mf f)

let init_seed_expect (p:C.primitives) (h:R.hybrid) (abort:bool) (l:plocal) (s:DP.prf_state)
  (f:E.result (nat & (plocal & DP.prf_state)) -> Tot real) (seed:nat)
  : Lemma (D.expect (E.run (pinit_seed h abort l seed) (cstep p h) s) (mf f) == ifun h abort l s f seed)
  = E.run_sample_bind h.R.classical.R.csample (pinit_cs h abort l seed) (cstep p h) s (mf f);
    D.expect_ext h.R.classical.R.csample
      (fun cs -> D.expect (E.run (pinit_cs h abort l seed cs) (cstep p h) s) (mf f))
      (jfun h abort l s f seed)

let init_expect (p:C.primitives) (h:R.hybrid) (ml:nat) (bit abort:bool) (l:plocal) (s:DP.prf_state)
  (f:E.result (nat & (plocal & DP.prf_state)) -> Tot real)
  : Lemma
      (D.expect (gstep p h ml bit abort (PG.GenerateDH h.R.codec.R.init_group) (l,s)) f ==
       D.expect h.R.kem.KG.keygen (ifun h abort l s f))
  = let g = h.R.codec.R.init_group in
    assert (psim p h ml bit abort (PG.GenerateDH g) l ==
      O.bind (O.sample h.R.kem.KG.keygen) (pinit_seed h abort l));
    let rr = E.run (psim p h ml bit abort (PG.GenerateDH g) l) (cstep p h) s in
    gstep_expect p h ml bit abort (PG.GenerateDH g) (l,s) f;
    assert (D.expect (gstep p h ml bit abort (PG.GenerateDH g) (l,s)) f == D.expect rr (mf f));
    E.run_sample_bind h.R.kem.KG.keygen (pinit_seed h abort l) (cstep p h) s (mf f);
    FStar.Classical.forall_intro (init_seed_expect p h abort l s f);
    D.expect_ext h.R.kem.KG.keygen
      (fun seed -> D.expect (E.run (pinit_seed h abort l seed) (cstep p h) s) (mf f))
      (ifun h abort l s f);
    assert (D.expect rr (mf f) == D.expect h.R.kem.KG.keygen (ifun h abort l s f))

(* ---------------------------------------------------------------------- *)
(* Double expectations over (KEM seed, classical seed).                     *)

let inner (h:R.hybrid) (ff:nat -> nat -> Tot real) (seed:nat) : real =
  D.expect h.R.classical.R.csample (ff seed)

let dexp (h:R.hybrid) (ff:nat -> nat -> Tot real) : real =
  D.expect h.R.kem.KG.keygen (inner h ff)

let dexp_mono (h:R.hybrid) (ff gg:nat -> nat -> Tot real)
  : Lemma (requires forall a b. ff a b <=. gg a b) (ensures dexp h ff <=. dexp h gg)
  = let aux (a:nat) : Lemma (inner h ff a <=. inner h gg a) =
      Pot.mono_all h.R.classical.R.csample (ff a) (gg a) in
    FStar.Classical.forall_intro aux;
    Pot.mono_all h.R.kem.KG.keygen (inner h ff) (inner h gg)

let sum2 (ff gg:nat -> nat -> Tot real) (a b:nat) : real = ff a b +. gg a b

let dexp_add (h:R.hybrid) (ff gg:nat -> nat -> Tot real)
  : Lemma (dexp h (sum2 ff gg) == dexp h ff +. dexp h gg)
  = let aux (a:nat) : Lemma (inner h (sum2 ff gg) a == inner h ff a +. inner h gg a) =
      Pot.add_split h.R.classical.R.csample (sum2 ff gg a) (ff a) (gg a) in
    FStar.Classical.forall_intro aux;
    Pot.add_split h.R.kem.KG.keygen (inner h (sum2 ff gg)) (inner h ff) (inner h gg)

let cst (c:real) (a b:nat) : real = c

let dexp_const (h:R.hybrid) (c:real)
  : Lemma (requires 0.0R <=. c) (ensures dexp h (cst c) <=. c)
  = let aux (a:nat) : Lemma (inner h (cst c) a <=. c) =
      Pot.mono_all h.R.classical.R.csample (cst c a) (Pot.const_fn c);
      Pot.expect_const h.R.classical.R.csample c in
    FStar.Classical.forall_intro aux;
    Pot.mono_all h.R.kem.KG.keygen (inner h (cst c)) (Pot.const_fn c);
    Pot.expect_const h.R.kem.KG.keygen c

(* ---------------------------------------------------------------------- *)
(* The collision probability.                                               *)

let ek_is (k:KG.kem) (v:nat) (seed:nat) : bool = k.KG.encapsulation_key seed = v

let ek_ind (k:KG.kem) (v:nat) (seed:nat) : real = if ek_is k v seed then 1.0R else 0.0R

let ekc (h:R.hybrid) (v:nat) (seed cs:nat) : real = ek_ind h.R.kem (h.R.codec.R.init_ek v) seed

let hit_ind (h:R.hybrid) (v:nat) (seed cs:nat) : real =
  if pinit_share h seed cs = v then 1.0R else 0.0R

let bad_ind (h:R.hybrid) (t:ptable) (seed cs:nat) : real =
  if bad h (pinit_share h seed cs) t then 1.0R else 0.0R

let ekc_prob (h:R.hybrid) (guess:real) (v:nat)
  : Lemma (requires ek_min_entropy h.R.kem guess) (ensures dexp h (ekc h v) <=. guess)
  = let k = h.R.kem in
    let w = h.R.codec.R.init_ek v in
    let aux (a:nat) : Lemma (inner h (ekc h v) a <=. ek_ind k w a) =
      Pot.mono_all h.R.classical.R.csample (ekc h v a) (Pot.const_fn (ek_ind k w a));
      Pot.expect_const h.R.classical.R.csample (ek_ind k w a) in
    FStar.Classical.forall_intro aux;
    Pot.mono_all k.KG.keygen (inner h (ekc h v)) (ek_ind k w);
    D.expect_ext k.KG.keygen (ek_ind k w) (D.indicator (fun seed -> k.KG.encapsulation_key seed = w));
    assert (D.probability k.KG.keygen (fun seed -> k.KG.encapsulation_key seed = w) <=. guess)

let hit_prob (h:R.hybrid) (guess:real) (v:nat)
  : Lemma (requires R.codec_laws h.R.codec /\ ek_min_entropy h.R.kem guess)
      (ensures dexp h (hit_ind h v) <=. guess)
  = dexp_mono h (hit_ind h v) (ekc h v);
    ekc_prob h guess v

let rec bad_prob (h:R.hybrid) (guess:real) (t:ptable)
  : Lemma (requires R.codec_laws h.R.codec /\ ek_min_entropy h.R.kem guess)
      (ensures dexp h (bad_ind h t) <=. of_int (L.length t) *. guess)
  = match t with
    | [] -> dexp_mono h (bad_ind h t) (cst 0.0R); dexp_const h 0.0R
    | (s,_)::rest ->
      bad_prob h guess rest;
      hit_prob h guess (pcand h s);
      dexp_mono h (bad_ind h t) (sum2 (hit_ind h (pcand h s)) (bad_ind h rest));
      dexp_add h (hit_ind h (pcand h s)) (bad_ind h rest)

(* ---------------------------------------------------------------------- *)
(* The per-call potential condition and the domination.                     *)

let tinv (st:plocal & DP.prf_state) : prop = True

let init_arith (tt mm gu:real)
  : Lemma (requires 0.0R <=. tt /\ 0.0R <=. mm /\ 0.0R <=. gu)
      (ensures tt *. gu +. mm *. ((tt +. 1.0R) *. gu +. mm *. gu) <=.
        (mm +. 1.0R) *. (tt *. gu +. (mm +. 1.0R) *. gu))
  = Pot.prod_nonneg mm gu;
    assert (tt *. gu +. mm *. ((tt +. 1.0R) *. gu +. mm *. gu) ==
      tt *. gu +. mm *. tt *. gu +. mm *. gu +. mm *. mm *. gu);
    assert ((mm +. 1.0R) *. (tt *. gu +. (mm +. 1.0R) *. gu) ==
      tt *. gu +. mm *. tt *. gu +. mm *. gu +. mm *. mm *. gu +. mm *. gu +. gu)

let init_step (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool) (guess:real)
  (l:plocal) (s:DP.prf_state) (m:nat)
  (g g':E.result (nat & (plocal & DP.prf_state)) -> Tot real)
  : Lemma
      (requires R.codec_laws h.R.codec /\ ek_min_entropy h.R.kem guess /\
        Pot.cont_ok tinv (phi guess) guess m g g')
      (ensures D.expect (h.R.kem.KG.keygen) (ifun h false l s g) <=.
        D.expect (h.R.kem.KG.keygen) (ifun h true l s g') +. Pot.bnd (phi guess) guess (m+1) (l,s))
  = let t = l.ltable in
    let tt = of_int (L.length t) in
    let mm = of_int m in
    let b = mm *. ((tt +. 1.0R) *. guess +. mm *. guess) in
    Pot.prod_nonneg tt guess;
    Pot.prod_nonneg mm guess;
    Pot.prod_nonneg (tt +. 1.0R) guess;
    Pot.prod_nonneg mm ((tt +. 1.0R) *. guess +. mm *. guess);
    let pw (a c:nat)
      : Lemma (jfun h false l s g a c <=. sum2 (jfun h true l s g') (sum2 (bad_ind h t) (cst b)) a c)
      = let z : E.result (nat & (plocal & DP.prf_state)) =
          E.Normal (pinit_share h a c, (pinit_out h l a c, s)) in
        assert (L.length (pinit_out h l a c).ltable == L.length t + 1);
        assert (Pot.bound_at (phi guess) guess m z == b) in
    FStar.Classical.forall_intro_2 pw;
    dexp_mono h (jfun h false l s g) (sum2 (jfun h true l s g') (sum2 (bad_ind h t) (cst b)));
    dexp_add h (jfun h true l s g') (sum2 (bad_ind h t) (cst b));
    dexp_add h (bad_ind h t) (cst b);
    bad_prob h guess t;
    dexp_const h b;
    init_arith tt mm guess;
    D.expect_ext h.R.kem.KG.keygen (ifun h false l s g) (inner h (jfun h false l s g));
    D.expect_ext h.R.kem.KG.keygen (ifun h true l s g') (inner h (jfun h true l s g'));
    assert (Pot.bnd (phi guess) guess (m+1) (l,s) == (mm +. 1.0R) *. (tt *. guess +. (mm +. 1.0R) *. guess))

let same_step (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool) (q:PG.sodh_request)
  (st:plocal & DP.prf_state)
  : Lemma (requires not (is_init h q))
      (ensures gstep p h ml bit true q st == gstep p h ml bit false q st)
  = same_code p h ml bit q (fst st)

let call_step (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool) (guess:real)
  (q:PG.sodh_request) (st:plocal & DP.prf_state) (m:nat)
  (g g':E.result (PG.sodh_response q & (plocal & DP.prf_state)) -> Tot real)
  : Lemma
      (requires R.codec_laws h.R.codec /\ ek_min_entropy h.R.kem guess /\
        Pot.cont_ok tinv (phi guess) guess m g g')
      (ensures D.expect (gstep p h ml bit false q st) g <=.
        D.expect (gstep p h ml bit true q st) g' +. Pot.bnd (phi guess) guess (m+1) st)
  = if is_init h q then begin
      let PG.GenerateDH gr = q in
      init_expect p h ml bit false (fst st) (snd st) g;
      init_expect p h ml bit true (fst st) (snd st) g';
      init_step p h ml bit guess (fst st) (snd st) m g g'
    end else begin
      let d = gstep p h ml bit false q st in
      same_step p h ml bit q st;
      FStar.Classical.forall_intro (phi_nonneg guess);
      phi_nonneg guess st;
      D.supported_all d (Pot.inv_at tinv);
      growth p h ml bit false guess q st;
      Pot.same_growth d tinv (phi guess) guess m g g' st
    end

let potential (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool) (guess:real)
  : Lemma (requires R.codec_laws h.R.codec /\ ek_min_entropy h.R.kem guess)
      (ensures Pot.potential_step (gstep p h ml bit true) (gstep p h ml bit false) tinv (phi guess) guess)
  = introduce forall (x:PG.sodh_request) (st:plocal & DP.prf_state) (m:nat)
      (g g':E.result (PG.sodh_response x & (plocal & DP.prf_state)) -> Tot real).
      (tinv st /\ Pot.cont_ok tinv (phi guess) guess m g g') ==>
      D.expect (gstep p h ml bit false x st) g <=.
      D.expect (gstep p h ml bit true x st) g' +. Pot.bnd (phi guess) guess (m+1) st
    with introduce _ ==> _
    with call_step p h ml bit guess x st m g g';
    assert (Pot.potential_step (gstep p h ml bit true) (gstep p h ml bit false) tinv (phi guess) guess)
      by (FStar.Tactics.norm [delta_only [`%Pot.potential_step]]; FStar.Tactics.smt ())

let dom_call (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool) (q:PG.sodh_request)
  (st:plocal & DP.prf_state)
  (f:E.result (PG.sodh_response q & (plocal & DP.prf_state)) -> Tot real)
  : Lemma (requires Dom.nonneg f)
      (ensures D.expect (gstep p h ml bit true q st) f <=. D.expect (gstep p h ml bit false q st) f)
  = if is_init h q then begin
      let l = fst st in
      let s = snd st in
      init_expect p h ml bit false l s f;
      init_expect p h ml bit true l s f;
      dexp_mono h (jfun h true l s f) (jfun h false l s f);
      D.expect_ext h.R.kem.KG.keygen (ifun h false l s f) (inner h (jfun h false l s f));
      D.expect_ext h.R.kem.KG.keygen (ifun h true l s f) (inner h (jfun h true l s f))
    end else same_step p h ml bit q st

let dominated (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  : Lemma (Dom.handler_dominated (gstep p h ml bit true) (gstep p h ml bit false))
  = introduce forall (q:PG.sodh_request) (st:plocal & DP.prf_state).
      Dom.dominated (gstep p h ml bit true q st) (gstep p h ml bit false q st)
    with introduce forall (f:E.result (PG.sodh_response q & (plocal & DP.prf_state)) -> Tot real).
      Dom.nonneg f ==> D.expect (gstep p h ml bit true q st) f <=. D.expect (gstep p h ml bit false q st) f
    with introduce _ ==> _
    with dom_call p h ml bit q st f

(* ---------------------------------------------------------------------- *)
(* The guess hop.                                                           *)

let ginit : plocal & DP.prf_state = (plocal_initial, DP.prf_initial)

let guess_adv (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool) (guess:real) (n:nat)
  : Lemma
      (requires R.codec_laws h.R.codec /\ ek_min_entropy h.R.kem guess /\ QB.bounded adversary n)
      (ensures G.indistinguishable
        (E.observe adversary (gstep p h ml bit false) (D.Return ginit) on_win)
        (E.observe adversary (gstep p h ml bit true) (D.Return ginit) on_win)
        (fun b -> b) (of_int n *. (of_int n *. guess)))
  = dominated p h ml bit;
    potential p h ml bit guess;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (phi_nonneg guess));
    Dom.observe_dominated adversary (gstep p h ml bit true) (gstep p h ml bit false) ginit on_win;
    Dom.observe_mass adversary (gstep p h ml bit true) ginit on_win;
    Dom.observe_mass adversary (gstep p h ml bit false) ginit on_win;
    Pot.potential_loss adversary (gstep p h ml bit true) (gstep p h ml bit false) tinv (phi guess)
      guess n ginit;
    assert (Pot.bnd (phi guess) guess n ginit == of_int n *. (of_int n *. guess));
    Dom.gap_of_removal (E.observe adversary (gstep p h ml bit true) (D.Return ginit) on_win)
      (E.observe adversary (gstep p h ml bit false) (D.Return ginit) on_win) (fun b -> b)

let gstep_def (p:C.primitives) (h:R.hybrid) (ml:nat) (bit abort:bool)
  : Lemma (gstep p h ml bit abort == PL.plifted p h ml bit abort true)
  = assert (gstep p h ml bit abort == PL.plifted p h ml bit abort true)
      by (FStar.Tactics.norm [delta_only [`%gstep]]; FStar.Tactics.trefl ())

(* Under the ideal check game, removing the initiator-collision abort costs
   at most n^2 * guess. *)
let guess_hop (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool) (guess:real) (n:nat)
  : Lemma
      (requires R.codec_laws h.R.codec /\ ek_min_entropy h.R.kem guess /\ QB.bounded adversary n)
      (ensures G.indistinguishable
        (DPC.check_observe p h.R.kem.KG.key_width true (PL.reduction p h ml bit false adversary on_win) false)
        (DPC.check_observe p h.R.kem.KG.key_width true (PL.reduction p h ml bit true adversary on_win) false)
        (fun b -> b) (of_int n *. (of_int n *. guess)))
  = guess_adv p h ml bit adversary on_win guess n;
    gstep_def p h ml bit false;
    gstep_def p h ml bit true;
    PL.reduction_observe p h ml bit false true adversary on_win (D.indicator (fun b -> b));
    PL.reduction_observe p h ml bit true true adversary on_win (D.indicator (fun b -> b))
