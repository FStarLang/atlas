module TLS.HybridSODHG2Run

(* Generic tools for the last hop of the dual-PRF part of the hybrid SODH
   proof (G2): under the IDEAL dual-PRF check game, S2 with bit=false and
   S2 with bit=true (both with the initiator-collision abort) are perfectly
   equivalent.

   The bit=false world queries the lazy random function at the "honest
   points" (c, X) of honest DH entries Sym c X; the bit=true world samples
   the HS key directly.  The coupling projects the bit=false world's
   random-function table onto the bit=true world's by dropping entries at
   honest points ([fproj]).  Code that never evaluates at an honest point
   ([safe]) commutes with the projection ([run_safe]). *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module X = SSProve.Context
module P = SSProve.Projection
module C = TLS.Crypto
module Log = TLS.Log
module DP = TLS.DualPRFGames
module DPC = TLS.DualPRFCheckGames
module PJ = TLS.HybridSODHProjection
module Rep = TLS.HybridSODHRep
module PL = TLS.HybridSODHPRFLaw
open TLS.HybridSODHPRFSim

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* Honest points of a DH log. *)
let rec hp (es:list (Log.entry DH)) (c:nat) (x:secret) : bool =
  match es with
  | [] -> false
  | e::rest -> (e.Log.honest && Rep.decode e.Log.value = Rep.Sym c x) || hp rest c x

let keep_pt (es:list (Log.entry DH)) (pt:DP.point) : bool =
  let (c,_,_,x) = pt in not (hp es c x)

let keep (es:list (Log.entry DH)) (e:DP.point & secret) : bool = keep_pt es (fst e)

let fproj (es:list (Log.entry DH)) (ps:DP.prf_state) : DP.prf_state =
  {ps with DP.table = L.filter (keep es) ps.DP.table}

let gproj (y:plocal & DP.prf_state) : plocal & DP.prf_state =
  (fst y, fproj (dh_entries (fst y).lst) (snd y))

(* Code that never evaluates the random function at an honest point. *)
let safe_q (es:list (Log.entry DH)) (q:DPC.check_request) : bool =
  match q with
  | DPC.CEval i _ _ x -> not (hp es i x)
  | _ -> true

(* A non-unfolded alias: quantifying over the unfolded [check_response q]
   in [safe] breaks the SMT encoding of importing modules. *)
let resp (q:DPC.check_request) : Type0 = DPC.check_response q

let rec safe (#a:Type0) (es:list (Log.entry DH)) (c:check_code a) : Tot prop (decreases c) =
  match c with
  | O.Ret _ | O.Fail -> True
  | O.Flip cl cr | O.Choose _ cl cr -> safe es cl /\ safe es cr
  | O.Call q k -> safe_q es q /\ (forall (v:resp q). safe es (k v))

let rec safe_sample (#a:Type0) (es:list (Log.entry DH)) (d:D.dist a)
  : Lemma (ensures safe es (O.sample #DPC.check_request #DPC.check_response d)) (decreases d)
  = match d with
    | D.Return _ | D.Abort -> ()
    | D.Choice dl dr | D.Weighted _ dl dr -> safe_sample es dl; safe_sample es dr

let rec safe_bind (#a #b:Type0) (es:list (Log.entry DH)) (c:check_code a) (k:a -> check_code b)
  : Lemma (requires safe es c /\ (forall v. safe es (k v))) (ensures safe es (O.bind c k)) (decreases c)
  = match c with
    | O.Ret _ | O.Fail -> ()
    | O.Flip cl cr | O.Choose _ cl cr -> safe_bind es cl k; safe_bind es cr k
    | O.Call q cont ->
      let aux (y:DPC.check_response q) : Lemma (safe es (O.bind (cont y) k)) = safe_bind es (cont y) k in
      FStar.Classical.forall_intro aux

(* ---------------------------------------------------------------------- *)
(* The ideal check step commutes with the projection on safe requests.     *)

let rec lookup_filter (es:list (Log.entry DH)) (pt:DP.point) (t:list (DP.point & secret))
  : Lemma (requires keep_pt es pt) (ensures DP.lookup pt (L.filter (keep es) t) == DP.lookup pt t)
  = match t with
    | [] -> ()
    | (y,_)::rest -> lookup_filter es pt rest

unfold let istep (p:C.primitives) (kw:nat) = DPC.check_step p kw true

let nk (ps:DP.prf_state) (key:secret) : D.dist (E.result (nat & DP.prf_state)) =
  D.Return (E.Normal (L.length ps.DP.keys, {ps with DP.keys=L.append ps.DP.keys [key]}))

let newkey_shape (p:C.primitives) (kw:nat) (ps:DP.prf_state)
  : Lemma (istep p kw DPC.CNewKey ps == D.bind (uniform kw) (nk ps))
  = assert (istep p kw DPC.CNewKey ps == D.bind (uniform kw) (nk ps))
      by (FStar.Tactics.norm [delta_only [`%nk]]; FStar.Tactics.trefl ())

let newkey_proj (p:C.primitives) (kw:nat) (es:list (Log.entry DH)) (ps:DP.prf_state)
  (f:E.result (nat & DP.prf_state) -> Tot real)
  : Lemma (D.expect (istep p kw DPC.CNewKey ps) (fun r -> f (P.result (fproj es) r)) ==
           D.expect (istep p kw DPC.CNewKey (fproj es ps)) f)
  = newkey_shape p kw ps;
    newkey_shape p kw (fproj es ps);
    D.expect_bind (uniform kw) (nk ps) (fun r -> f (P.result (fproj es) r));
    D.expect_bind (uniform kw) (nk (fproj es ps)) f;
    D.expect_ext (uniform kw) (fun key -> D.expect (nk ps key) (fun r -> f (P.result (fproj es) r)))
      (fun key -> D.expect (nk (fproj es ps) key) f)

let eval_proj (p:C.primitives) (kw:nat) (es:list (Log.entry DH)) (ps:DP.prf_state)
  (i:nat) (a:hash_algorithm) (salt x:secret)
  (f:E.result (secret & DP.prf_state) -> Tot real)
  : Lemma (requires not (hp es i x))
      (ensures D.expect (istep p kw (DPC.CEval i a salt x) ps) (fun r -> f (P.result (fproj es) r)) ==
           D.expect (istep p kw (DPC.CEval i a salt x) (fproj es ps)) f)
  = let pt : DP.point = (i,a,salt,x) in
    lookup_filter es pt ps.DP.table;
    if i < L.length ps.DP.keys then
      match DP.lookup pt ps.DP.table with
      | Some v -> PL.prf_eval_ideal p kw i a salt x ps; PL.prf_eval_ideal p kw i a salt x (fproj es ps)
      | None ->
        let ps' = fproj es ps in
        PL.prf_eval_ideal p kw i a salt x ps;
        PL.prf_eval_ideal p kw i a salt x ps';
        D.expect_bind (uniform (width a)) (PL.ins_k ps pt) (fun r -> f (P.result (fproj es) r));
        D.expect_bind (uniform (width a)) (PL.ins_k ps' pt) f;
        D.expect_ext (uniform (width a)) (fun v -> D.expect (PL.ins_k ps pt v) (fun r -> f (P.result (fproj es) r)))
          (fun v -> D.expect (PL.ins_k ps' pt v) f)
    else (PL.prf_eval_ideal p kw i a salt x ps; PL.prf_eval_ideal p kw i a salt x (fproj es ps))

let step_proj (p:C.primitives) (kw:nat) (es:list (Log.entry DH)) (q:DPC.check_request)
  (ps:DP.prf_state) (f:E.result (DPC.check_response q & DP.prf_state) -> Tot real)
  : Lemma (requires safe_q es q)
      (ensures D.expect (istep p kw q ps) (fun r -> f (P.result (fproj es) r)) ==
           D.expect (istep p kw q (fproj es ps)) f)
  = (match q as q' returns (g:(E.result (DPC.check_response q' & DP.prf_state) -> Tot real) ->
        Lemma (requires safe_q es q')
          (ensures D.expect (istep p kw q' ps) (fun r -> g (P.result (fproj es) r)) ==
            D.expect (istep p kw q' (fproj es ps)) g)) with
    | DPC.CNewKey -> (fun g -> newkey_proj p kw es ps g)
    | DPC.CEval i a salt x -> (fun g -> eval_proj p kw es ps i a salt x g)
    | DPC.CCheck _ _ -> (fun g -> ())
    | DPC.CSame _ _ -> (fun g -> ())) f

let rec run_safe (#a:Type0) (p:C.primitives) (kw:nat) (es:list (Log.entry DH))
  (c:check_code a) (ps:DP.prf_state) (test:E.result (a & DP.prf_state) -> Tot real)
  : Lemma (requires safe es c)
      (ensures D.expect (E.run c (istep p kw) ps) (fun z -> test (P.result (fproj es) z)) ==
        D.expect (E.run c (istep p kw) (fproj es ps)) test)
      (decreases c)
  = match c with
    | O.Ret _ | O.Fail -> ()
    | O.Flip l r | O.Choose _ l r ->
      run_safe p kw es l ps test;
      run_safe p kw es r ps test
    | O.Call x cont ->
      let step = istep p kw in
      assert (E.run (O.Call x cont) step ps ==
        E.bind (step x ps) (fun vs -> E.run (cont (fst vs)) step (snd vs)))
        by (FStar.Tactics.trefl ());
      assert (E.run (O.Call x cont) step (fproj es ps) ==
        E.bind (step x (fproj es ps)) (fun vs -> E.run (cont (fst vs)) step (snd vs)))
        by (FStar.Tactics.trefl ());
      E.expect_bind (step x ps)
        (fun vs -> E.run (cont (fst vs)) step (snd vs))
        (fun z -> test (P.result (fproj es) z));
      E.expect_bind (step x (fproj es ps))
        (fun vs -> E.run (cont (fst vs)) step (snd vs)) test;
      let test' = fun (z:E.result (DPC.check_response x & DP.prf_state)) -> match z with
        | E.Win -> test E.Win
        | E.Normal vs -> D.expect (E.run (cont (fst vs)) step (snd vs)) test in
      let per (z:E.result (DPC.check_response x & DP.prf_state))
        : Lemma ((match z with
            | E.Win -> test (P.result (fproj es) (E.Win #(a & DP.prf_state)))
            | E.Normal vs -> D.expect (E.run (cont (fst vs)) step (snd vs))
                (fun z -> test (P.result (fproj es) z))) == test' (P.result (fproj es) z))
        = match z with
          | E.Win -> ()
          | E.Normal (v,next) -> run_safe p kw es (cont v) next test in
      FStar.Classical.forall_intro per;
      D.expect_ext (step x ps)
        (fun z -> match z with
          | E.Win -> test (P.result (fproj es) (E.Win #(a & DP.prf_state)))
          | E.Normal vs -> D.expect (E.run (cont (fst vs)) step (snd vs))
              (fun z -> test (P.result (fproj es) z)))
        (fun z -> test' (P.result (fproj es) z));
      step_proj p kw es x ps test';
      D.expect_ext (step x (fproj es ps))
        (fun z -> match z with
          | E.Win -> test E.Win
          | E.Normal vs -> D.expect (E.run (cont (fst vs)) step (snd vs)) test) test'

(* ---------------------------------------------------------------------- *)
(* A per-request law for a shared safe code.                               *)

let postc (#b:Type0) (inv:plocal & DP.prf_state -> prop) (l:plocal)
  (r:E.result (E.result (b & plocal) & DP.prf_state)) : prop =
  match r with
  | E.Normal (E.Normal (_,l'),ps') ->
    inv (l',ps') /\ fproj (dh_entries l'.lst) ps' == fproj (dh_entries l.lst) ps'
  | _ -> True

let law_code (#b:Type0) (p:C.primitives) (kw:nat) (inv:plocal & DP.prf_state -> prop)
  (c:check_code (E.result (b & plocal))) (l:plocal) (ps:DP.prf_state)
  (big:E.result (b & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (b & (plocal & DP.prf_state)) -> Tot real)
  : Lemma (requires safe (dh_entries l.lst) c /\ D.supported (E.run c (istep p kw) ps) (postc inv l) /\
        PJ.agrees inv gproj big test)
      (ensures D.expect (D.map X.merge (E.run c (istep p kw) ps)) big ==
        D.expect (D.map X.merge (E.run c (istep p kw) (fproj (dh_entries l.lst) ps))) test)
  = let es = dh_entries l.lst in
    let d = E.run c (istep p kw) ps in
    D.expect_map d X.merge big;
    D.expect_map (E.run c (istep p kw) (fproj es ps)) X.merge test;
    let g (z:E.result (E.result (b & plocal) & DP.prf_state)) : Tot real = test (X.merge z) in
    let per (z:E.result (E.result (b & plocal) & DP.prf_state))
      : Lemma (requires postc inv l z) (ensures big (X.merge z) == g (P.result (fproj es) z))
      = match z with
        | E.Win -> ()
        | E.Normal (E.Win,_) -> ()
        | E.Normal (E.Normal (v,l'),ps') ->
          assert (PJ.post_inv inv (E.Normal #(b & (plocal & DP.prf_state)) (v,(l',ps')))) in
    FStar.Classical.forall_intro (FStar.Classical.move_requires per);
    D.supported_mono d (postc inv l) (fun z -> big (X.merge z) == g (P.result (fproj es) z));
    D.expect_supported_ext d (fun z -> big (X.merge z)) (fun z -> g (P.result (fproj es) z));
    run_safe p kw es c ps g
