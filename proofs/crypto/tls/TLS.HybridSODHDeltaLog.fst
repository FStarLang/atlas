module TLS.HybridSODHDeltaLog

(* A Core handler instrumented with a ghost log of exponent writes.

   [istep p q (s,l)] behaves as [B.step p sodh_policy q s] and appends
   (x,e) to l on WriteExponent x e.  Running any code under [istep] and
   forgetting the log gives exactly the uninstrumented run ([run_forget]).
   Code that never writes exponents leaves the exponent table and the log
   unchanged on its whole support ([run_frame]). *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module P = SSProve.Projection
module A = SSProve.Access
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module HC = TLS.HybridSODHCorrectness

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type istate = B.state & list (nat & nat)

let ilog (q:B.request) (l:list (nat & nat)) : list (nat & nat) =
  match q with
  | B.WriteExponent x e -> L.append l [(x,e)]
  | _ -> l

let ilift (q:B.request) (l:list (nat & nat)) (z:E.result (B.response q & B.state))
  : E.result (B.response q & istate) =
  match z with
  | E.Win -> E.Win
  | E.Normal vs -> E.Normal (fst vs, (snd vs, ilog q l))

let istep (p:C.primitives) : E.handler B.request B.response istate =
  fun q st -> D.map (ilift q (snd st)) (HC.core_step p q (fst st))

(* ---------------------------------------------------------------------- *)
(* Forgetting the log.                                                      *)

let forget_law (p:C.primitives) (q:B.request) (st:istate)
  (test:E.result (B.response q & B.state) -> Tot real)
  : Lemma (D.expect (istep p q st) (fun x -> test (P.result fst x)) ==
           D.expect (HC.core_step p q (fst st)) test)
  = D.expect_map (HC.core_step p q (fst st)) (ilift q (snd st)) (fun x -> test (P.result fst x));
    D.expect_ext (HC.core_step p q (fst st))
      (fun z -> (fun x -> test (P.result fst x)) (ilift q (snd st) z)) test

let run_forget (#a:Type0) (p:C.primitives) (c:O.code B.request B.response a) (st:istate)
  (test:E.result (a & B.state) -> Tot real)
  : Lemma (D.expect (E.run c (istep p) st) (fun x -> test (P.result fst x)) ==
           D.expect (E.run c (HC.core_step p) (fst st)) test)
  = P.run c (HC.core_step p) (istep p) fst (forget_law p) st test

(* ---------------------------------------------------------------------- *)
(* Exponent reads and writes.                                               *)

let write_st (st:istate) (x e:nat) : istate =
  ({(fst st) with B.exponents=(fun other -> if other = x then Some e else (fst st).B.exponents other)},
   L.append (snd st) [(x,e)])

let istep_write (p:C.primitives) (x e:nat) (st:istate)
  : Lemma (istep p (B.WriteExponent x e) st == D.Return (E.Normal ((), write_st st x e)))
  = B.write_exponent_step p PG.sodh_policy x e (fst st);
    assert (istep p (B.WriteExponent x e) st ==
      D.map (ilift (B.WriteExponent x e) (snd st))
        (D.Return (E.Normal ((),{(fst st) with B.exponents=(fun other -> if other = x then Some e else (fst st).B.exponents other)}))));
    assert (D.map (ilift (B.WriteExponent x e) (snd st))
        (D.Return (E.Normal ((),{(fst st) with B.exponents=(fun other -> if other = x then Some e else (fst st).B.exponents other)}))) ==
      D.Return (E.Normal ((), write_st st x e)))
      by (FStar.Tactics.norm [delta_only [`%D.map; `%D.bind; `%ilift; `%ilog; `%write_st]; iota; zeta; primops];
          FStar.Tactics.trefl ())

let istep_read (p:C.primitives) (x:nat) (st:istate)
  : Lemma (istep p (B.ReadExponent x) st == D.Return (E.Normal ((fst st).B.exponents x, st)))
  = assert (istep p (B.ReadExponent x) st == D.Return (E.Normal ((fst st).B.exponents x, st)))
      by (FStar.Tactics.norm [delta_only [`%istep; `%HC.core_step; `%B.step; `%D.map; `%D.bind; `%ilift; `%ilog]; iota; zeta; primops];
          FStar.Tactics.smt ())

(* ---------------------------------------------------------------------- *)
(* Code that never writes exponents.                                        *)

let no_write (q:B.request) : bool = not (B.WriteExponent? q)

let rec uses_mono (#a:Type0) (c:O.code B.request B.response a) (a1 a2:B.request -> bool)
  : Lemma (requires A.uses c a1 /\ (forall q. a1 q ==> a2 q)) (ensures A.uses c a2) (decreases c)
  = match c with
    | O.Ret _ | O.Fail -> ()
    | O.Flip l r | O.Choose _ l r -> uses_mono l a1 a2; uses_mono r a1 a2
    | O.Call q k ->
      let aux (v:B.response q) : Lemma (A.uses (k v) a2) = uses_mono (k v) a1 a2 in
      FStar.Classical.forall_intro aux

let same_exp (#a:Type0) (s:B.state) (z:E.result (a & B.state)) : prop =
  match z with E.Win -> True | E.Normal vs -> (snd vs).B.exponents == s.B.exponents

let ifr (#a:Type0) (st:istate) (z:E.result (a & istate)) : prop =
  match z with
  | E.Win -> True
  | E.Normal vs -> (fst (snd vs)).B.exponents == (fst st).B.exponents /\ snd (snd vs) == snd st

let step_frame (p:C.primitives) (q:B.request) (s:B.state)
  : Lemma (requires no_write q) (ensures D.supported (HC.core_step p q s) (same_exp s))
  = match q with
    | B.Get n h ->
      D.supported_all (K.get h (s.B.stores n)) (fun v -> same_exp s (E.Normal (v,s)));
      D.supported_map (K.get h (s.B.stores n)) (fun v -> E.Normal (v,s)) (same_exp s)
    | B.Set n level h honest key ->
      B.set_step p PG.sodh_policy n level h honest key s;
      let d = K.set (PG.sodh_policy.B.ideal n (H.level h)) (PG.sodh_policy.B.pattern n)
        (PG.sodh_policy.B.mapping n) level h honest key (s.B.stores n) in
      D.supported_all d (fun z -> same_exp s (B.lift_store s n z));
      D.supported_map d (B.lift_store s n) (same_exp s)
    | B.QueryLog _ _ -> ()
    | B.Unique n h honest key -> ()
    | B.Eval x -> ()
    | B.ReadExponent _ -> ()

let istep_frame (p:C.primitives) (q:B.request) (st:istate)
  : Lemma (requires no_write q) (ensures D.supported (istep p q st) (ifr st))
  = step_frame p q (fst st);
    D.supported_mono (HC.core_step p q (fst st)) (same_exp (fst st))
      (fun z -> ifr st (ilift q (snd st) z));
    D.supported_map (HC.core_step p q (fst st)) (ilift q (snd st)) (ifr st)

let rec run_frame (#a:Type0) (p:C.primitives) (c:O.code B.request B.response a) (st:istate)
  : Lemma (requires A.uses c no_write) (ensures D.supported (E.run c (istep p) st) (ifr st))
      (decreases c)
  = match c with
    | O.Ret _ | O.Fail -> ()
    | O.Flip l r | O.Choose _ l r -> run_frame p l st; run_frame p r st
    | O.Call q k ->
      let next (ys:B.response q & istate) : D.dist (E.result (a & istate)) =
        E.run (k (fst ys)) (istep p) (snd ys) in
      assert (E.run (O.Call q k) (istep p) st == E.bind (istep p q st) (fun ys -> E.run (k (fst ys)) (istep p) (snd ys)))
        by (FStar.Tactics.trefl ());
      assert (E.run (O.Call q k) (istep p) st == D.bind (istep p q st) (E.finish next));
      istep_frame p q st;
      let aux (z:E.result (B.response q & istate))
        : Lemma (requires ifr st z) (ensures D.supported (E.finish next z) (ifr st))
        = match z with
          | E.Win -> ()
          | E.Normal ys ->
            run_frame p (k (fst ys)) (snd ys);
            D.supported_mono (E.run (k (fst ys)) (istep p) (snd ys)) (ifr (snd ys)) (ifr st) in
      FStar.Classical.forall_intro (FStar.Classical.move_requires aux);
      D.supported_mono (istep p q st) (ifr st) (fun z -> D.supported (E.finish next z) (ifr st));
      D.supported_bind (istep p q st) (E.finish next) (ifr st)
