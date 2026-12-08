module TLS.HybridSODHPRFFrame

(* Core code that only reads and writes stores other than DH: it commutes
   with the DH renaming of TLS.HybridSODHRep and leaves the DH store
   unchanged. *)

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
module B = TLS.Components
module C = TLS.Crypto
module PG = TLS.PrimitiveGames
module HC = TLS.HybridSODHCorrectness
module Rep = TLS.HybridSODHRep

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* ---------------------------------------------------------------------- *)
(* Invariants along a run.                                                  *)

unfold let post (#a #s:Type0) (inv:s -> prop) (x:E.result (a & s)) : prop =
  match x with | E.Win -> True | E.Normal (_,st) -> inv st

let rec run_inv (#q #a #s:Type0) (#r:q -> Type0)
  (p:O.code q r a) (allowed:q -> bool) (step:E.handler q r s) (inv:s -> prop)
  (step_inv:(x:q{allowed x} -> st:s -> Lemma (requires inv st)
    (ensures D.supported (step x st) (post inv))))
  (st:s)
  : Lemma (requires A.uses p allowed /\ inv st)
      (ensures D.supported (E.run p step st) (post inv))
      (decreases p)
  = match p with
    | O.Ret _ | O.Fail -> ()
    | O.Flip l r | O.Choose _ l r ->
      run_inv l allowed step inv step_inv st;
      run_inv r allowed step inv step_inv st
    | O.Call x k ->
      assert (E.run (O.Call x k) step st ==
        E.bind (step x st) (fun ys -> E.run (k (fst ys)) step (snd ys)))
        by (FStar.Tactics.trefl ());
      step_inv x st;
      let per (o:E.result (r x & s))
        : Lemma (requires post inv o)
            (ensures D.supported (E.finish (fun (ys:r x & s) -> E.run (k (fst ys)) step (snd ys)) o) (post inv))
        = match o with
          | E.Win -> ()
          | E.Normal (v,st') -> run_inv (k v) allowed step inv step_inv st' in
      FStar.Classical.forall_intro (FStar.Classical.move_requires per);
      D.supported_mono (step x st) (post inv)
        (fun o -> D.supported (E.finish (fun (ys:r x & s) -> E.run (k (fst ys)) step (snd ys)) o) (post inv));
      D.supported_bind (step x st) (E.finish (fun (ys:r x & s) -> E.run (k (fst ys)) step (snd ys))) (post inv)

(* ---------------------------------------------------------------------- *)
(* Requests on stores other than DH.                                        *)

let other_allowed (q:B.request) : bool =
  match q with
  | B.Get n _ -> n <> DH
  | B.Set n _ _ _ _ -> n <> DH
  | _ -> false

unfold let core_step (p:C.primitives) = B.step p PG.sodh_policy

let replace_dh (d:K.state DH) (s:B.state) : prop = s.B.stores DH == d

let other_step_dh (p:C.primitives) (d:K.state DH) (q:B.request{other_allowed q}) (s:B.state)
  : Lemma (requires replace_dh d s)
      (ensures D.supported (core_step p q s) (post (replace_dh d)))
  = match q with
    | B.Get n h ->
      D.supported_map (K.get h (s.B.stores n)) (fun v -> E.Normal (v,s)) (post (replace_dh d));
      D.supported_all (K.get h (s.B.stores n)) (fun v -> post (replace_dh d) (E.Normal #(_ & B.state) (v,s)))
    | B.Set n level h honest key ->
      let ks = K.set (PG.sodh_policy.B.ideal n (H.level h)) (PG.sodh_policy.B.pattern n)
        (PG.sodh_policy.B.mapping n) level h honest key (s.B.stores n) in
      let per (o:E.result (H.handle & K.state n))
        : Lemma (post (replace_dh d) (B.lift_store s n o))
        = match o with E.Win -> () | E.Normal (_,next) -> B.replace_frame s n DH next h in
      FStar.Classical.forall_intro per;
      D.supported_all ks (fun o -> post (replace_dh d) (B.lift_store s n o));
      D.supported_map ks (B.lift_store s n) (post (replace_dh d))

let other_run_dh (#a:Type0) (p:C.primitives) (code:O.code B.request B.response a) (s:B.state)
  : Lemma (requires A.uses code other_allowed)
      (ensures D.supported (E.run code (core_step p) s) (post (replace_dh (s.B.stores DH))))
  = run_inv code other_allowed (core_step p) (replace_dh (s.B.stores DH))
      (other_step_dh p (s.B.stores DH)) s

(* A projection that keeps the other stores and commutes with their
   replacement. *)
let other_law (p:C.primitives) (pi:B.state -> B.state)
  (stores_law:(s:B.state -> n:name{n <> DH} -> Lemma ((pi s).B.stores n == s.B.stores n)))
  (replace_law:(s:B.state -> n:name{n <> DH} -> next:K.state n ->
    Lemma (pi (B.replace s n next) == B.replace (pi s) n next)))
  (q:B.request{other_allowed q}) (s:B.state)
  (test:E.result (B.response q & B.state) -> Tot real)
  : Lemma (D.expect (core_step p q s) (fun x -> test (P.result pi x)) ==
      D.expect (core_step p q (pi s)) test)
  = match q with
    | B.Get n h ->
      stores_law s n;
      D.expect_map (K.get h (s.B.stores n)) (fun v -> E.Normal (v,s)) (fun x -> test (P.result pi x));
      D.expect_map (K.get h (s.B.stores n)) (fun v -> E.Normal (v,pi s)) test;
      D.expect_ext (K.get h (s.B.stores n))
        (fun v -> test (P.result pi (E.Normal #((K.tagged & bool) & B.state) (v,s))))
        (fun v -> test (E.Normal (v,pi s)))
    | B.Set n level h honest key ->
      stores_law s n;
      let ks = K.set (PG.sodh_policy.B.ideal n (H.level h)) (PG.sodh_policy.B.pattern n)
        (PG.sodh_policy.B.mapping n) level h honest key (s.B.stores n) in
      assert (core_step p (B.Set n level h honest key) s == D.map (B.lift_store s n) ks);
      assert (core_step p (B.Set n level h honest key) (pi s) == D.map (B.lift_store (pi s) n) ks);
      D.expect_map ks (B.lift_store s n) (fun x -> test (P.result pi x));
      D.expect_map ks (B.lift_store (pi s) n) test;
      let per (o:E.result (H.handle & K.state n))
        : Lemma (test (P.result pi (B.lift_store s n o)) == test (B.lift_store (pi s) n o))
        = match o with E.Win -> () | E.Normal (_,next) -> replace_law s n next in
      FStar.Classical.forall_intro per;
      D.expect_ext ks (fun o -> test (P.result pi (B.lift_store s n o)))
        (fun o -> test (B.lift_store (pi s) n o))

let other_run (#a:Type0) (p:C.primitives) (pi:B.state -> B.state)
  (stores_law:(s:B.state -> n:name{n <> DH} -> Lemma ((pi s).B.stores n == s.B.stores n)))
  (replace_law:(s:B.state -> n:name{n <> DH} -> next:K.state n ->
    Lemma (pi (B.replace s n next) == B.replace (pi s) n next)))
  (code:O.code B.request B.response a) (s:B.state) (test:E.result (a & B.state) -> Tot real)
  : Lemma (requires A.uses code other_allowed)
      (ensures D.expect (E.run code (core_step p) s) (fun x -> test (P.result pi x)) ==
        D.expect (E.run code (core_step p) (pi s)) test)
  = A.run_projection code other_allowed (core_step p) (core_step p) pi
      (other_law p pi stores_law replace_law) s test

(* The renaming projection. *)
let proj_stores (f:secret -> secret) (crypto:C.table) (s:B.state) (n:name{n <> DH})
  : Lemma ((Rep.proj f crypto s).B.stores n == s.B.stores n)
  = Rep.fix_stores f s n

let proj_replace (f:secret -> secret) (crypto:C.table) (s:B.state) (n:name{n <> DH}) (next:K.state n)
  : Lemma (Rep.proj f crypto (B.replace s n next) == B.replace (Rep.proj f crypto s) n next)
  = Rep.fix_replace_other f s n next;
    Rep.replace_crypto (Rep.fix f s) crypto n next

let proj_run (#a:Type0) (p:C.primitives) (f:secret -> secret) (crypto:C.table)
  (code:O.code B.request B.response a) (s:B.state) (test:E.result (a & B.state) -> Tot real)
  : Lemma (requires A.uses code other_allowed)
      (ensures D.expect (E.run code (core_step p) s) (fun x -> test (P.result (Rep.proj f crypto) x)) ==
        D.expect (E.run code (core_step p) (Rep.proj f crypto s)) test)
  = other_run p (Rep.proj f crypto) (proj_stores f crypto) (proj_replace f crypto) code s test

(* The local requests of the SODH game use only other stores. *)
let uses_salt_read (h:TLS.HybridSODHRecord.hybrid) (ml:nat) (bit:bool) (q:PG.sodh_request)
  : Lemma (requires PG.RegisterSalt? q \/ PG.ReadHS? q)
      (ensures A.uses (PG.sodh_implementation (TLS.HybridSODHRecord.record h) ml bit q) other_allowed)
  = ()
