module TLS.HybridTransfer

(* Transfer of Core games between two DH records.

   The generic hybrid record [TLS.HybridSODHRecord.record h] needs an
   infinite codec, while a deployed byte-level record [db] has finitely many
   shares of each width, so the two cannot be equal.  This module proves that
   they are nevertheless observationally equivalent once the adversary is
   wrapped by a [filter] that turns into [Fail] exactly the DH requests that
   the byte-level record rejects:

     observe db a  ==  observe dh (link a (filter gt))

   (for Core games, [core_transfer], and for the transcript-checked TLS
   games of [TLS.Check], [check_transfer]).

   The side conditions ([correspond db dh gt good]) are per DH request:
   - a passing [Generate g] samples equivalent exponent distributions and
     yields the same share and origin on the support of [dh]'s sampler, and
     the stored (share, exponent) pairs satisfy [good];
   - a rejected [Generate g] never passes [db]'s origin check;
   - a passing [Combine x y] with a [good] stored exponent e for x sees the
     same group test, and, when the groups agree, the same value
     [shared e y] and (for [good] y) the same trust bit;
   - a rejected [Combine x y] with a [good] exponent for x fails [db]'s
     group test.
   The coupled runs keep the exponent table in the invariant
   "every stored (x, e) is [good]". *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module A = SSProve.Access
module Hoare = SSProve.Hoare
module IE = SSProve.InvariantEquivalence
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module PA = TLS.PrimitiveAccess

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* ---------------------------------------------------------------------- *)
(* The filter.                                                              *)

noeq type gate = {
  gen_ok:nat -> bool;
  comb_ok:nat -> nat -> bool
}

let passes (gt:gate) (q:Core.request) : bool =
  match q with
  | Core.Generate g -> gt.gen_ok g
  | Core.Combine x y -> gt.comb_ok x y
  | _ -> true

let filter (gt:gate) (q:Core.request) : O.code Core.request Core.response (Core.response q) =
  if passes gt q then O.invoke q else O.Fail

(* ---------------------------------------------------------------------- *)
(* Side conditions.                                                         *)

let inv (good:nat -> nat -> prop) (s:B.state) : prop =
  forall (x:nat). match s.B.exponents x with None -> True | Some e -> good x e

let gen_match (db dh:Core.dh) (good:nat -> nat -> prop) (g:nat) : prop =
  D.equivalent (db.Core.sample_exponent g) (dh.Core.sample_exponent g) /\
  D.supported (dh.Core.sample_exponent g) (fun e ->
    db.Core.public_share g e == dh.Core.public_share g e /\
    db.Core.origin (dh.Core.public_share g e) == dh.Core.origin (dh.Core.public_share g e) /\
    (dh.Core.origin (dh.Core.public_share g e) == g ==> good (dh.Core.public_share g e) e))

let gen_reject (db:Core.dh) (g:nat) : prop =
  D.supported (db.Core.sample_exponent g) (fun e -> db.Core.origin (db.Core.public_share g e) <> g)

let comb_match (db dh:Core.dh) (good:nat -> nat -> prop) (x y:nat) : prop =
  forall (e:nat). good x e ==>
    ((db.Core.group x = db.Core.group y) == (dh.Core.group x = dh.Core.group y)) /\
    (db.Core.group x = db.Core.group y ==>
      db.Core.shared e y == dh.Core.shared e y /\
      (forall (e':nat). good y e' ==> db.Core.trusted x y == dh.Core.trusted x y))

let comb_reject (db:Core.dh) (good:nat -> nat -> prop) (x y:nat) : prop =
  forall (e:nat). good x e ==> db.Core.group x <> db.Core.group y

let correspond (db dh:Core.dh) (gt:gate) (good:nat -> nat -> prop) : prop =
  (forall (g:nat). (gt.gen_ok g ==> gen_match db dh good g) /\
    (not (gt.gen_ok g) ==> gen_reject db g)) /\
  (forall (x y:nat). (gt.comb_ok x y ==> comb_match db dh good x y) /\
    (not (gt.comb_ok x y) ==> comb_reject db good x y))

(* ---------------------------------------------------------------------- *)
(* Requests other than WriteExponent keep the exponent table.               *)

let no_write (q:B.request) : bool = not (B.WriteExponent? q)

let same_exp (#a:Type0) (s:B.state) (z:E.result (a & B.state)) : prop =
  match z with E.Win -> True | E.Normal vs -> (snd vs).B.exponents == s.B.exponents

let step_frame (p:C.primitives) (policy:B.policy) (q:B.request) (s:B.state)
  : Lemma (requires no_write q) (ensures D.supported (B.step p policy q s) (same_exp s))
  = match q with
    | B.Get n h ->
      D.supported_all (K.get h (s.B.stores n)) (fun v -> same_exp s (E.Normal (v,s)));
      D.supported_map (K.get h (s.B.stores n)) (fun v -> E.Normal (v,s)) (same_exp s)
    | B.Set n level h honest key ->
      B.set_step p policy n level h honest key s;
      let d = K.set (policy.B.ideal n (H.level h)) (policy.B.pattern n)
        (policy.B.mapping n) level h honest key (s.B.stores n) in
      D.supported_all d (fun z -> same_exp s (B.lift_store s n z));
      D.supported_map d (B.lift_store s n) (same_exp s)
    | B.QueryLog _ _ -> ()
    | B.Unique n h honest key -> ()
    | B.Eval x -> ()
    | B.ReadExponent _ -> ()

let step_inv (p:C.primitives) (policy:B.policy) (good:nat -> nat -> prop)
  (q:B.request{no_write q}) (s:B.state{inv good s})
  : Lemma (D.supported (B.step p policy q s) (Hoare.outcome (fun _ next -> inv good next)))
  = step_frame p policy q s;
    D.supported_mono (B.step p policy q s) (same_exp s)
      (Hoare.outcome (fun _ next -> inv good next))

let run_inv (#a:Type0) (p:C.primitives) (policy:B.policy) (good:nat -> nat -> prop)
  (c:O.code B.request B.response a) (s:B.state)
  : Lemma (requires A.uses c no_write /\ inv good s)
      (ensures D.supported (E.run c (B.step p policy) s) (Hoare.outcome (fun _ next -> inv good next)))
  = Hoare.access_invariant c no_write (B.step p policy) (inv good) (step_inv p policy good) s;
    Hoare.sound c (B.step p policy) (fun _ next -> inv good next) s

(* ---------------------------------------------------------------------- *)
(* Every request other than Generate is write-free.                         *)

let extract_uses (rd:bool) (ml:nat) (n:name) (l r:H.handle)
  : Lemma (A.uses (Core.extract rd ml n l r) no_write)
  = let h = H.Extract n l r in
    if not (H.valid h) || H.level h > ml then ()
    else match H.algorithm h with
      | None -> ()
      | Some a -> PA.extract_body_access_generic no_write rd n a h l r

let expand_uses (ml:nat) (n:name) (parent:H.handle) (resuming:bool) (args:bytes)
  : Lemma (A.uses (Core.expand ml n parent resuming args) no_write)
  = match Core.label n resuming with
    | None -> ()
    | Some label ->
      let h = H.Expand n label parent args in
      if not (H.valid h) || H.level h > ml then ()
      else match H.algorithm h with
        | None -> ()
        | Some a -> PA.expand_body_access_generic no_write n a h parent label args

let impl_uses (dh:Core.dh) (rd:bool) (ml:nat) (q:Core.request)
  : Lemma (requires not (Core.Generate? q))
      (ensures A.uses (Core.implementation dh rd ml q) no_write)
  = match q with
    | Core.Register _ _ _ _ -> ()
    | Core.Combine x y -> PA.combine_access_generic no_write dh x y
    | Core.GetOutput _ -> ()
    | Core.Extract n l r -> extract_uses rd ml n l r
    | Core.Expand n parent resuming args -> expand_uses ml n parent resuming args

(* Requests other than Generate and Combine do not depend on the record. *)
let impl_indep (db dh:Core.dh) (rd:bool) (ml:nat) (q:Core.request)
  : Lemma (requires not (Core.Generate? q) /\ not (Core.Combine? q))
      (ensures Core.implementation db rd ml q == Core.implementation dh rd ml q)
  = match q with
    | Core.Register _ _ _ _ | Core.GetOutput _ | Core.Extract _ _ _ | Core.Expand _ _ _ _ -> ()

(* ---------------------------------------------------------------------- *)
(* Generate.                                                                *)

let write (st:B.state) (x e:nat) : B.state =
  {st with B.exponents=(fun other -> if other = x then Some e else st.B.exponents other)}

let gen_cont (dh:Core.dh) (g:nat) (e:nat) : O.code B.request B.response nat =
  if dh.Core.origin (dh.Core.public_share g e) <> g then O.Fail
  else O.Call (B.WriteExponent (dh.Core.public_share g e) e) (fun _ -> O.Ret (dh.Core.public_share g e))

let generate_eq (dh:Core.dh) (g:nat)
  : Lemma (Core.generate dh g ==
      O.bind #B.request #B.response #nat #nat (O.sample (dh.Core.sample_exponent g)) (gen_cont dh g))
  = assert (Core.generate dh g ==
      O.bind #B.request #B.response #nat #nat (O.sample (dh.Core.sample_exponent g)) (gen_cont dh g))
      by (FStar.Tactics.norm [delta_only [`%Core.generate; `%gen_cont]]; FStar.Tactics.trefl ())

let gen_cont_run (p:C.primitives) (policy:B.policy) (dh:Core.dh) (g e:nat) (st:B.state)
  : Lemma (E.run (gen_cont dh g e) (B.step p policy) st ==
      (if dh.Core.origin (dh.Core.public_share g e) <> g then D.Abort
       else D.Return (E.Normal (dh.Core.public_share g e, write st (dh.Core.public_share g e) e))))
  = if dh.Core.origin (dh.Core.public_share g e) <> g then ()
    else begin
      let x = dh.Core.public_share g e in
      B.write_exponent_step p policy x e st;
      E.call_normal (B.WriteExponent x e) (fun _ -> O.Ret #B.request #B.response x)
        (B.step p policy) st (write st x e) ()
    end

let expect_zero (#a:Type0) (d:D.dist a) (f:a -> Tot real)
  : Lemma (requires D.supported d (fun x -> f x == 0.0R)) (ensures D.expect d f == 0.0R)
  = D.supported_mono d (fun x -> f x == 0.0R) (fun x -> f x == 0.0R *. f x);
    D.expect_supported_ext d f (fun x -> 0.0R *. f x);
    D.expect_scale d 0.0R f

let gen_law (p:C.primitives) (policy:B.policy) (db dh:Core.dh) (good:nat -> nat -> prop)
  (g:nat) (st:B.state) (test:E.result (nat & B.state) -> Tot real)
  : Lemma (requires gen_match db dh good g)
      (ensures D.expect (E.run (Core.generate db g) (B.step p policy) st) test ==
               D.expect (E.run (Core.generate dh g) (B.step p policy) st) test)
  = generate_eq db g; generate_eq dh g;
    let step = B.step p policy in
    E.run_sample_bind (db.Core.sample_exponent g) (gen_cont db g) step st test;
    E.run_sample_bind (dh.Core.sample_exponent g) (gen_cont dh g) step st test;
    let f (e:nat) : real = D.expect (E.run (gen_cont db g e) step st) test in
    let f' (e:nat) : real = D.expect (E.run (gen_cont dh g e) step st) test in
    assert (D.expect (db.Core.sample_exponent g) f == D.expect (dh.Core.sample_exponent g) f);
    let per (e:nat) : Lemma
        (requires db.Core.public_share g e == dh.Core.public_share g e /\
          db.Core.origin (dh.Core.public_share g e) == dh.Core.origin (dh.Core.public_share g e))
        (ensures f e == f' e)
      = gen_cont_run p policy db g e st; gen_cont_run p policy dh g e st in
    FStar.Classical.forall_intro (FStar.Classical.move_requires per);
    D.supported_mono (dh.Core.sample_exponent g)
      (fun e -> db.Core.public_share g e == dh.Core.public_share g e /\
        db.Core.origin (dh.Core.public_share g e) == dh.Core.origin (dh.Core.public_share g e) /\
        (dh.Core.origin (dh.Core.public_share g e) == g ==> good (dh.Core.public_share g e) e))
      (fun e -> f e == f' e);
    D.expect_supported_ext (dh.Core.sample_exponent g) f f'

let gen_zero (p:C.primitives) (policy:B.policy) (db:Core.dh)
  (g:nat) (st:B.state) (test:E.result (nat & B.state) -> Tot real)
  : Lemma (requires gen_reject db g)
      (ensures D.expect (E.run (Core.generate db g) (B.step p policy) st) test == 0.0R)
  = generate_eq db g;
    let step = B.step p policy in
    E.run_sample_bind (db.Core.sample_exponent g) (gen_cont db g) step st test;
    let f (e:nat) : real = D.expect (E.run (gen_cont db g e) step st) test in
    let per (e:nat) : Lemma (requires db.Core.origin (db.Core.public_share g e) <> g) (ensures f e == 0.0R)
      = gen_cont_run p policy db g e st in
    FStar.Classical.forall_intro (FStar.Classical.move_requires per);
    D.supported_mono (db.Core.sample_exponent g)
      (fun e -> db.Core.origin (db.Core.public_share g e) <> g) (fun e -> f e == 0.0R);
    expect_zero (db.Core.sample_exponent g) f

let gen_preserves (p:C.primitives) (policy:B.policy) (db dh:Core.dh) (good:nat -> nat -> prop)
  (g:nat) (st:B.state)
  : Lemma (requires gen_match db dh good g /\ inv good st)
      (ensures D.supported (E.run (Core.generate dh g) (B.step p policy) st)
        (Hoare.outcome (fun _ next -> inv good next)))
  = generate_eq dh g;
    let step = B.step p policy in
    let d = dh.Core.sample_exponent g in
    let ok (e:nat) : prop =
      dh.Core.origin (dh.Core.public_share g e) == g ==> good (dh.Core.public_share g e) e in
    let post (_:nat) (next:B.state) : prop = inv good next in
    let middle (e:nat) (next:B.state) : prop = next == st /\ ok e in
    D.supported_mono d
      (fun e -> db.Core.public_share g e == dh.Core.public_share g e /\
        db.Core.origin (dh.Core.public_share g e) == dh.Core.origin (dh.Core.public_share g e) /\
        (dh.Core.origin (dh.Core.public_share g e) == g ==> good (dh.Core.public_share g e) e))
      (fun e -> middle e st);
    Hoare.sample #B.request #nat #B.state #B.response d step middle st;
    let law (e:nat) (next:B.state{middle e next}) : Lemma (Hoare.wp (gen_cont dh g e) step post next)
      = gen_cont_run p policy dh g e next;
        if dh.Core.origin (dh.Core.public_share g e) <> g then ()
        else begin
          let x = dh.Core.public_share g e in
          B.write_exponent_step p policy x e next;
          Hoare.call #B.request #nat #B.state #B.response (B.WriteExponent x e)
            (fun _ -> O.Ret x) step (fun _ n -> n == write next x e) post next
        end in
    Hoare.bind_rule (O.sample d) (gen_cont dh g) step middle post law st;
    Hoare.sound (Core.generate dh g) step post st;
    D.supported_mono (E.run (Core.generate dh g) step st) (Hoare.outcome post)
      (Hoare.outcome (fun _ next -> inv good next))

(* ---------------------------------------------------------------------- *)
(* Combine.                                                                 *)

let comb_set (dh:Core.dh) (x y e:nat) (other:option nat) : O.code B.request B.response H.handle =
  O.invoke (B.Set DH None (H.dh_handle x y) (Some? other && dh.Core.trusted x y)
    {K.algorithm=None; K.value=dh.Core.shared e y})

let comb_inner (dh:Core.dh) (x y:nat) (exponent:option nat) : O.code B.request B.response H.handle =
  match exponent with
  | None -> O.Fail
  | Some e -> O.Call (B.ReadExponent y) (comb_set dh x y e)

let combine_eq (dh:Core.dh) (x y:nat)
  : Lemma (Core.combine dh x y ==
      (if dh.Core.group x <> dh.Core.group y then O.Fail
       else O.Call (B.ReadExponent x) (comb_inner dh x y)))
  = assert (Core.combine dh x y ==
      (if dh.Core.group x <> dh.Core.group y then O.Fail
       else O.Call (B.ReadExponent x) (comb_inner dh x y)))
      by (FStar.Tactics.norm [delta_only [`%Core.combine; `%comb_inner; `%comb_set]]; FStar.Tactics.trefl ())

let read_step (p:C.primitives) (policy:B.policy) (x:nat) (st:B.state)
  : Lemma (B.step p policy (B.ReadExponent x) st == D.Return (E.Normal (st.B.exponents x, st)))
  = assert (B.step p policy (B.ReadExponent x) st == D.Return (E.Normal (st.B.exponents x, st)))
      by (FStar.Tactics.trefl ())

let comb_request (dh:Core.dh) (x y e:nat) (st:B.state) : B.request =
  B.Set DH None (H.dh_handle x y) (Some? (st.B.exponents y) && dh.Core.trusted x y)
    {K.algorithm=None; K.value=dh.Core.shared e y}

let combine_run (p:C.primitives) (policy:B.policy) (dh:Core.dh) (x y:nat) (st:B.state)
  : Lemma (E.run (Core.combine dh x y) (B.step p policy) st ==
      (if dh.Core.group x <> dh.Core.group y then D.Abort
       else match st.B.exponents x with
         | None -> D.Abort
         | Some e -> B.step p policy (comb_request dh x y e st) st))
  = combine_eq dh x y;
    if dh.Core.group x <> dh.Core.group y then ()
    else begin
      let step = B.step p policy in
      read_step p policy x st;
      E.call_normal (B.ReadExponent x) (comb_inner dh x y) step st st (st.B.exponents x);
      match st.B.exponents x with
      | None -> ()
      | Some e ->
        read_step p policy y st;
        E.call_normal (B.ReadExponent y) (comb_set dh x y e) step st st (st.B.exponents y);
        E.run_invoke #B.request #B.state #B.response (comb_request dh x y e st) step st
    end

let comb_law (p:C.primitives) (policy:B.policy) (db dh:Core.dh) (good:nat -> nat -> prop)
  (x y:nat) (st:B.state)
  : Lemma (requires comb_match db dh good x y /\ inv good st)
      (ensures E.run (Core.combine db x y) (B.step p policy) st ==
               E.run (Core.combine dh x y) (B.step p policy) st)
  = combine_run p policy db x y st;
    combine_run p policy dh x y st;
    match st.B.exponents x with
    | None -> ()
    | Some e ->
      assert (good x e);
      if db.Core.group x = db.Core.group y then begin
        (match st.B.exponents y with
         | None -> ()
         | Some e' -> assert (good y e'));
        assert (comb_request db x y e st == comb_request dh x y e st)
      end

let comb_zero (p:C.primitives) (policy:B.policy) (db:Core.dh) (good:nat -> nat -> prop)
  (x y:nat) (st:B.state)
  : Lemma (requires comb_reject db good x y /\ inv good st)
      (ensures E.run (Core.combine db x y) (B.step p policy) st == D.Abort)
  = combine_run p policy db x y st;
    match st.B.exponents x with
    | None -> ()
    | Some e -> assert (good x e)

(* ---------------------------------------------------------------------- *)
(* Coupled handlers.                                                        *)

let base (p:C.primitives) (policy:B.policy) (dh:Core.dh) (rd:bool) (ml:nat)
  : E.handler Core.request Core.response B.state =
  fun q st -> E.run (Core.implementation dh rd ml q) (B.step p policy) st

let gated (p:C.primitives) (policy:B.policy) (dh:Core.dh) (rd:bool) (ml:nat) (gt:gate)
  : E.handler Core.request Core.response B.state =
  fun q st -> if passes gt q then base p policy dh rd ml q st else D.Abort

let impl_generate (dh:Core.dh) (rd:bool) (ml:nat) (g:nat)
  : Lemma (Core.implementation dh rd ml (Core.Generate g) == Core.generate dh g) = ()

let impl_combine (dh:Core.dh) (rd:bool) (ml:nat) (x y:nat)
  : Lemma (Core.implementation dh rd ml (Core.Combine x y) == Core.combine dh x y) = ()

let law (p:C.primitives) (policy:B.policy) (db dh:Core.dh) (rd:bool) (ml:nat)
  (gt:gate) (good:nat -> nat -> prop)
  (q:Core.request) (st:B.state)
  (test:E.result (Core.response q & B.state) -> Tot real)
  : Lemma (requires correspond db dh gt good /\ inv good st)
      (ensures D.expect (E.run (Core.implementation db rd ml q) (B.step p policy) st) test ==
               D.expect (gated p policy dh rd ml gt q st) test)
  = match q with
    | Core.Generate g ->
      impl_generate db rd ml g; impl_generate dh rd ml g;
      if gt.gen_ok g then gen_law p policy db dh good g st test
      else gen_zero p policy db g st test
    | Core.Combine x y ->
      impl_combine db rd ml x y; impl_combine dh rd ml x y;
      if gt.comb_ok x y then comb_law p policy db dh good x y st
      else comb_zero p policy db good x y st
    | _ -> impl_indep db dh rd ml q

let gated_generate (p:C.primitives) (policy:B.policy) (dh:Core.dh) (rd:bool) (ml:nat) (gt:gate)
  (g:nat) (st:B.state)
  : Lemma (requires gt.gen_ok g)
      (ensures gated p policy dh rd ml gt (Core.Generate g) st ==
               E.run (Core.generate dh g) (B.step p policy) st)
  = ()

let inv_out (good:nat -> nat -> prop) (#a:Type0) (x:E.result (a & B.state)) : prop =
  match x with E.Win -> True | E.Normal (_, next) -> inv good next

let preserves_out (p:C.primitives) (policy:B.policy) (db dh:Core.dh) (rd:bool) (ml:nat)
  (gt:gate) (good:nat -> nat -> prop)
  (q:Core.request) (st:B.state)
  : Lemma (requires correspond db dh gt good /\ inv good st)
      (ensures D.supported (gated p policy dh rd ml gt q st) (inv_out good #(Core.response q)))
  = if not (passes gt q) then ()
    else match q with
    | Core.Generate g ->
      gated_generate p policy dh rd ml gt g st;
      gen_preserves p policy db dh good g st;
      D.supported_mono (E.run (Core.generate dh g) (B.step p policy) st) (Hoare.outcome #nat #B.state (fun _ next -> inv good next)) (inv_out good #nat)
    | _ ->
      impl_uses dh rd ml q;
      run_inv p policy good (Core.implementation dh rd ml q) st;
      D.supported_mono (gated p policy dh rd ml gt q st) (Hoare.outcome #(Core.response q) #B.state (fun _ next -> inv good next)) (inv_out good #(Core.response q))

let preserves (p:C.primitives) (policy:B.policy) (db dh:Core.dh) (rd:bool) (ml:nat)
  (gt:gate) (good:nat -> nat -> prop)
  (q:Core.request) (st:B.state)
  : Lemma (requires correspond db dh gt good /\ inv good st)
      (ensures D.supported (gated p policy dh rd ml gt q st)
        (Hoare.outcome #(Core.response q) (fun _ next -> inv good next)))
  = preserves_out p policy db dh rd ml gt good q st;
    D.supported_mono (gated p policy dh rd ml gt q st) (inv_out good #(Core.response q))
      (Hoare.outcome #(Core.response q) (fun _ next -> inv good next))

(* The filtered adversary run against [dh] is the gated handler. *)
let filter_gated (p:C.primitives) (policy:B.policy) (dh:Core.dh) (rd:bool) (ml:nat) (gt:gate)
  (q:Core.request) (st:B.state) (test:E.result (Core.response q & B.state) -> Tot real)
  : Lemma (D.expect (E.run (O.link (filter gt q) (Core.implementation dh rd ml)) (B.step p policy) st) test ==
           D.expect (gated p policy dh rd ml gt q st) test)
  = E.run_link (filter gt q) (Core.implementation dh rd ml) (B.step p policy) st test;
    if passes gt q then
      E.run_invoke #Core.request #B.state #Core.response q (base p policy dh rd ml) st

let initial_inv (good:nat -> nat -> prop) : Lemma (inv good B.initial) = ()

let run_transfer (p:C.primitives) (policy:B.policy) (db dh:Core.dh) (rd:bool) (ml:nat)
  (gt:gate) (good:nat -> nat -> prop) (a:O.code Core.request Core.response bool)
  (test:E.result (bool & B.state) -> Tot real)
  : Lemma (requires correspond db dh gt good)
      (ensures D.expect (E.run (O.link a (Core.implementation db rd ml)) (B.step p policy) B.initial) test ==
               D.expect (E.run (O.link (O.link a (filter gt)) (Core.implementation dh rd ml))
                 (B.step p policy) B.initial) test)
  = let step = B.step p policy in
    let st = B.initial in
    let comp : E.handler Core.request Core.response B.state =
      fun q s -> E.run (O.link (filter gt q) (Core.implementation dh rd ml)) step s in
    initial_inv good;
    E.run_link a (Core.implementation db rd ml) step st test;
    assert (D.expect (E.run (O.link a (Core.implementation db rd ml)) step st) test ==
            D.expect (E.run a (fun q s -> E.run (Core.implementation db rd ml q) step s) st) test);
    A.run_link_composition a (filter gt) (Core.implementation dh rd ml) step st test;
    E.run_link a (fun q -> O.link (filter gt q) (Core.implementation dh rd ml)) step st test;
    assert (D.expect (E.run (O.link (O.link a (filter gt)) (Core.implementation dh rd ml)) step st) test ==
            D.expect (E.run a comp st) test);
    A.unrestricted a;
    A.run_congruence a (fun _ -> true) comp (gated p policy dh rd ml gt)
      (fun q s t -> filter_gated p policy dh rd ml gt q s t) st test;
    IE.run a (fun q s -> E.run (Core.implementation db rd ml q) step s) (gated p policy dh rd ml gt) (inv good)
      (fun q s -> preserves p policy db dh rd ml gt good q s)
      (fun q s t -> law p policy db dh rd ml gt good q s t) st test

(* Core-level transfer. *)
let core_transfer (p:C.primitives) (policy:B.policy) (db dh:Core.dh) (rd:bool) (ml:nat)
  (gt:gate) (good:nat -> nat -> prop) (a:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma (requires correspond db dh gt good)
      (ensures D.probability (Core.observe p db policy rd ml a on_win) (fun b -> b) ==
               D.probability (Core.observe p dh policy rd ml (O.link a (filter gt)) on_win) (fun b -> b))
  = let step = B.step p policy in
    let a' = O.link a (filter gt) in
    E.observe_return (O.link a (Core.implementation db rd ml)) step B.initial on_win;
    E.observe_return (O.link a' (Core.implementation dh rd ml)) step B.initial on_win;
    D.expect_map (E.run (O.link a (Core.implementation db rd ml)) step B.initial)
      (E.resolve on_win) (D.indicator (fun b -> b));
    D.expect_map (E.run (O.link a' (Core.implementation dh rd ml)) step B.initial)
      (E.resolve on_win) (D.indicator (fun b -> b));
    run_transfer p policy db dh rd ml gt good a (fun x -> D.indicator (fun b -> b) (E.resolve on_win x))

(* ---------------------------------------------------------------------- *)
(* Transcript-checked games: the filter commutes with the [TLS.Check] front, *)
(* whose checks only read outputs.                                          *)

module Chk = TLS.Check

let binder_uses (gt:gate) (parse:Chk.transcript) (parent:H.handle) (args:bytes)
  : Lemma (A.uses (Chk.check_binder parse parent args) (passes gt))
  = match Chk.early_secret parent, parse.Chk.binder args with
    | Some root, Some (prefix, binder) ->
      A.unrestricted (Chk.check_binder parse parent args)
    | _ -> ()

let authenticate_uses (gt:gate) (parse:Chk.transcript) (parent:H.handle) (args:bytes)
  : Lemma (A.uses (Chk.authenticate parse parent args) (passes gt))
  = match parse.Chk.mode args with
    | Some (Chk.WithoutPSK _) -> ()
    | Some Chk.WithPSK -> if Chk.uses_psk parent then binder_uses gt parse parent args
    | None -> ()

let check_uses (gt:gate) (parse:Chk.transcript) (n:name) (parent:H.handle) (resuming:bool) (args:bytes)
  : Lemma (A.uses (Chk.check parse n parent resuming args) (passes gt))
  = authenticate_uses gt parse parent args

let front_uses (gt:gate) (parse:Chk.transcript) (q:Core.request)
  : Lemma (requires passes gt q) (ensures A.uses (Chk.front parse q) (passes gt))
  = match q with
    | Core.Expand n parent resuming args ->
      check_uses gt parse n parent resuming args;
      A.bind #Core.request #unit #H.handle #Core.response (Chk.check parse n parent resuming args)
        (fun _ -> O.invoke (Core.Expand n parent resuming args)) (passes gt)
    | _ -> ()

let filter_pass (#s:Type0) (gt:gate) (h:E.handler Core.request Core.response s)
  (q:Core.request) (st:s)
  : Lemma (requires passes gt q) (ensures E.run (filter gt q) h st == h q st)
  = E.run_invoke #Core.request #s #Core.response q h st

let filter_fail (#s:Type0) (gt:gate) (h:E.handler Core.request Core.response s)
  (q:Core.request) (st:s)
  : Lemma (requires not (passes gt q)) (ensures E.run (filter gt q) h st == D.Abort)
  = ()

let front_other (parse:Chk.transcript) (q:Core.request)
  : Lemma (requires not (Core.Expand? q)) (ensures Chk.front parse q == O.invoke q)
  = match q with
    | Core.Register _ _ _ _ | Core.Generate _ | Core.Combine _ _ | Core.Extract _ _ _ | Core.GetOutput _ -> ()

let commute_request (#s:Type0) (gt:gate) (parse:Chk.transcript)
  (h:E.handler Core.request Core.response s)
  (q:Core.request) (st:s) (test:E.result (Core.response q & s) -> Tot real)
  : Lemma (D.expect (E.run (Chk.front parse q) (fun c t -> E.run (filter gt c) h t) st) test ==
           D.expect (E.run (filter gt q) (fun c t -> E.run (Chk.front parse c) h t) st) test)
  = if passes gt q then begin
      filter_pass gt (fun c t -> E.run (Chk.front parse c) h t) q st;
      front_uses gt parse q;
      A.run_congruence (Chk.front parse q) (passes gt)
        (fun c t -> E.run (filter gt c) h t) h
        (fun c t tst -> filter_pass gt h c t) st test
    end
    else begin
      front_other parse q;
      E.run_invoke #Core.request #s #Core.response q (fun c t -> E.run (filter gt c) h t) st
    end

let commute (#s:Type0) (gt:gate) (parse:Chk.transcript)
  (a:O.code Core.request Core.response bool)
  (h:E.handler Core.request Core.response s) (st:s) (test:E.result (bool & s) -> Tot real)
  : Lemma (D.expect (E.run (O.link (O.link a (Chk.front parse)) (filter gt)) h st) test ==
           D.expect (E.run (O.link (O.link a (filter gt)) (Chk.front parse)) h st) test)
  = E.run_link (O.link a (Chk.front parse)) (filter gt) h st test;
    E.run_link a (Chk.front parse) (fun c t -> E.run (filter gt c) h t) st test;
    E.run_link (O.link a (filter gt)) (Chk.front parse) h st test;
    E.run_link a (filter gt) (fun c t -> E.run (Chk.front parse c) h t) st test;
    A.unrestricted a;
    A.run_congruence a (fun _ -> true)
      (fun c t -> E.run (Chk.front parse c) (fun c' t' -> E.run (filter gt c') h t') t)
      (fun c t -> E.run (filter gt c) (fun c' t' -> E.run (Chk.front parse c') h t') t)
      (fun c t tst -> commute_request gt parse h c t tst) st test

let commute_probability (p:C.primitives) (policy:B.policy) (dh:Core.dh) (rd:bool) (ml:nat)
  (gt:gate) (parse:Chk.transcript) (a:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma (D.probability (Core.observe p dh policy rd ml (O.link (O.link a (Chk.front parse)) (filter gt)) on_win) (fun b -> b) ==
           D.probability (Core.observe p dh policy rd ml (O.link (O.link a (filter gt)) (Chk.front parse)) on_win) (fun b -> b))
  = let step = B.step p policy in
    let a1 = O.link (O.link a (Chk.front parse)) (filter gt) in
    let a2 = O.link (O.link a (filter gt)) (Chk.front parse) in
    let test (x:E.result (bool & B.state)) : real = D.indicator (fun b -> b) (E.resolve on_win x) in
    E.observe_return (O.link a1 (Core.implementation dh rd ml)) step B.initial on_win;
    E.observe_return (O.link a2 (Core.implementation dh rd ml)) step B.initial on_win;
    D.expect_map (E.run (O.link a1 (Core.implementation dh rd ml)) step B.initial)
      (E.resolve on_win) (D.indicator (fun b -> b));
    D.expect_map (E.run (O.link a2 (Core.implementation dh rd ml)) step B.initial)
      (E.resolve on_win) (D.indicator (fun b -> b));
    E.run_link a1 (Core.implementation dh rd ml) step B.initial test;
    E.run_link a2 (Core.implementation dh rd ml) step B.initial test;
    commute gt parse a (fun x s -> E.run (Core.implementation dh rd ml x) step s) B.initial test

(* Check-level transfer. *)
let check_transfer (p:C.primitives) (parse:Chk.transcript) (policy:B.policy) (db dh:Core.dh)
  (rd:bool) (ml:nat) (gt:gate) (good:nat -> nat -> prop)
  (a:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma (requires correspond db dh gt good)
      (ensures D.probability (Chk.observe p parse db policy rd ml a on_win) (fun b -> b) ==
               D.probability (Chk.observe p parse dh policy rd ml (O.link a (filter gt)) on_win) (fun b -> b))
  = Chk.front_probability p policy parse db rd ml a on_win;
    core_transfer p policy db dh rd ml gt good (O.link a (Chk.front parse)) on_win;
    commute_probability p policy dh rd ml gt parse a on_win;
    Chk.front_probability p policy parse dh rd ml (O.link a (filter gt)) on_win

(* The filter makes at most one query per adversary query. *)
let filter_bounded (gt:gate) (a:O.code Core.request Core.response bool) (n:nat)
  : Lemma (requires SSProve.QueryBound.bounded a n)
      (ensures SSProve.QueryBound.bounded (O.link a (filter gt)) n)
  = let per (q:Core.request) : Lemma (SSProve.QueryBound.bounded (filter gt q) 1)
      = if passes gt q then SSProve.QueryBound.invoke #Core.request #Core.response q in
    FStar.Classical.forall_intro per;
    SSProve.QueryBound.link a (filter gt) n 1
