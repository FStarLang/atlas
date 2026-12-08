module TLS.HybridSODHSimLaw

(* Per-request simulation laws for the IND-CCA reduction of the hybrid SODH
   game: the simulator TLS.HybridSODHSim, run against the checked real CCA
   game [KG.cca_checked], projects onto the Checked SODH game of
   TLS.HybridSODHCorrectness. *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module P = SSProve.Projection
module A = SSProve.Access
module X = SSProve.Context
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module KG = TLS.KEMGames
module R = TLS.HybridSODHRecord
module HC = TLS.HybridSODHCorrectness
module PJ = TLS.HybridSODHProjection
module F = SSProve.Function
open TLS.HybridSODHSim
open FStar.Real
module S = TLS.HybridSODHSim

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* ---------------------------------------------------------------------- *)
(* Exponent-free Core code.                                                 *)

let uses_extract_body (r:bool) (n:name) (a:hash_algorithm) (h left right:H.handle)
  : Lemma (A.uses (Core.extract_body_with_randomization r n a h left right) PJ.frame_allowed)
  = let inner (stored1 stored2:K.tagged & bool) (computed:secret)
      : Lemma (A.uses (O.bind #B.request #B.response #secret #H.handle
          (O.sample (if r && snd stored2 then uniform (width a) else D.Return computed))
          (fun key -> O.invoke (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
            {K.algorithm=Some a; K.value=key}))) PJ.frame_allowed)
      = A.sample #B.request #secret #B.response
          (if r && snd stored2 then uniform (width a) else D.Return computed) PJ.frame_allowed;
        A.bind #B.request #secret #H.handle #B.response
          (O.sample (if r && snd stored2 then uniform (width a) else D.Return computed))
          (fun key -> O.invoke (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
            {K.algorithm=Some a; K.value=key})) PJ.frame_allowed in
    let l2 (stored1 stored2:K.tagged & bool)
      : Lemma (A.uses (O.Call #B.request #B.response #H.handle
          (B.Eval (C.ExtractInput a (fst stored1).value (fst stored2).value)) (fun computed ->
            O.bind #B.request #B.response #secret #H.handle
              (O.sample (if r && snd stored2 then uniform (width a) else D.Return computed))
              (fun key -> O.invoke (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
                {K.algorithm=Some a; K.value=key})))) PJ.frame_allowed)
      = A.call #B.request #H.handle #B.response
          (B.Eval (C.ExtractInput a (fst stored1).value (fst stored2).value)) (fun computed ->
            O.bind #B.request #B.response #secret #H.handle
              (O.sample (if r && snd stored2 then uniform (width a) else D.Return computed))
              (fun key -> O.invoke (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
                {K.algorithm=Some a; K.value=key}))) PJ.frame_allowed (inner stored1 stored2) in
    let l1 (stored1:K.tagged & bool)
      : Lemma (A.uses (O.Call #B.request #B.response #H.handle (B.Get (H.name_of right) right)
          (fun (stored2:K.tagged & bool) ->
          O.Call (B.Eval (C.ExtractInput a (fst stored1).value (fst stored2).value)) (fun computed ->
            O.bind #B.request #B.response #secret #H.handle
              (O.sample (if r && snd stored2 then uniform (width a) else D.Return computed))
              (fun key -> O.invoke (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
                {K.algorithm=Some a; K.value=key}))))) PJ.frame_allowed)
      = A.call #B.request #H.handle #B.response (B.Get (H.name_of right) right)
          (fun (stored2:K.tagged & bool) ->
          O.Call (B.Eval (C.ExtractInput a (fst stored1).value (fst stored2).value)) (fun computed ->
            O.bind #B.request #B.response #secret #H.handle
              (O.sample (if r && snd stored2 then uniform (width a) else D.Return computed))
              (fun key -> O.invoke (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
                {K.algorithm=Some a; K.value=key})))) PJ.frame_allowed (l2 stored1) in
    A.call #B.request #H.handle #B.response (B.Get (H.name_of left) left)
      (fun (stored1:K.tagged & bool) ->
        O.Call #B.request #B.response #H.handle (B.Get (H.name_of right) right)
          (fun (stored2:K.tagged & bool) ->
          O.Call (B.Eval (C.ExtractInput a (fst stored1).value (fst stored2).value)) (fun computed ->
            O.bind #B.request #B.response #secret #H.handle
              (O.sample (if r && snd stored2 then uniform (width a) else D.Return computed))
              (fun key -> O.invoke (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
                {K.algorithm=Some a; K.value=key})))))
      PJ.frame_allowed l1

let uses_local (h:R.hybrid) (ml:nat) (bit:bool) (q:PG.sodh_request)
  : Lemma (requires not (PG.GenerateDH? q) /\ not (PG.CombineDH? q))
      (ensures A.uses (PG.sodh_implementation (R.record h) ml bit q) PJ.frame_allowed)
  = match q with
    | PG.RegisterSalt _ _ _ | PG.ReadHS _ -> ()
    | PG.ExtractHS left right ->
      let hd = H.Extract HS left right in
      if not (H.valid hd) || H.level hd > ml then ()
      else match H.algorithm hd with
        | None -> ()
        | Some a -> uses_extract_body (bit && HS = HS) HS a hd left right

let uses_set_dh (h:R.hybrid) (x y:nat) (t:ktable) (value:secret)
  : Lemma (A.uses (set_dh h x y t value) PJ.frame_allowed)
  = ()

(* ---------------------------------------------------------------------- *)
(* The two handlers.                                                        *)

unfold let right (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  : E.handler PG.sodh_request PG.sodh_response (local & KG.cca_state) =
  X.interpret (sim p h ml bit) (KG.cca_checked h.R.kem)

unfold let left (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool)
  : E.handler PG.sodh_request PG.sodh_response B.state =
  HC.lifted p (HC.checked_implementation h ml bit)

let law_type (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool) (q:PG.sodh_request)
  (y:local & KG.cca_state) (big:E.result (PG.sodh_response q & (local & KG.cca_state)) -> Tot real)
  (test:E.result (PG.sodh_response q & B.state) -> Tot real) : prop =
  D.expect (right p h ml bit q y) big == D.expect (left p h ml bit q (project h y)) test

let merged (#a #lo #ex:Type0) (big:E.result (a & (lo & ex)) -> Tot real)
  (x:E.result (E.result (a & lo) & ex)) : real = big (X.merge x)

(* The right handler, unfolded. *)
let right_expect (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool) (q:PG.sodh_request)
  (y:local & KG.cca_state) (big:E.result (PG.sodh_response q & (local & KG.cca_state)) -> Tot real)
  : Lemma (D.expect (right p h ml bit q y) big ==
      D.expect (E.run (sim p h ml bit q (fst y)) (KG.cca_checked h.R.kem) (snd y)) (merged big))
  = D.expect_map (E.run (sim p h ml bit q (fst y)) (KG.cca_checked h.R.kem) (snd y)) X.merge big;
    D.expect_ext (E.run (sim p h ml bit q (fst y)) (KG.cca_checked h.R.kem) (snd y))
      (fun x -> big (X.merge x)) (merged big)

(* ---------------------------------------------------------------------- *)
(* Local requests.                                                          *)

let local_law (#a:Type0) (p:C.primitives) (h:R.hybrid)
  (code:O.code B.request B.response a) (l:local) (users:KG.cca_state)
  (big:E.result (a & (local & KG.cca_state)) -> Tot real)
  (test:E.result (a & B.state) -> Tot real)
  : Lemma
      (requires inv h (l,users) /\ A.uses code PJ.frame_allowed /\
        PJ.agrees (inv h) (project h) big test)
      (ensures
        D.expect (E.run (local_run p code l) (KG.cca_checked h.R.kem) users) (fun x -> big (X.merge x)) ==
        D.expect (E.run code (HC.core_step p) (project h (l,users))) test)
  =     X.sample_sound (D.map (lift l.ltable) (E.run code (HC.core_step p) l.lst)) (KG.cca_checked h.R.kem) users big;
    let g = fun (x:E.result (a & local)) -> match x with
      | E.Win -> big E.Win
      | E.Normal (value,next) -> big (E.Normal (value,(next,users))) in
    assert (local_run p code l == O.sample (D.map (lift l.ltable) (E.run code (HC.core_step p) l.lst)));
    assert (D.expect (E.run (local_run p code l) (KG.cca_checked h.R.kem) users) (fun x -> big (X.merge x)) ==
      D.expect (D.map (lift l.ltable) (E.run code (HC.core_step p) l.lst)) g);
    D.expect_map (E.run code (HC.core_step p) l.lst) (lift l.ltable) g;
    let per (r:E.result (a & B.state))
      : Lemma (g (lift l.ltable r) == test (P.result (PJ.set_exp (exps h users l.ltable)) r))
      = match r with
        | E.Win -> ()
        | E.Normal (v,st) ->
          let l' = {lst=st; ltable=l.ltable} in
          assert (inv h (l',users));
          assert (PJ.post_inv (inv h) (E.Normal #(a & (local & KG.cca_state)) (v,(l',users)))) in
    FStar.Classical.forall_intro per;
    D.expect_ext (E.run code (HC.core_step p) l.lst) (fun r -> g (lift l.ltable r)) (fun r -> test (P.result (PJ.set_exp (exps h users l.ltable)) r));
    assert (D.expect (E.run (local_run p code l) (KG.cca_checked h.R.kem) users) (fun x -> big (X.merge x)) ==
      D.expect (E.run code (HC.core_step p) l.lst) (fun r -> test (P.result (PJ.set_exp (exps h users l.ltable)) r)));
    PJ.frame_run p PG.sodh_policy (exps h users l.ltable) code l.lst test;
    assert (project h (l,users) == PJ.set_exp (exps h users l.ltable) l.lst)

(* ---------------------------------------------------------------------- *)
(* Combine.                                                                 *)

let decaps_step (k:KG.kem) (users:KG.cca_state) (i ct:nat) (u:KG.user)
  : Lemma (requires KG.get users i == Some u /\ not (KG.refused_ct ct u.KG.challenges))
      (ensures KG.cca_checked k (KG.Decaps i ct) users ==
        D.Return (E.Normal (Some (k.KG.decaps u.KG.seed ct),users)))
  = ()

let sim_value_run (h:R.hybrid) (l:local) (users:KG.cca_state) (x y:nat) (ke:kexp)
  : Lemma
      (requires inv h (l,users) /\ lookup x l.ltable == Some ke /\ R.group h x == R.group h y)
      (ensures E.run (sim_value h ke y l.ltable) (KG.cca_checked h.R.kem) users ==
        D.Return (E.Normal (Some (R.shared h (S.real h users ke) y),users)))
  = let c = h.R.codec in
    lookup_ok h users l.ltable x;
    match ke with
    | KPlain _ -> ()
    | KInit i _ cs ->
      let Some u = KG.get users i in
      if c.R.role y = R.Resp then begin
        let ct = c.R.resp_ct y in
        let xv = h.R.classical.R.cshared cs (c.R.resp_cpub y) in
        find_challenge_ok h users l.ltable i ct;
        match find_challenge i ct l.ltable with
        | Some _ -> ()
        | None ->
          assert (not (refused users i ct));
          decaps_step h.R.kem users i ct u;
          E.call_normal (KG.Decaps i ct) (decaps_cont xv) (KG.cca_checked h.R.kem) users users
            (Some (h.R.kem.KG.decaps u.KG.seed ct))
      end
    | KResp i j _ _ _ ->
      let Some u = KG.get users i in
      let Some ch = KG.get u.KG.challenges j in
      if c.R.role y = R.Init then assert (y == c.R.resp_init x)

let read_run (#a:Type0) (p:C.primitives) (x:nat) (k:option nat -> O.code B.request B.response a)
  (s:B.state) (f:E.result (a & B.state) -> Tot real)
  : Lemma (D.expect (E.run (O.Call (B.ReadExponent x) k) (HC.core_step p) s) f ==
           D.expect (E.run (k (s.B.exponents x)) (HC.core_step p) s) f)
  = assert (E.run (O.Call (B.ReadExponent x) k) (HC.core_step p) s ==
      E.bind (HC.core_step p (B.ReadExponent x) s) (fun vs -> E.run (k (fst vs)) (HC.core_step p) (snd vs)))
      by (FStar.Tactics.trefl ());
    assert_norm (HC.core_step p (B.ReadExponent x) s == D.Return (E.Normal (s.B.exponents x, s)));
    E.expect_bind (HC.core_step p (B.ReadExponent x) s)
      (fun vs -> E.run (k (fst vs)) (HC.core_step p) (snd vs)) f

let set_value (h:R.hybrid) (x y:nat) (honest:bool) (value:secret) : O.code B.request B.response H.handle =
  O.invoke #B.request #B.response
    (B.Set DH None (H.dh_handle x y) (honest && R.trusted h x y) {K.algorithm=None; K.value=value})

let combine_k2 (dh:Core.dh) (x y e:nat) (other:option nat) : O.code B.request B.response H.handle =
  O.invoke #B.request #B.response (B.Set DH None (H.dh_handle x y) (Some? other && dh.Core.trusted x y)
    {K.algorithm=None; K.value=dh.Core.shared e y})

let combine_k1 (dh:Core.dh) (x y:nat) (exponent:option nat) : O.code B.request B.response H.handle =
  match exponent with
  | None -> O.Fail
  | Some e -> O.Call (B.ReadExponent y) (combine_k2 dh x y e)

let combine_eq (dh:Core.dh) (x y:nat)
  : Lemma (Core.combine dh x y ==
      (if dh.Core.group x <> dh.Core.group y then O.Fail else O.Call (B.ReadExponent x) (combine_k1 dh x y)))
  = assert (Core.combine dh x y ==
      (if dh.Core.group x <> dh.Core.group y then O.Fail else O.Call (B.ReadExponent x) (combine_k1 dh x y)))
      by (FStar.Tactics.norm [delta_only [`%Core.combine]]; FStar.Tactics.trefl ())

let combine_left (p:C.primitives) (h:R.hybrid) (x y:nat) (s:B.state)
  (f:E.result (H.handle & B.state) -> Tot real)
  : Lemma (D.expect (E.run (Core.combine (R.record h) x y) (HC.core_step p) s) f ==
      (if R.group h x <> R.group h y then 0.0R
       else match s.B.exponents x with
         | None -> 0.0R
         | Some e -> D.expect (E.run (set_value h x y (Some? (s.B.exponents y)) (R.shared h e y))
             (HC.core_step p) s) f))
  = let dh = R.record h in
    if R.group h x <> R.group h y then ()
    else begin
      combine_eq dh x y;
      read_run p x (combine_k1 dh x y) s f;
      match s.B.exponents x with
      | None -> ()
      | Some e ->
        read_run p y (combine_k2 dh x y e) s f;
        assert (combine_k2 dh x y e (s.B.exponents y) == set_value h x y (Some? (s.B.exponents y)) (R.shared h e y))
    end

let combine_right (p:C.primitives) (h:R.hybrid) (x y:nat) (l:local) (users:KG.cca_state)
  (f:E.result (E.result (H.handle & local) & KG.cca_state) -> Tot real)
  : Lemma (requires inv h (l,users))
      (ensures D.expect (E.run (sim_combine p h x y l) (KG.cca_checked h.R.kem) users) f ==
        (if R.group h x <> R.group h y then 0.0R
         else match lookup x l.ltable with
           | None -> 0.0R
           | Some ke -> D.expect (E.run (local_run p
               (set_value h x y (Some? (lookup y l.ltable)) (R.shared h (S.real h users ke) y)) l)
               (KG.cca_checked h.R.kem) users) f))
  = if R.group h x <> R.group h y then ()
    else match lookup x l.ltable with
      | None -> ()
      | Some ke ->
        E.run_bind (sim_value h ke y l.ltable) (combine_cont p h x y l) (KG.cca_checked h.R.kem) users f;
        sim_value_run h l users x y ke;
        E.expect_bind (E.run (sim_value h ke y l.ltable) (KG.cca_checked h.R.kem) users)
          (fun vs -> E.run (combine_cont p h x y l (fst vs)) (KG.cca_checked h.R.kem) (snd vs)) f;
        assert (set_dh h x y l.ltable (R.shared h (S.real h users ke) y) ==
          set_value h x y (Some? (lookup y l.ltable)) (R.shared h (S.real h users ke) y))

let combine_law (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool) (x y:nat)
  (l:local) (users:KG.cca_state)
  (big:E.result (H.handle & (local & KG.cca_state)) -> Tot real)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires inv h (l,users) /\ PJ.agrees (inv h) (project h) big test)
      (ensures
        D.expect (E.run (sim_combine p h x y l) (KG.cca_checked h.R.kem) users) (fun z -> big (X.merge z)) ==
        D.expect (E.run (Core.combine (R.record h) x y) (HC.core_step p) (project h (l,users))) test)
  = combine_right p h x y l users (fun z -> big (X.merge z));
    combine_left p h x y (project h (l,users)) test;
    if R.group h x <> R.group h y then ()
    else match lookup x l.ltable with
      | None -> ()
      | Some ke ->
        assert ((project h (l,users)).B.exponents x == Some (S.real h users ke));
        assert (Some? ((project h (l,users)).B.exponents y) == Some? (lookup y l.ltable));
        local_law p h (set_value h x y (Some? (lookup y l.ltable)) (R.shared h (S.real h users ke) y))
          l users big test

(* ---------------------------------------------------------------------- *)
(* Generate.                                                                *)

let gen_rest_run (p:C.primitives) (h:R.hybrid) (g e:nat) (s:B.state)
  (f:E.result (nat & B.state) -> Tot real)
  : Lemma (D.expect (E.run (HC.generate_rest (R.record h) g e) (HC.core_step p) s) f ==
      (if R.origin h (R.public_share h g e) <> g then 0.0R
       else f (E.Normal (R.public_share h g e, write s (R.public_share h g e) e))))
  = let y = R.public_share h g e in
    if R.origin h y <> g then ()
    else begin
      write_step p PG.sodh_policy y e s;
      E.call_normal (B.WriteExponent y e) (fun _ -> O.Ret #B.request #B.response ((R.record h).Core.public_share g e))
        (HC.core_step p) s (write s y e) ()
    end

let plain_point (p:C.primitives) (h:R.hybrid) (g:nat) (l:local) (users:KG.cca_state) (e:nat)
  (big:E.result (nat & (local & KG.cca_state)) -> Tot real)
  (test:E.result (nat & B.state) -> Tot real)
  : Lemma
      (requires inv h (l,users) /\ PJ.agrees (inv h) (project h) big test /\
        g <> h.R.codec.R.init_group)
      (ensures
        D.expect (E.run (plain_step h g l e) (KG.cca_checked h.R.kem) users) (fun z -> big (X.merge z)) ==
        D.expect (E.run (HC.generate_rest (R.record h) g e) (HC.core_step p) (project h (l,users))) test)
  = gen_rest_run p h g e (project h (l,users)) test;
    let y = R.public_share h g e in
    if R.origin h y <> g then ()
    else begin
      if R.responder_group h.R.codec g then R.generate_resp h (g - h.R.codec.R.base) e
      else R.generated_other h g e;
      let l' = add l y (KPlain e) in
      extends_refl users;
      project_add h l users users y (KPlain e);
      assert (inv h (l',users));
      assert (PJ.post_inv (inv h) (E.Normal #(nat & (local & KG.cca_state)) (y,(l',users))))
    end

let plain_law (p:C.primitives) (h:R.hybrid) (g:nat) (l:local) (users:KG.cca_state)
  (big:E.result (nat & (local & KG.cca_state)) -> Tot real)
  (test:E.result (nat & B.state) -> Tot real)
  : Lemma
      (requires inv h (l,users) /\ PJ.agrees (inv h) (project h) big test /\
        g <> h.R.codec.R.init_group /\ None? (honest_target h g l.ltable))
      (ensures
        D.expect (E.run (sim_generate h g l) (KG.cca_checked h.R.kem) users) (fun z -> big (X.merge z)) ==
        D.expect (E.run (HC.checked_generate h g) (HC.core_step p) (project h (l,users))) test)
  = assert (sim_generate h g l ==
      O.bind #KG.cca_request #KG.cca_response #nat #(E.result (nat & local))
        (O.sample ((R.record h).Core.sample_exponent g)) (plain_step h g l));
    E.run_sample_bind ((R.record h).Core.sample_exponent g) (plain_step h g l) (KG.cca_checked h.R.kem) users
      (fun z -> big (X.merge z));
    FStar.Classical.forall_intro (fun e -> plain_point p h g l users e big test);
    D.expect_ext ((R.record h).Core.sample_exponent g)
      (fun e -> D.expect (E.run (plain_step h g l e) (KG.cca_checked h.R.kem) users) (fun z -> big (X.merge z)))
      (fun e -> D.expect (E.run (HC.generate_rest (R.record h) g e) (HC.core_step p) (project h (l,users))) test);
    if R.responder_group h.R.codec g then begin
      let x = HC.target h g in
      lookup_ok h users l.ltable x;
      assert (lookup x l.ltable == None);
      assert ((project h (l,users)).B.exponents x == None);
      HC.generate_compare p h g (project h (l,users)) test;
      D.expect_ext ((R.record h).Core.sample_exponent g)
        (fun e -> if HC.bad h (HC.target h g) ((project h (l,users)).B.exponents (HC.target h g)) e then 0.0R
          else D.expect (E.run (HC.generate_rest (R.record h) g e) (HC.core_step p) (project h (l,users))) test)
        (fun e -> D.expect (E.run (HC.generate_rest (R.record h) g e) (HC.core_step p) (project h (l,users))) test)
    end else begin
      HC.generate_unfold (R.record h) g;
      E.run_sample_bind ((R.record h).Core.sample_exponent g) (HC.generate_rest (R.record h) g) (HC.core_step p) (project h (l,users)) test
    end

(* Initiator generation: NewKey, then a classical seed. *)
let new_user (seed:nat) : KG.user = {KG.seed=seed; KG.challenges=[]}

let init_out (h:R.hybrid) (l:local) (users:KG.cca_state) (seed cs:nat)
  : E.result (nat & (local & KG.cca_state)) =
  let x = h.R.codec.R.init_share (h.R.kem.KG.encapsulation_key seed) (h.R.classical.R.cpublic cs) in
  E.Normal (x,(add l x (KInit (L.length users) (h.R.kem.KG.encapsulation_key seed) cs),
    L.append users [new_user seed]))

let init_point (p:C.primitives) (h:R.hybrid) (l:local) (users:KG.cca_state) (seed cs:nat)
  (big:E.result (nat & (local & KG.cca_state)) -> Tot real)
  (test:E.result (nat & B.state) -> Tot real)
  : Lemma
      (requires inv h (l,users) /\ PJ.agrees (inv h) (project h) big test)
      (ensures big (init_out h l users seed cs) ==
        D.expect (E.run (HC.generate_rest (R.record h) h.R.codec.R.init_group
          (h.R.codec.R.init_seed seed cs)) (HC.core_step p) (project h (l,users))) test)
  = let c = h.R.codec in
    let e = c.R.init_seed seed cs in
    gen_rest_run p h c.R.init_group e (project h (l,users)) test;
    R.generate_init h e;
    let users' = L.append users [new_user seed] in
    let i = L.length users in
    let ek = h.R.kem.KG.encapsulation_key seed in
    let x = c.R.init_share ek (h.R.classical.R.cpublic cs) in
    assert (x == R.public_share h c.R.init_group e);
    extends_snoc users (new_user seed);
    KG.get_snoc users (new_user seed) i;
    table_extends h users users' l.ltable;
    project_add h l users users' x (KInit i ek cs);
    assert (seed_of users' i == seed);
    let aux (k ct:nat) : Lemma (refused users' k ct == refused users k ct)
      = refused_snoc users (new_user seed) k ct in
    FStar.Classical.forall_intro_2 aux;
    assert (inv h (add l x (KInit i ek cs),users'));
    assert (PJ.post_inv (inv h) (init_out h l users seed cs))

let newkey_step (k:KG.kem) (users:KG.cca_state)
  : Lemma (KG.cca_checked k KG.NewKey users ==
      D.bind #nat #(E.result ((nat & nat) & KG.cca_state)) k.KG.keygen (fun seed ->
        D.Return (E.Normal ((L.length users, k.KG.encapsulation_key seed),
          L.append users [{KG.seed=seed; KG.challenges=[]}]))))
  = assert (KG.cca_checked k KG.NewKey users ==
      D.bind #nat #(E.result ((nat & nat) & KG.cca_state)) k.KG.keygen (fun seed ->
        D.Return (E.Normal ((L.length users, k.KG.encapsulation_key seed),
          L.append users [{KG.seed=seed; KG.challenges=[]}]))))
      by (FStar.Tactics.norm [delta_only [`%KG.cca_checked; `%KG.cca_step]; iota; zeta];
          FStar.Tactics.trefl ())

let init_m (h:R.hybrid) (l:local) (f:E.result (E.result (nat & local) & KG.cca_state) -> Tot real)
  (x:E.result ((nat & nat) & KG.cca_state)) : real =
  match x with
  | E.Win -> f E.Win
  | E.Normal v -> D.expect (E.run (init_cont h l (fst v)) (KG.cca_checked h.R.kem) (snd v)) f

let init_inner (h:R.hybrid) (l:local) (users:KG.cca_state)
  (f:E.result (E.result (nat & local) & KG.cca_state) -> Tot real) (seed:nat) : real =
  D.expect h.R.classical.R.csample (fun cs ->
    f (E.Normal (init_step h l (L.length users) (h.R.kem.KG.encapsulation_key seed) cs,
      L.append users [new_user seed])))

let init_per (h:R.hybrid) (l:local) (users:KG.cca_state)
  (f:E.result (E.result (nat & local) & KG.cca_state) -> Tot real) (seed:nat)
  : Lemma (D.expect (D.Return #(E.result ((nat & nat) & KG.cca_state))
        (E.Normal ((L.length users, h.R.kem.KG.encapsulation_key seed),
          L.append users [{KG.seed=seed; KG.challenges=[]}]))) (init_m h l f) ==
      init_inner h l users f seed)
  = E.run_sample_bind h.R.classical.R.csample
      (fun cs -> O.Ret #KG.cca_request #KG.cca_response
        (init_step h l (L.length users) (h.R.kem.KG.encapsulation_key seed) cs))
      (KG.cca_checked h.R.kem) (L.append users [new_user seed]) f;
    D.expect_ext h.R.classical.R.csample
      (fun cs -> D.expect (E.run (O.Ret #KG.cca_request #KG.cca_response
        (init_step h l (L.length users) (h.R.kem.KG.encapsulation_key seed) cs))
        (KG.cca_checked h.R.kem) (L.append users [new_user seed])) f)
      (fun cs -> f (E.Normal (init_step h l (L.length users) (h.R.kem.KG.encapsulation_key seed) cs,
        L.append users [new_user seed])));
    assert (init_cont h l (L.length users, h.R.kem.KG.encapsulation_key seed) ==
      O.bind #KG.cca_request #KG.cca_response #nat #(E.result (nat & local))
        (O.sample h.R.classical.R.csample)
        (fun cs -> O.Ret (init_step h l (L.length users) (h.R.kem.KG.encapsulation_key seed) cs)))
      by (FStar.Tactics.norm [delta_only [`%init_cont; `%fst; `%snd]; iota; zeta]; FStar.Tactics.trefl ())

let init_right (h:R.hybrid) (l:local) (users:KG.cca_state)
  (f:E.result (E.result (nat & local) & KG.cca_state) -> Tot real)
  : Lemma (D.expect (E.run (sim_generate h h.R.codec.R.init_group l) (KG.cca_checked h.R.kem) users) f ==
      D.expect h.R.kem.KG.keygen (init_inner h l users f))
  = assert (sim_generate h h.R.codec.R.init_group l == O.Call KG.NewKey (init_cont h l));
    assert (E.run (O.Call KG.NewKey (init_cont h l)) (KG.cca_checked h.R.kem) users ==
      E.bind (KG.cca_checked h.R.kem KG.NewKey users)
        (fun vs -> E.run (init_cont h l (fst vs)) (KG.cca_checked h.R.kem) (snd vs)))
      by (FStar.Tactics.trefl ());
    E.expect_bind (KG.cca_checked h.R.kem KG.NewKey users)
      (fun vs -> E.run (init_cont h l (fst vs)) (KG.cca_checked h.R.kem) (snd vs)) f;
    D.expect_ext (KG.cca_checked h.R.kem KG.NewKey users)
      (fun x -> match x with
        | E.Win -> f E.Win
        | E.Normal v -> D.expect (E.run (init_cont h l (fst v)) (KG.cca_checked h.R.kem) (snd v)) f)
      (init_m h l f);
    newkey_step h.R.kem users;
    D.expect_bind #nat #(E.result ((nat & nat) & KG.cca_state)) h.R.kem.KG.keygen (fun seed ->
        D.Return (E.Normal ((L.length users, h.R.kem.KG.encapsulation_key seed),
          L.append users [{KG.seed=seed; KG.challenges=[]}]))) (init_m h l f);
    FStar.Classical.forall_intro (init_per h l users f);
    D.expect_ext h.R.kem.KG.keygen
      (fun seed -> D.expect (D.Return #(E.result ((nat & nat) & KG.cca_state))
        (E.Normal ((L.length users, h.R.kem.KG.encapsulation_key seed),
          L.append users [{KG.seed=seed; KG.challenges=[]}]))) (init_m h l f))
      (init_inner h l users f);
    assert (D.expect (E.run (sim_generate h h.R.codec.R.init_group l) (KG.cca_checked h.R.kem) users) f ==
      D.expect (E.run (O.Call KG.NewKey (init_cont h l)) (KG.cca_checked h.R.kem) users) f);
    assert (D.expect (E.run (O.Call KG.NewKey (init_cont h l)) (KG.cca_checked h.R.kem) users) f ==
      D.expect (KG.cca_checked h.R.kem KG.NewKey users) (init_m h l f));
    assert (D.expect (KG.cca_checked h.R.kem KG.NewKey users) (init_m h l f) ==
      D.expect h.R.kem.KG.keygen (fun seed -> D.expect (D.Return #(E.result ((nat & nat) & KG.cca_state))
        (E.Normal ((L.length users, h.R.kem.KG.encapsulation_key seed),
          L.append users [{KG.seed=seed; KG.challenges=[]}]))) (init_m h l f)))

let gen_left (p:C.primitives) (h:R.hybrid) (g:nat) (s:B.state)
  (test:E.result (nat & B.state) -> Tot real) (e:nat) : real =
  D.expect (E.run (HC.generate_rest (R.record h) g e) (HC.core_step p) s) test

let init_left (p:C.primitives) (h:R.hybrid) (s:B.state) (test:E.result (nat & B.state) -> Tot real)
  : Lemma (requires R.codec_laws h.R.codec)
      (ensures D.expect (E.run (HC.checked_generate h h.R.codec.R.init_group) (HC.core_step p) s) test ==
        D.expect h.R.kem.KG.keygen (fun seed -> D.expect h.R.classical.R.csample (fun cs ->
          gen_left p h h.R.codec.R.init_group s test (h.R.codec.R.init_seed seed cs))))
  = assert (HC.checked_generate h h.R.codec.R.init_group == Core.generate (R.record h) h.R.codec.R.init_group);
    HC.generate_unfold (R.record h) h.R.codec.R.init_group;
    E.run_sample_bind ((R.record h).Core.sample_exponent h.R.codec.R.init_group) (HC.generate_rest (R.record h) h.R.codec.R.init_group)
      (HC.core_step p) s test;
    D.expect_ext ((R.record h).Core.sample_exponent h.R.codec.R.init_group)
      (fun e -> D.expect (E.run (HC.generate_rest (R.record h) h.R.codec.R.init_group e) (HC.core_step p) s) test)
      (gen_left p h h.R.codec.R.init_group s test);
    assert ((R.record h).Core.sample_exponent h.R.codec.R.init_group == D.bind h.R.kem.KG.keygen (R.init_dist h));
    D.expect_bind h.R.kem.KG.keygen (R.init_dist h) (gen_left p h h.R.codec.R.init_group s test);
    let per (seed:nat) : Lemma (D.expect (R.init_dist h seed) (gen_left p h h.R.codec.R.init_group s test) ==
        D.expect h.R.classical.R.csample (fun cs -> gen_left p h h.R.codec.R.init_group s test (h.R.codec.R.init_seed seed cs)))
      = D.expect_map h.R.classical.R.csample (R.init_exponent h seed) (gen_left p h h.R.codec.R.init_group s test);
        D.expect_ext h.R.classical.R.csample
          (fun cs -> gen_left p h h.R.codec.R.init_group s test (R.init_exponent h seed cs))
          (fun cs -> gen_left p h h.R.codec.R.init_group s test (h.R.codec.R.init_seed seed cs)) in
    FStar.Classical.forall_intro per;
    D.expect_ext h.R.kem.KG.keygen
      (fun seed -> D.expect (R.init_dist h seed) (gen_left p h h.R.codec.R.init_group s test))
      (fun seed -> D.expect h.R.classical.R.csample (fun cs ->
          gen_left p h h.R.codec.R.init_group s test (h.R.codec.R.init_seed seed cs)))

let init_law (p:C.primitives) (h:R.hybrid) (l:local) (users:KG.cca_state)
  (big:E.result (nat & (local & KG.cca_state)) -> Tot real)
  (test:E.result (nat & B.state) -> Tot real)
  : Lemma
      (requires inv h (l,users) /\ PJ.agrees (inv h) (project h) big test)
      (ensures
        D.expect (E.run (sim_generate h h.R.codec.R.init_group l) (KG.cca_checked h.R.kem) users)
          (fun z -> big (X.merge z)) ==
        D.expect (E.run (HC.checked_generate h h.R.codec.R.init_group) (HC.core_step p)
          (project h (l,users))) test)
  = init_right h l users (fun z -> big (X.merge z));
    init_left p h (project h (l,users)) test;
    let per (seed:nat) : Lemma (init_inner h l users (fun z -> big (X.merge z)) seed ==
        D.expect h.R.classical.R.csample (fun cs ->
          gen_left p h h.R.codec.R.init_group (project h (l,users)) test (h.R.codec.R.init_seed seed cs)))
      = let per2 (cs:nat) : Lemma (big (X.merge (E.Normal (init_step h l (L.length users)
              (h.R.kem.KG.encapsulation_key seed) cs, L.append users [new_user seed]))) ==
            gen_left p h h.R.codec.R.init_group (project h (l,users)) test (h.R.codec.R.init_seed seed cs))
          = init_point p h l users seed cs big test in
        FStar.Classical.forall_intro per2;
        assert (init_inner h l users (fun z -> big (X.merge z)) seed ==
          D.expect h.R.classical.R.csample
          (fun cs -> big (X.merge (E.Normal (init_step h l (L.length users)
              (h.R.kem.KG.encapsulation_key seed) cs, L.append users [new_user seed])))))
          by (FStar.Tactics.norm [delta_only [`%init_inner]]; FStar.Tactics.trefl ());
        D.expect_ext h.R.classical.R.csample
          (fun cs -> big (X.merge (E.Normal (init_step h l (L.length users)
              (h.R.kem.KG.encapsulation_key seed) cs, L.append users [new_user seed]))))
          (fun cs -> gen_left p h h.R.codec.R.init_group (project h (l,users)) test (h.R.codec.R.init_seed seed cs)) in
    FStar.Classical.forall_intro per;
    D.expect_ext h.R.kem.KG.keygen (init_inner h l users (fun z -> big (X.merge z)))
      (fun seed -> D.expect h.R.classical.R.csample (fun cs ->
          gen_left p h h.R.codec.R.init_group (project h (l,users)) test (h.R.codec.R.init_seed seed cs)))

(* Honest responder generation: a CCA challenge, then a classical seed. *)

let expect_zero (#a:Type0) (d:D.dist a)
  : Lemma (D.expect d (fun _ -> 0.0R) == 0.0R)
  = D.expect_scale d 0.0R (fun _ -> 1.0R);
    D.expect_ext d (fun _ -> 0.0R) (fun _ -> 0.0R *. 1.0R)

let resp_left_inner (p:C.primitives) (h:R.hybrid) (g:nat) (s:B.state)
  (test:E.result (nat & B.state) -> Tot real) (seed co:nat) : real =
  if R.decaps_fails h.R.kem seed co then 0.0R
  else D.expect h.R.classical.R.csample (fun cs -> gen_left p h g s test (h.R.codec.R.resp_seed co cs))

let bad_fn (p:C.primitives) (h:R.hybrid) (g:nat) (s:B.state)
  (test:E.result (nat & B.state) -> Tot real) (e:nat) : real =
  if HC.bad h (HC.target h g) (s.B.exponents (HC.target h g)) e then 0.0R else gen_left p h g s test e

let resp_left (p:C.primitives) (h:R.hybrid) (g:nat) (s:B.state)
  (test:E.result (nat & B.state) -> Tot real) (seed cs0:nat)
  : Lemma
      (requires R.codec_laws h.R.codec /\ R.responder_group h.R.codec g /\
        s.B.exponents (HC.target h g) == Some (h.R.codec.R.init_seed seed cs0) /\
        h.R.kem.KG.encapsulation_key seed == h.R.codec.R.init_ek (HC.target h g))
      (ensures D.expect (E.run (HC.checked_generate h g) (HC.core_step p) s) test ==
        D.expect h.R.kem.KG.coins (resp_left_inner p h g s test seed))
  = HC.generate_compare p h g s test;
    D.expect_ext ((R.record h).Core.sample_exponent g)
      (fun e -> if HC.bad h (HC.target h g) (s.B.exponents (HC.target h g)) e then 0.0R
        else D.expect (E.run (HC.generate_rest (R.record h) g e) (HC.core_step p) s) test)
      (bad_fn p h g s test);
    HC.responder_exponent h g;
    D.expect_bind h.R.kem.KG.coins (R.resp_dist h) (bad_fn p h g s test);
    let per (co:nat) : Lemma (D.expect (R.resp_dist h co) (bad_fn p h g s test) ==
        resp_left_inner p h g s test seed co)
      = D.expect_map h.R.classical.R.csample (R.resp_exponent h co) (bad_fn p h g s test);
        if R.decaps_fails h.R.kem seed co then begin
          D.expect_ext h.R.classical.R.csample
            (fun cs -> bad_fn p h g s test (R.resp_exponent h co cs)) (fun _ -> 0.0R);
          expect_zero h.R.classical.R.csample
        end else
          D.expect_ext h.R.classical.R.csample
            (fun cs -> bad_fn p h g s test (R.resp_exponent h co cs))
            (fun cs -> gen_left p h g s test (h.R.codec.R.resp_seed co cs)) in
    FStar.Classical.forall_intro per;
    D.expect_ext h.R.kem.KG.coins
      (fun co -> D.expect (R.resp_dist h co) (bad_fn p h g s test))
      (resp_left_inner p h g s test seed)

let chal_k (k:KG.kem) (users:KG.cca_state) (i:nat) (u:KG.user) (coins:nat)
  : D.dist (E.result ((nat & (nat & secret)) & KG.cca_state)) =
  let ct, real = k.KG.encaps (k.KG.encapsulation_key u.KG.seed) coins in
  if k.KG.decaps u.KG.seed ct <> real then D.Abort
  else D.Return (E.Normal ((L.length u.KG.challenges, (ct,real)),
    KG.add_challenge users i u {KG.cct=ct; KG.ccoins=coins}))

let challenge_match (k:KG.kem) (users:KG.cca_state) (i:nat)
  : Lemma (KG.cca_checked k (KG.Challenge i) users ==
      (match KG.get users i with
       | Some u -> D.bind #nat #(E.result ((nat & (nat & secret)) & KG.cca_state)) k.KG.coins (chal_k k users i u)
       | None -> D.Abort))
  = assert (KG.cca_checked k (KG.Challenge i) users ==
      (match KG.get users i with
       | Some u -> D.bind #nat #(E.result ((nat & (nat & secret)) & KG.cca_state)) k.KG.coins (chal_k k users i u)
       | None -> D.Abort))
      by (FStar.Tactics.norm [delta_only [`%KG.cca_checked]; iota; zeta]; FStar.Tactics.trefl ())

let challenge_step (k:KG.kem) (users:KG.cca_state) (i:nat) (u:KG.user)
  : Lemma (requires KG.get users i == Some u)
      (ensures KG.cca_checked k (KG.Challenge i) users ==
        D.bind #nat #(E.result ((nat & (nat & secret)) & KG.cca_state)) k.KG.coins (chal_k k users i u))
  = challenge_match k users i

let resp_m (h:R.hybrid) (g:nat) (l:local) (i:nat)
  (f:E.result (E.result (nat & local) & KG.cca_state) -> Tot real)
  (x:E.result ((nat & (nat & secret)) & KG.cca_state)) : real =
  match x with
  | E.Win -> f E.Win
  | E.Normal v -> D.expect (E.run (resp_cont h g l i (fst v)) (KG.cca_checked h.R.kem) (snd v)) f

let enc (h:R.hybrid) (u:KG.user) (coins:nat) : nat & secret =
  h.R.kem.KG.encaps (h.R.kem.KG.encapsulation_key u.KG.seed) coins

let resp_users (h:R.hybrid) (users:KG.cca_state) (i:nat) (u:KG.user) (coins:nat) : KG.cca_state =
  KG.add_challenge users i u {KG.cct=fst (enc h u coins); KG.ccoins=coins}

let resp_right_inner (h:R.hybrid) (g:nat) (l:local) (users:KG.cca_state) (i:nat) (u:KG.user)
  (f:E.result (E.result (nat & local) & KG.cca_state) -> Tot real) (coins:nat) : real =
  if R.decaps_fails h.R.kem u.KG.seed coins then 0.0R
  else D.expect h.R.classical.R.csample (fun cs ->
    f (E.Normal (resp_step h g l i (L.length u.KG.challenges) (fst (enc h u coins)) (snd (enc h u coins)) cs,
      resp_users h users i u coins)))

let resp_cont_eq (h:R.hybrid) (g:nat) (l:local) (i j ct:nat) (key:secret)
  : Lemma (resp_cont h g l i (j,(ct,key)) ==
      O.bind #KG.cca_request #KG.cca_response #nat #(E.result (nat & local))
        (O.sample h.R.classical.R.csample) (fun cs -> O.Ret (resp_step h g l i j ct key cs)))
  = assert (resp_cont h g l i (j,(ct,key)) ==
      O.bind #KG.cca_request #KG.cca_response #nat #(E.result (nat & local))
        (O.sample h.R.classical.R.csample) (fun cs -> O.Ret (resp_step h g l i j ct key cs)))
      by (FStar.Tactics.norm [delta_only [`%resp_cont; `%fst; `%snd]; iota; zeta]; FStar.Tactics.trefl ())

let resp_per (h:R.hybrid) (g:nat) (l:local) (users:KG.cca_state) (i:nat) (u:KG.user)
  (f:E.result (E.result (nat & local) & KG.cca_state) -> Tot real) (coins:nat)
  : Lemma (D.expect (chal_k h.R.kem users i u coins) (resp_m h g l i f) ==
      resp_right_inner h g l users i u f coins)
  = if R.decaps_fails h.R.kem u.KG.seed coins then ()
    else begin
      assert (chal_k h.R.kem users i u coins ==
        D.Return (E.Normal ((L.length u.KG.challenges,(fst (enc h u coins),snd (enc h u coins))), resp_users h users i u coins)));
      resp_cont_eq h g l i (L.length u.KG.challenges) (fst (enc h u coins)) (snd (enc h u coins));
      E.run_sample_bind h.R.classical.R.csample
        (fun cs -> O.Ret #KG.cca_request #KG.cca_response (resp_step h g l i (L.length u.KG.challenges) (fst (enc h u coins)) (snd (enc h u coins)) cs))
        (KG.cca_checked h.R.kem) (resp_users h users i u coins) f;
      D.expect_ext h.R.classical.R.csample
        (fun cs -> D.expect (E.run (O.Ret #KG.cca_request #KG.cca_response (resp_step h g l i (L.length u.KG.challenges) (fst (enc h u coins)) (snd (enc h u coins)) cs))
          (KG.cca_checked h.R.kem) (resp_users h users i u coins)) f)
        (fun cs -> f (E.Normal (resp_step h g l i (L.length u.KG.challenges) (fst (enc h u coins)) (snd (enc h u coins)) cs, resp_users h users i u coins)))
    end

let resp_right (h:R.hybrid) (g:nat) (l:local) (users:KG.cca_state) (i:nat) (u:KG.user)
  (f:E.result (E.result (nat & local) & KG.cca_state) -> Tot real)
  : Lemma (requires g <> h.R.codec.R.init_group /\ honest_target h g l.ltable == Some i /\
        KG.get users i == Some u)
      (ensures D.expect (E.run (sim_generate h g l) (KG.cca_checked h.R.kem) users) f ==
        D.expect h.R.kem.KG.coins (resp_right_inner h g l users i u f))
  = assert (sim_generate h g l == O.Call (KG.Challenge i) (resp_cont h g l i));
    assert (E.run (O.Call (KG.Challenge i) (resp_cont h g l i)) (KG.cca_checked h.R.kem) users ==
      E.bind (KG.cca_checked h.R.kem (KG.Challenge i) users)
        (fun vs -> E.run (resp_cont h g l i (fst vs)) (KG.cca_checked h.R.kem) (snd vs)))
      by (FStar.Tactics.trefl ());
    E.expect_bind (KG.cca_checked h.R.kem (KG.Challenge i) users)
      (fun vs -> E.run (resp_cont h g l i (fst vs)) (KG.cca_checked h.R.kem) (snd vs)) f;
    D.expect_ext (KG.cca_checked h.R.kem (KG.Challenge i) users)
      (fun x -> match x with
        | E.Win -> f E.Win
        | E.Normal v -> D.expect (E.run (resp_cont h g l i (fst v)) (KG.cca_checked h.R.kem) (snd v)) f)
      (resp_m h g l i f);
    challenge_step h.R.kem users i u;
    D.expect_bind #nat #(E.result ((nat & (nat & secret)) & KG.cca_state)) h.R.kem.KG.coins
      (chal_k h.R.kem users i u) (resp_m h g l i f);
    FStar.Classical.forall_intro (resp_per h g l users i u f);
    D.expect_ext h.R.kem.KG.coins
      (fun coins -> D.expect (chal_k h.R.kem users i u coins) (resp_m h g l i f))
      (resp_right_inner h g l users i u f)

let resp_point (p:C.primitives) (h:R.hybrid) (g:nat) (l:local) (users:KG.cca_state)
  (i:nat) (u:KG.user) (coins cs:nat)
  (big:E.result (nat & (local & KG.cca_state)) -> Tot real)
  (test:E.result (nat & B.state) -> Tot real)
  : Lemma
      (requires inv h (l,users) /\ PJ.agrees (inv h) (project h) big test /\
        R.responder_group h.R.codec g /\ honest_target h g l.ltable == Some i /\
        KG.get users i == Some u /\ not (R.decaps_fails h.R.kem u.KG.seed coins))
      (ensures big (X.merge (E.Normal (resp_step h g l i (L.length u.KG.challenges)
          (fst (enc h u coins)) (snd (enc h u coins)) cs, resp_users h users i u coins))) ==
        gen_left p h g (project h (l,users)) test (h.R.codec.R.resp_seed coins cs))
  = let c = h.R.codec in
    let x = HC.target h g in
    let e = c.R.resp_seed coins cs in
    lookup_ok h users l.ltable x;
    let Some (KInit _ _ _) = lookup x l.ltable in
    let j = L.length u.KG.challenges in
    let ct = fst (enc h u coins) in
    let key = snd (enc h u coins) in
    let ch = {KG.cct=ct; KG.ccoins=coins} in
    let u' = {u with KG.challenges=L.append u.KG.challenges [ch]} in
    let users' = resp_users h users i u coins in
    let y = c.R.resp_share x ct (h.R.classical.R.cpublic cs) in
    assert (x == g - c.R.base);
    assert (R.public_share h g e == y);
    R.generate_resp h x e;
    gen_rest_run p h g e (project h (l,users)) test;
    extends_challenge users i u ch;
    table_extends h users users' l.ltable;
    project_add h l users users' y (KResp i j ct key cs);
    KG.get_update users i u' i;
    KG.get_snoc u.KG.challenges ch j;
    assert (coins_of users' i j == coins);
    assert (entry_ok h users' y (KResp i j ct key cs));
    let aux (k ct':nat) : Lemma (refused users' k ct' ==> Some? (find_challenge k ct' ((y,KResp i j ct key cs)::l.ltable)))
      = refused_challenge users i u ch k ct' in
    FStar.Classical.forall_intro_2 aux;
    assert (inv h (add l y (KResp i j ct key cs),users'));
    assert (PJ.post_inv (inv h) (E.Normal #(nat & (local & KG.cca_state)) (y,(add l y (KResp i j ct key cs),users'))))

let resp_cs (h:R.hybrid) (g:nat) (l:local) (users:KG.cca_state) (i:nat) (u:KG.user)
  (f:E.result (E.result (nat & local) & KG.cca_state) -> Tot real) (coins cs:nat) : real =
  f (E.Normal (resp_step h g l i (L.length u.KG.challenges) (fst (enc h u coins)) (snd (enc h u coins)) cs,
    resp_users h users i u coins))

let resp_right_inner_ok (h:R.hybrid) (g:nat) (l:local) (users:KG.cca_state) (i:nat) (u:KG.user)
  (f:E.result (E.result (nat & local) & KG.cca_state) -> Tot real) (coins:nat)
  : Lemma (requires not (R.decaps_fails h.R.kem u.KG.seed coins))
      (ensures resp_right_inner h g l users i u f coins ==
        D.expect h.R.classical.R.csample (resp_cs h g l users i u f coins))
  = D.expect_ext h.R.classical.R.csample
      (fun cs -> f (E.Normal (resp_step h g l i (L.length u.KG.challenges) (fst (enc h u coins))
        (snd (enc h u coins)) cs, resp_users h users i u coins)))
      (resp_cs h g l users i u f coins)

let resp_ls (p:C.primitives) (h:R.hybrid) (g:nat) (s:B.state)
  (test:E.result (nat & B.state) -> Tot real) (coins cs:nat) : real =
  gen_left p h g s test (h.R.codec.R.resp_seed coins cs)

let resp_left_inner_ok (p:C.primitives) (h:R.hybrid) (g:nat) (s:B.state)
  (test:E.result (nat & B.state) -> Tot real) (seed coins:nat)
  : Lemma (requires not (R.decaps_fails h.R.kem seed coins))
      (ensures resp_left_inner p h g s test seed coins ==
        D.expect h.R.classical.R.csample (resp_ls p h g s test coins))
  = D.expect_ext h.R.classical.R.csample
      (fun cs -> gen_left p h g s test (h.R.codec.R.resp_seed coins cs))
      (resp_ls p h g s test coins)

let resp_law (p:C.primitives) (h:R.hybrid) (g:nat) (l:local) (users:KG.cca_state) (i:nat)
  (big:E.result (nat & (local & KG.cca_state)) -> Tot real)
  (test:E.result (nat & B.state) -> Tot real)
  : Lemma
      (requires inv h (l,users) /\ PJ.agrees (inv h) (project h) big test /\
        g <> h.R.codec.R.init_group /\ honest_target h g l.ltable == Some i)
      (ensures
        D.expect (E.run (sim_generate h g l) (KG.cca_checked h.R.kem) users) (fun z -> big (X.merge z)) ==
        D.expect (E.run (HC.checked_generate h g) (HC.core_step p) (project h (l,users))) test)
  = let x = HC.target h g in
    lookup_ok h users l.ltable x;
    let Some (KInit _ _ cs0) = lookup x l.ltable in
    let Some u = KG.get users i in
    resp_right h g l users i u (fun z -> big (X.merge z));
    resp_left p h g (project h (l,users)) test u.KG.seed cs0;
    let per (coins:nat) : Lemma (resp_right_inner h g l users i u (fun z -> big (X.merge z)) coins ==
        resp_left_inner p h g (project h (l,users)) test u.KG.seed coins)
      = if R.decaps_fails h.R.kem u.KG.seed coins then ()
        else begin
          let per2 (cs:nat) : Lemma (resp_cs h g l users i u (fun z -> big (X.merge z)) coins cs ==
            resp_ls p h g (project h (l,users)) test coins cs)
            = resp_point p h g l users i u coins cs big test in
          FStar.Classical.forall_intro per2;
          resp_right_inner_ok h g l users i u (fun z -> big (X.merge z)) coins;
          D.expect_ext h.R.classical.R.csample
            (resp_cs h g l users i u (fun z -> big (X.merge z)) coins)
            (resp_ls p h g (project h (l,users)) test coins);
          resp_left_inner_ok p h g (project h (l,users)) test u.KG.seed coins
        end in
    FStar.Classical.forall_intro per;
    D.expect_ext h.R.kem.KG.coins
      (resp_right_inner h g l users i u (fun z -> big (X.merge z)))
      (resp_left_inner p h g (project h (l,users)) test u.KG.seed)

(* ---------------------------------------------------------------------- *)
(* The per-request law.                                                     *)

let generate_law (p:C.primitives) (h:R.hybrid) (g:nat) (l:local) (users:KG.cca_state)
  (big:E.result (nat & (local & KG.cca_state)) -> Tot real)
  (test:E.result (nat & B.state) -> Tot real)
  : Lemma
      (requires inv h (l,users) /\ PJ.agrees (inv h) (project h) big test)
      (ensures
        D.expect (E.run (sim_generate h g l) (KG.cca_checked h.R.kem) users) (fun z -> big (X.merge z)) ==
        D.expect (E.run (HC.checked_generate h g) (HC.core_step p) (project h (l,users))) test)
  = if g = h.R.codec.R.init_group then init_law p h l users big test
    else match honest_target h g l.ltable with
      | Some i -> resp_law p h g l users i big test
      | None -> plain_law p h g l users big test

let law_generate (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool) (g:nat) (l:local) (users:KG.cca_state)
  (big:E.result (PG.sodh_response (PG.GenerateDH g) & (local & KG.cca_state)) -> Tot real)
  (test:E.result (PG.sodh_response (PG.GenerateDH g) & B.state) -> Tot real)
  : Lemma
      (requires inv h (l,users) /\ PJ.agrees (inv h) (project h) big test)
      (ensures
        D.expect (E.run (sim p h ml bit (PG.GenerateDH g) l) (KG.cca_checked h.R.kem) users)
          (merged big) ==
        D.expect (E.run (HC.checked_implementation h ml bit (PG.GenerateDH g)) (HC.core_step p)
          (project h (l,users))) test)
  = D.expect_ext (E.run (sim p h ml bit (PG.GenerateDH g) l) (KG.cca_checked h.R.kem) users)
      (fun z -> big (X.merge z)) (merged big);
    generate_law p h g l users big test;
    assert (D.expect (E.run (sim p h ml bit (PG.GenerateDH g) l) (KG.cca_checked h.R.kem) users)
          (fun x -> big (X.merge x)) ==
      D.expect (E.run (sim_generate h g l) (KG.cca_checked h.R.kem) users) (fun z -> big (X.merge z)))
      by (FStar.Tactics.norm [delta_only [`%sim; `%PG.sodh_response]; iota; zeta]; FStar.Tactics.trefl ());
    assert (D.expect (E.run (HC.checked_implementation h ml bit (PG.GenerateDH g)) (HC.core_step p)
          (project h (l,users))) test ==
      D.expect (E.run (HC.checked_generate h g) (HC.core_step p) (project h (l,users))) test)
      by (FStar.Tactics.norm [delta_only [`%HC.checked_implementation; `%PG.sodh_response]; iota; zeta];
          FStar.Tactics.trefl ())

let law_combine (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool) (x x':nat) (l:local) (users:KG.cca_state)
  (big:E.result (PG.sodh_response (PG.CombineDH x x') & (local & KG.cca_state)) -> Tot real)
  (test:E.result (PG.sodh_response (PG.CombineDH x x') & B.state) -> Tot real)
  : Lemma
      (requires inv h (l,users) /\ PJ.agrees (inv h) (project h) big test)
      (ensures
        D.expect (E.run (sim p h ml bit (PG.CombineDH x x') l) (KG.cca_checked h.R.kem) users)
          (merged big) ==
        D.expect (E.run (HC.checked_implementation h ml bit (PG.CombineDH x x')) (HC.core_step p)
          (project h (l,users))) test)
  = D.expect_ext (E.run (sim p h ml bit (PG.CombineDH x x') l) (KG.cca_checked h.R.kem) users)
      (fun z -> big (X.merge z)) (merged big);
    combine_law p h ml bit x x' l users big test;
    assert (D.expect (E.run (sim p h ml bit (PG.CombineDH x x') l) (KG.cca_checked h.R.kem) users)
          (fun z -> big (X.merge z)) ==
      D.expect (E.run (sim_combine p h x x' l) (KG.cca_checked h.R.kem) users) (fun z -> big (X.merge z)))
      by (FStar.Tactics.norm [delta_only [`%sim; `%PG.sodh_response]; iota; zeta]; FStar.Tactics.trefl ());
    assert (D.expect (E.run (HC.checked_implementation h ml bit (PG.CombineDH x x')) (HC.core_step p)
          (project h (l,users))) test ==
      D.expect (E.run (Core.combine (R.record h) x x') (HC.core_step p) (project h (l,users))) test)
      by (FStar.Tactics.norm [delta_only [`%HC.checked_implementation; `%PG.sodh_implementation;
            `%Core.implementation; `%PG.sodh_response]; iota; zeta];
          FStar.Tactics.trefl ())

let law (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool) (q:PG.sodh_request)
  (y:local & KG.cca_state)
  (big:E.result (PG.sodh_response q & (local & KG.cca_state)) -> Tot real)
  (test:E.result (PG.sodh_response q & B.state) -> Tot real)
  : Lemma
      (requires inv h y /\ PJ.agrees (inv h) (project h) big test)
      (ensures D.expect (right p h ml bit q y) big == D.expect (left p h ml bit q (project h y)) test)
  = right_expect p h ml bit q y big;
    let (l,users) = y in
    assert (fst y == l /\ snd y == users);
    match q with
    | PG.GenerateDH g -> law_generate p h ml bit g l users big test
    | PG.CombineDH x x' -> law_combine p h ml bit x x' l users big test
    | PG.RegisterSalt _ _ _ | PG.ExtractHS _ _ | PG.ReadHS _ ->
      uses_local h ml bit q;
      assert (HC.checked_implementation h ml bit q == PG.sodh_implementation (R.record h) ml bit q);
      local_law p h (PG.sodh_implementation (R.record h) ml bit q) l users big test;
      assert (sim p h ml bit q l == local_run p (PG.sodh_implementation (R.record h) ml bit q) l);
      D.expect_ext (E.run (local_run p (PG.sodh_implementation (R.record h) ml bit q) l)
        (KG.cca_checked h.R.kem) users) (fun z -> big (X.merge z)) (merged big)

(* ---------------------------------------------------------------------- *)
(* Initial state.                                                           *)

let no_exp (o:nat) : option nat = None

let inv_initial (h:R.hybrid)
  : Lemma (requires R.codec_laws h.R.codec) (ensures inv h (local_initial, KG.cca_initial))
  = ()

let project_initial (h:R.hybrid)
  : Lemma (project h (local_initial, KG.cca_initial) == B.initial)
  = F.abstract_ext #nat #(fun _ -> option nat) (exps h KG.cca_initial []) no_exp;
    assert (exps h KG.cca_initial [] == (fun (o:nat) -> exps h KG.cca_initial [] o))
      by (FStar.Tactics.trefl ());
    assert (no_exp == (fun (o:nat) -> no_exp o)) by (FStar.Tactics.trefl ());
    assert (B.initial == PJ.set_exp no_exp B.initial)
      by (FStar.Tactics.norm [delta_only [`%B.initial; `%PJ.set_exp; `%no_exp]; iota; zeta];
          FStar.Tactics.trefl ())
