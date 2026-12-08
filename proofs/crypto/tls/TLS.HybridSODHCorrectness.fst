module TLS.HybridSODHCorrectness

(* The decryption-failure (delta) hop.

   [checked_implementation] is SODH for the hybrid record, except that
   generating a responder share for an initiator x first reads x's exponent
   and aborts if the sampled coins make decapsulation under x's key fail.
   In the checked game every honest pair stores the same value whichever
   side combines first (TLS.HybridSODHRecord.agreement).

   Theorem [delta_hop]: for an SODH adversary making at most n queries,
     |Pr[SODH_b(record h) -> 1] - Pr[Checked_b(h) -> 1]| <= n * delta
   for both b, by up-to-abort domination (TLS.HybridSODHDomination). *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module G = SSProve.Game
module QB = SSProve.QueryBound
module H = TLS.Handles
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module KG = TLS.KEMGames
module R = TLS.HybridSODHRecord
module Dom = TLS.HybridSODHDomination

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let generate_rest (dh:Core.dh) (g e:nat) : O.code B.request B.response nat =
  if dh.Core.origin (dh.Core.public_share g e) <> g then O.Fail
  else O.Call (B.WriteExponent (dh.Core.public_share g e) e) (fun _ -> O.Ret (dh.Core.public_share g e))

let generate_unfold (dh:Core.dh) (g:nat)
  : Lemma (Core.generate dh g ==
      O.bind #B.request #B.response #nat #nat (O.sample (dh.Core.sample_exponent g)) (generate_rest dh g))
  = assert (Core.generate dh g ==
      O.bind #B.request #B.response #nat #nat (O.sample (dh.Core.sample_exponent g)) (generate_rest dh g))
      by (FStar.Tactics.norm [delta_only [`%Core.generate; `%generate_rest]]; FStar.Tactics.trefl ())

(* The bad event: x's exponent is an initiator seed for x's encapsulation
   key, and the responder coins make its decapsulation fail. *)
let bad (h:R.hybrid) (x:nat) (stored:option nat) (e:nat) : bool =
  let c = h.R.codec in
  match stored with
  | Some ex ->
    c.R.kind ex = R.InitSeed &&
    h.R.kem.KG.encapsulation_key (c.R.init_kseed ex) = c.R.init_ek x &&
    R.decaps_fails h.R.kem (c.R.init_kseed ex) (c.R.resp_coins e)
  | None -> false

let target (h:R.hybrid) (g:nat) : nat =
  if g >= h.R.codec.R.base then g - h.R.codec.R.base else 0

let checked_rest (h:R.hybrid) (g e:nat) : O.code B.request B.response nat =
  let x = target h g in
  O.Call (B.ReadExponent x) (fun (stored:option nat) ->
    if bad h x stored e then O.Fail else generate_rest (R.record h) g e)

let checked_generate (h:R.hybrid) (g:nat) : O.code B.request B.response nat =
  if R.responder_group h.R.codec g then
    O.bind #B.request #B.response #nat #nat
      (O.sample ((R.record h).Core.sample_exponent g)) (checked_rest h g)
  else Core.generate (R.record h) g

let checked_implementation (h:R.hybrid) (max_level:nat) (bit:bool) (q:PG.sodh_request)
  : O.code B.request B.response (PG.sodh_response q) =
  match q as q' returns O.code B.request B.response (PG.sodh_response q') with
  | PG.GenerateDH g -> checked_generate h g
  | _ -> PG.sodh_implementation (R.record h) max_level bit q

let checked_observe (p:C.primitives) (h:R.hybrid) (max_level:nat) (bit:bool)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool) : D.dist bool =
  E.observe (O.link adversary (checked_implementation h max_level bit))
    (B.step p PG.sodh_policy) (D.Return B.initial) on_win

(* ---------------------------------------------------------------------- *)

unfold let core_step (p:C.primitives) = B.step p PG.sodh_policy

unfold let lifted (p:C.primitives)
  (impl:(q:PG.sodh_request -> O.code B.request B.response (PG.sodh_response q)))
  : E.handler PG.sodh_request PG.sodh_response B.state =
  fun q s -> E.run (impl q) (core_step p) s

let read_exponent_run (p:C.primitives) (x:nat) (k:option nat -> O.code B.request B.response nat)
  (s:B.state) (f:E.result (nat & B.state) -> Tot real)
  : Lemma (D.expect (E.run (O.Call (B.ReadExponent x) k) (core_step p) s) f ==
           D.expect (E.run (k (s.B.exponents x)) (core_step p) s) f)
  = assert (E.run (O.Call (B.ReadExponent x) k) (core_step p) s ==
      E.bind (core_step p (B.ReadExponent x) s) (fun vs -> E.run (k (fst vs)) (core_step p) (snd vs)))
      by (FStar.Tactics.trefl ());
    assert_norm (core_step p (B.ReadExponent x) s == D.Return (E.Normal (s.B.exponents x, s)));
    E.expect_bind (core_step p (B.ReadExponent x) s)
      (fun vs -> E.run (k (fst vs)) (core_step p) (snd vs)) f

let checked_rest_run (p:C.primitives) (h:R.hybrid) (g e:nat) (s:B.state)
  (f:E.result (nat & B.state) -> Tot real)
  : Lemma (D.expect (E.run (checked_rest h g e) (core_step p) s) f ==
           (if bad h (target h g) (s.B.exponents (target h g)) e then 0.0R
            else D.expect (E.run (generate_rest (R.record h) g e) (core_step p) s) f))
  = let x = target h g in
    read_exponent_run p x
      (fun (stored:option nat) -> if bad h x stored e then O.Fail else generate_rest (R.record h) g e) s f

(* Per-call domination and loss for Generate on a responder group. *)
let generate_compare (p:C.primitives) (h:R.hybrid) (g:nat) (s:B.state)
  (f:E.result (nat & B.state) -> Tot real)
  : Lemma
      (requires R.responder_group h.R.codec g)
      (ensures
        D.expect (E.run (checked_generate h g) (core_step p) s) f ==
          D.expect ((R.record h).Core.sample_exponent g) (fun e ->
            if bad h (target h g) (s.B.exponents (target h g)) e then 0.0R
            else D.expect (E.run (generate_rest (R.record h) g e) (core_step p) s) f) /\
        D.expect (E.run (Core.generate (R.record h) g) (core_step p) s) f ==
          D.expect ((R.record h).Core.sample_exponent g) (fun e ->
            D.expect (E.run (generate_rest (R.record h) g e) (core_step p) s) f))
  = let dh = R.record h in
    let x = target h g in
    assert (checked_generate h g ==
      O.bind #B.request #B.response #nat #nat (O.sample (dh.Core.sample_exponent g)) (checked_rest h g));
    E.run_sample_bind (dh.Core.sample_exponent g) (checked_rest h g) (core_step p) s f;
    assert (D.expect (E.run (checked_generate h g) (core_step p) s) f ==
      D.expect (E.run (O.bind #B.request #B.response #nat #nat (O.sample (dh.Core.sample_exponent g)) (checked_rest h g)) (core_step p) s) f);
    assert (D.expect (E.run (checked_generate h g) (core_step p) s) f ==
      D.expect (dh.Core.sample_exponent g) (fun e -> D.expect (E.run (checked_rest h g e) (core_step p) s) f));
    FStar.Classical.forall_intro (fun e -> checked_rest_run p h g e s f);
    D.expect_ext (dh.Core.sample_exponent g)
      (fun e -> D.expect (E.run (checked_rest h g e) (core_step p) s) f)
      (fun e -> if bad h (target h g) (s.B.exponents (target h g)) e then 0.0R
        else D.expect (E.run (generate_rest (R.record h) g e) (core_step p) s) f);
    assert (D.expect (E.run (checked_generate h g) (core_step p) s) f ==
          D.expect ((R.record h).Core.sample_exponent g) (fun e ->
            if bad h (target h g) (s.B.exponents (target h g)) e then 0.0R
            else D.expect (E.run (generate_rest (R.record h) g e) (core_step p) s) f));
    generate_unfold (R.record h) g;
    E.run_sample_bind ((R.record h).Core.sample_exponent g) (generate_rest (R.record h) g) (core_step p) s f

(* Probability of the bad event over responder exponents is at most delta. *)

let bad_coins (h:R.hybrid) (x:nat) (stored:option nat) (co:nat) : bool =
  match stored with
  | Some ex ->
    h.R.codec.R.kind ex = R.InitSeed &&
    h.R.kem.KG.encapsulation_key (h.R.codec.R.init_kseed ex) = h.R.codec.R.init_ek x &&
    R.decaps_fails h.R.kem (h.R.codec.R.init_kseed ex) co
  | None -> false

let responder_exponent (h:R.hybrid) (g:nat)
  : Lemma (requires R.codec_laws h.R.codec /\ R.responder_group h.R.codec g)
      (ensures (R.record h).Core.sample_exponent g == D.bind h.R.kem.KG.coins (R.resp_dist h))
  = ()

let bad_seed (h:R.hybrid) (x:nat) (stored:option nat) (co cs:nat)
  : Lemma (requires R.codec_laws h.R.codec)
      (ensures bad h x stored (h.R.codec.R.resp_seed co cs) == bad_coins h x stored co)
  = ()

let inner_bound (h:R.hybrid) (x:nat) (stored:option nat) (co:nat)
  : Lemma (requires R.codec_laws h.R.codec)
      (ensures D.probability (R.resp_dist h co) (bad h x stored) <=.
               D.indicator (bad_coins h x stored) co)
  = let cl = h.R.classical.R.csample in
    let v = D.indicator (bad_coins h x stored) co in
    D.expect_map cl (R.resp_exponent h co) (D.indicator (bad h x stored));
    FStar.Classical.forall_intro (bad_seed h x stored co);
    D.expect_ext cl (fun cs -> D.indicator (bad h x stored) (R.resp_exponent h co cs))
      (fun _ -> v *. 1.0R);
    D.expect_scale cl v (fun _ -> 1.0R);
    Dom.mass_le_one cl;
    Dom.scale_le v (D.mass cl)

let zero_probability (#a:Type0) (d:D.dist a) (event:a -> bool) (delta:real)
  : Lemma (requires (forall x. event x == false) /\ 0.0R <=. delta)
      (ensures D.probability d event <=. delta)
  = D.expect_scale d 0.0R (fun _ -> 1.0R);
    D.expect_ext d (D.indicator event) (fun _ -> 0.0R *. 1.0R)

let same_probability (#a:Type0) (d:D.dist a) (e1 e2:a -> bool)
  : Lemma (requires forall x. e1 x == e2 x)
      (ensures D.probability d e1 == D.probability d e2)
  = D.expect_ext d (D.indicator e1) (D.indicator e2)

let delta_nonneg (k:KG.kem) (delta:real)
  : Lemma (requires R.delta_correct k delta) (ensures 0.0R <=. delta)
  = R.failure_probability_bounds k 0;
    assert (R.failure_probability k 0 <=. delta)

let coins_bound (h:R.hybrid) (x:nat) (stored:option nat) (delta:real)
  : Lemma (requires R.delta_correct h.R.kem delta)
      (ensures D.probability h.R.kem.KG.coins (bad_coins h x stored) <=. delta)
  = delta_nonneg h.R.kem delta;
    match stored with
    | Some ex ->
      if h.R.codec.R.kind ex = R.InitSeed &&
         h.R.kem.KG.encapsulation_key (h.R.codec.R.init_kseed ex) = h.R.codec.R.init_ek x
      then begin
        R.failure_probability_eq h.R.kem (h.R.codec.R.init_kseed ex) (bad_coins h x stored);
        assert (R.failure_probability h.R.kem (h.R.codec.R.init_kseed ex) <=. delta)
      end
      else zero_probability h.R.kem.KG.coins (bad_coins h x stored) delta
    | None -> zero_probability h.R.kem.KG.coins (bad_coins h x stored) delta

let bad_probability (h:R.hybrid) (g:nat) (stored:option nat) (delta:real)
  : Lemma
      (requires R.codec_laws h.R.codec /\ R.responder_group h.R.codec g /\
        R.delta_correct h.R.kem delta)
      (ensures D.probability ((R.record h).Core.sample_exponent g)
                 (bad h (target h g) stored) <=. delta)
  = responder_exponent h g;
    D.expect_bind h.R.kem.KG.coins (R.resp_dist h) (D.indicator (bad h (target h g) stored));
    FStar.Classical.forall_intro (inner_bound h (target h g) stored);
    D.supported_all h.R.kem.KG.coins (fun co ->
      D.probability (R.resp_dist h co) (bad h (target h g) stored) <=.
      D.indicator (bad_coins h (target h g) stored) co);
    D.expect_mono h.R.kem.KG.coins
      (fun co -> D.probability (R.resp_dist h co) (bad h (target h g) stored))
      (D.indicator (bad_coins h (target h g) stored));
    coins_bound h (target h g) stored delta

(* ---------------------------------------------------------------------- *)
(* Per-request domination and loss.                                         *)

let generate_pointwise (p:C.primitives) (h:R.hybrid) (g:nat) (s:B.state)
  (f:E.result (nat & B.state) -> Tot real) (e:nat)
  : Lemma (requires Dom.nonneg f)
      (ensures (let x = D.expect (E.run (generate_rest (R.record h) g e) (core_step p) s) f in
        0.0R <=. x /\
        (if bad h (target h g) (s.B.exponents (target h g)) e then 0.0R else x) <=. x))
  = Dom.expect_nonneg (E.run (generate_rest (R.record h) g e) (core_step p) s) f

let generate_dominated (p:C.primitives) (h:R.hybrid) (g:nat) (s:B.state)
  (f:E.result (nat & B.state) -> Tot real)
  : Lemma (requires Dom.nonneg f)
      (ensures D.expect (E.run (checked_generate h g) (core_step p) s) f <=.
               D.expect (E.run (Core.generate (R.record h) g) (core_step p) s) f)
  = if R.responder_group h.R.codec g then begin
      generate_compare p h g s f;
      FStar.Classical.forall_intro (FStar.Classical.move_requires (generate_pointwise p h g s f));
      D.supported_all ((R.record h).Core.sample_exponent g) (fun e ->
        (if bad h (target h g) (s.B.exponents (target h g)) e then 0.0R
         else D.expect (E.run (generate_rest (R.record h) g e) (core_step p) s) f) <=.
        D.expect (E.run (generate_rest (R.record h) g e) (core_step p) s) f);
      D.expect_mono ((R.record h).Core.sample_exponent g)
        (fun e -> if bad h (target h g) (s.B.exponents (target h g)) e then 0.0R
          else D.expect (E.run (generate_rest (R.record h) g e) (core_step p) s) f)
        (fun e -> D.expect (E.run (generate_rest (R.record h) g e) (core_step p) s) f)
    end
    else ()

let rest_mass (p:C.primitives) (h:R.hybrid) (g:nat) (s:B.state) (e:nat) : real =
  D.mass (E.run (generate_rest (R.record h) g e) (core_step p) s)

let bad_at (h:R.hybrid) (g:nat) (s:B.state) (e:nat) : bool =
  bad h (target h g) (s.B.exponents (target h g)) e

let filtered_mass (p:C.primitives) (h:R.hybrid) (g:nat) (s:B.state) (e:nat) : real =
  if bad_at h g s e then 0.0R else rest_mass p h g s e

let bad_indicator (h:R.hybrid) (g:nat) (s:B.state) (e:nat) : real =
  if bad_at h g s e then 1.0R else 0.0R

let filtered_plus (p:C.primitives) (h:R.hybrid) (g:nat) (s:B.state) (e:nat) : real =
  filtered_mass p h g s e +. bad_indicator h g s e

let generate_loss_pointwise (p:C.primitives) (h:R.hybrid) (g:nat) (s:B.state) (e:nat)
  : Lemma (rest_mass p h g s e <=. filtered_plus p h g s e)
  = Dom.mass_le_one (E.run (generate_rest (R.record h) g e) (core_step p) s)

let generate_loss (p:C.primitives) (h:R.hybrid) (g:nat) (s:B.state) (delta:real)
  : Lemma (requires R.codec_laws h.R.codec /\ R.delta_correct h.R.kem delta)
      (ensures D.mass (E.run (Core.generate (R.record h) g) (core_step p) s) <=.
               D.mass (E.run (checked_generate h g) (core_step p) s) +. delta)
  = delta_nonneg h.R.kem delta;
    if R.responder_group h.R.codec g then begin
      generate_compare p h g s (fun _ -> 1.0R);
      D.expect_ext ((R.record h).Core.sample_exponent g)
        (fun e -> if bad h (target h g) (s.B.exponents (target h g)) e then 0.0R
          else D.expect (E.run (generate_rest (R.record h) g e) (core_step p) s) (fun _ -> 1.0R))
        (filtered_mass p h g s);
      D.expect_ext ((R.record h).Core.sample_exponent g)
        (fun e -> D.expect (E.run (generate_rest (R.record h) g e) (core_step p) s) (fun _ -> 1.0R))
        (rest_mass p h g s);
      FStar.Classical.forall_intro (generate_loss_pointwise p h g s);
      D.supported_all ((R.record h).Core.sample_exponent g)
        (fun e -> rest_mass p h g s e <=. filtered_plus p h g s e);
      D.expect_mono ((R.record h).Core.sample_exponent g) (rest_mass p h g s) (filtered_plus p h g s);
      D.expect_add ((R.record h).Core.sample_exponent g) (filtered_mass p h g s) (bad_indicator h g s);
      D.expect_ext ((R.record h).Core.sample_exponent g)
        (fun e -> filtered_mass p h g s e +. bad_indicator h g s e) (filtered_plus p h g s);
      D.expect_ext ((R.record h).Core.sample_exponent g)
        (bad_indicator h g s) (D.indicator (bad h (target h g) (s.B.exponents (target h g))));
      bad_probability h g (s.B.exponents (target h g)) delta
    end
    else ()

(* ---------------------------------------------------------------------- *)
(* Lifting to all SODH requests.                                            *)

let generate_request (h:R.hybrid) (max_level:nat) (bit:bool) (g:nat)
  : Lemma (PG.sodh_implementation (R.record h) max_level bit (PG.GenerateDH g) ==
           Core.generate (R.record h) g /\
           checked_implementation h max_level bit (PG.GenerateDH g) == checked_generate h g)
  = assert_norm (PG.sodh_implementation (R.record h) max_level bit (PG.GenerateDH g) ==
           Core.generate (R.record h) g)

let request_dominated (p:C.primitives) (h:R.hybrid) (max_level:nat) (bit:bool)
  (q:PG.sodh_request) (s:B.state)
  : Lemma (Dom.dominated
      (E.run (checked_implementation h max_level bit q) (core_step p) s)
      (E.run (PG.sodh_implementation (R.record h) max_level bit q) (core_step p) s))
  = match q with
    | PG.GenerateDH g ->
      generate_request h max_level bit g;
      FStar.Classical.forall_intro
        (FStar.Classical.move_requires (generate_dominated p h g s))
    | _ -> ()

let generate_loss_total (p:C.primitives) (h:R.hybrid) (g:nat) (s:B.state) (delta:real)
  : Lemma (requires R.codec_laws h.R.codec /\ R.delta_correct h.R.kem delta)
      (ensures Dom.total_mass (E.run (Core.generate (R.record h) g) (core_step p) s) <=.
               Dom.total_mass (E.run (checked_generate h g) (core_step p) s) +. delta)
  = generate_loss p h g s delta;
    Dom.total_mass_mass (E.run (Core.generate (R.record h) g) (core_step p) s);
    Dom.total_mass_mass (E.run (checked_generate h g) (core_step p) s)

let generate_total (p:C.primitives) (h:R.hybrid) (max_level:nat) (bit:bool) (g:nat) (s:B.state)
  : Lemma (Dom.total_mass (E.run (PG.sodh_implementation (R.record h) max_level bit (PG.GenerateDH g)) (core_step p) s) ==
           Dom.total_mass (E.run (Core.generate (R.record h) g) (core_step p) s) /\
           Dom.total_mass (E.run (checked_implementation h max_level bit (PG.GenerateDH g)) (core_step p) s) ==
           Dom.total_mass (E.run (checked_generate h g) (core_step p) s))
  = assert (Dom.total_mass (E.run (PG.sodh_implementation (R.record h) max_level bit (PG.GenerateDH g)) (core_step p) s) ==
           Dom.total_mass (E.run (Core.generate (R.record h) g) (core_step p) s))
      by (FStar.Tactics.norm [delta_only [`%PG.sodh_implementation; `%Core.implementation]; iota; zeta];
          FStar.Tactics.trefl ());
    assert (Dom.total_mass (E.run (checked_implementation h max_level bit (PG.GenerateDH g)) (core_step p) s) ==
           Dom.total_mass (E.run (checked_generate h g) (core_step p) s))
      by (FStar.Tactics.norm [delta_only [`%checked_implementation]; iota; zeta];
          FStar.Tactics.trefl ())

let request_loss (p:C.primitives) (h:R.hybrid) (max_level:nat) (bit:bool) (delta:real)
  (q:PG.sodh_request) (s:B.state)
  : Lemma (requires R.codec_laws h.R.codec /\ R.delta_correct h.R.kem delta)
      (ensures
        Dom.total_mass (E.run (PG.sodh_implementation (R.record h) max_level bit q) (core_step p) s) <=.
        Dom.total_mass (E.run (checked_implementation h max_level bit q) (core_step p) s) +. delta)
  = delta_nonneg h.R.kem delta;
    match q with
    | PG.GenerateDH g ->
      generate_loss_total p h g s delta;
      generate_total p h max_level bit g s
    | _ -> ()

(* The delta hop. *)
let delta_hop (p:C.primitives) (h:R.hybrid) (max_level:nat) (bit:bool)
  (adversary:O.code PG.sodh_request PG.sodh_response bool) (on_win:bool)
  (delta:real) (n:nat)
  : Lemma
      (requires R.codec_laws h.R.codec /\ R.delta_correct h.R.kem delta /\
        QB.bounded adversary n)
      (ensures G.indistinguishable
        (PG.sodh_observe p (R.record h) max_level bit adversary on_win)
        (checked_observe p h max_level bit adversary on_win)
        (fun b -> b) (of_int n *. delta))
  = delta_nonneg h.R.kem delta;
    FStar.Classical.forall_intro_2 (request_dominated p h max_level bit);
    FStar.Classical.forall_intro_2
      (fun q s -> FStar.Classical.move_requires (request_loss p h max_level bit delta q) s);
    Dom.linked_removal adversary (checked_implementation h max_level bit)
      (PG.sodh_implementation (R.record h) max_level bit) (core_step p) B.initial on_win delta n
