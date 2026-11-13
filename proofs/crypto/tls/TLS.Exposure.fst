module TLS.Exposure

open FStar.Real
open TLS.Types
module D = SSProve.Distribution
module O = SSProve.Oracle
module G = SSProve.Game
module W = SSProve.Word
module Dep = TLS.Dependencies

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

// A projection of the source GET interface after deriving ESALT from ES.
type query = | GetES | GetESALT
unfold let response (key:Type0) (_:query) = key

let read (#key:Type0) (q:query) (state:key & key)
  : D.dist (response key q & (key & key)) =
  D.Return ((match q with | GetES -> fst state | GetESALT -> snd state),state)

let adversary (#key:eqtype) (derive:key -> key) : O.code query (response key) bool =
  O.Call #query #(response key) GetES (fun parent ->
    O.Call #query #(response key) GetESALT (fun child ->
      O.Ret (child = derive parent)))

let run_attack (#key:eqtype) (derive:key -> key) (state:key & key)
  : Lemma (O.run (adversary derive) read state ==
    D.Return (snd state = derive (fst state),state))
  = assert (O.run (adversary derive) read state ==
      D.Return (snd state = derive (fst state),state)) by (FStar.Tactics.trefl ())

unfold let consistent (#key:eqtype) (derive:key -> key) (pair:key & key) : bool =
  snd pair = derive (fst pair)

let observation (#key:eqtype) (derive:key -> key) (states:D.dist (key & key))
  : Lemma (D.probability (O.observe (adversary derive) read states) (fun b -> b) ==
    D.probability states (consistent derive))
  = assert (O.observe (adversary derive) read states ==
      D.bind states (fun state -> D.map fst (O.run (adversary derive) read state)))
      by (FStar.Tactics.trefl ());
    D.expect_bind states (fun state -> D.map fst (O.run (adversary derive) read state))
      (D.indicator (fun b -> b));
    let per_state (state:key & key) : Lemma
      (D.expect (D.map fst (O.run (adversary derive) read state)) (D.indicator (fun b -> b)) ==
       D.indicator (consistent derive) state)
      = run_attack derive state in
    FStar.Classical.forall_intro per_state;
    D.expect_ext states
      (fun state -> D.expect (D.map fst (O.run (adversary derive) read state))
        (D.indicator (fun b -> b)))
      (D.indicator (consistent derive))

unfold let real_state (#key:eqtype) (parents:D.dist key) (derive:key -> key) : D.dist (key & key) =
  D.map (fun parent -> (parent,derive parent)) parents

unfold let ideal_state (#key:eqtype) (parents samples:D.dist key) : D.dist (key & key) =
  D.bind parents (fun parent -> D.map (fun child -> (parent,child)) samples)

let real_success (#key:eqtype) (parents:D.dist key) (derive:key -> key)
  : Lemma
      (requires D.mass parents == 1.0R)
      (ensures D.probability
        (O.observe (adversary derive) read (real_state parents derive)) (fun b -> b) == 1.0R)
  = observation derive (real_state parents derive);
    D.expect_map_as parents (fun parent -> (parent,derive parent))
      (D.indicator (consistent derive)) (fun _ -> 1.0R)

let ideal_success (#key:eqtype) (parents samples:D.dist key) (derive:key -> key) (p:real)
  (point_probability:(target:key -> Lemma
    (D.probability samples (fun child -> child = target) == p)))
  : Lemma
      (requires D.mass parents == 1.0R)
      (ensures D.probability
        (O.observe (adversary derive) read (ideal_state parents samples)) (fun b -> b) == p)
  = observation derive (ideal_state parents samples);
    D.expect_bind parents (fun parent -> D.map (fun child -> (parent,child)) samples)
      (D.indicator (consistent derive));
    let per_parent (parent:key) : Lemma
      (D.expect (D.map (fun child -> (parent,child)) samples)
        (D.indicator (consistent derive)) == p)
      = point_probability (derive parent);
        D.expect_map_as samples (fun child -> (parent,child))
          (D.indicator (consistent derive)) (D.indicator (fun child -> child = derive parent)) in
    FStar.Classical.forall_intro per_parent;
    D.expect_ext parents
      (fun parent -> D.expect (D.map (fun child -> (parent,child)) samples)
        (D.indicator (consistent derive))) (fun _ -> p);
    D.expect_scale parents p (fun _ -> 1.0R);
    D.expect_ext parents (fun _ -> p *. 1.0R) (fun _ -> p)

let exposed_parent_attack (#n:pos) (parents:D.dist (W.word n)) (derive:W.word n -> W.word n)
  : Lemma
      (requires D.mass parents == 1.0R)
      (ensures
        D.probability (O.observe (adversary derive) read (real_state parents derive))
          (fun b -> b) == 1.0R /\
        D.probability (O.observe (adversary derive) read (ideal_state parents (W.uniform n)))
          (fun b -> b) == W.point_mass n /\
        not (G.indistinguishable
          (O.observe (adversary derive) read (real_state parents derive))
          (O.observe (adversary derive) read (ideal_state parents (W.uniform n)))
          (fun b -> b) 0.25R))
  = real_success parents derive;
    ideal_success parents (W.uniform n) derive (W.point_mass n) (W.uniform_point #n);
    W.point_mass_bounds n

let source_exports_parent_and_child () : Lemma
  (FStar.List.Tot.mem ES Dep.source_output_names /\
   FStar.List.Tot.mem ESALT Dep.source_output_names /\
   Dep.parents ESALT == (ES,BOT))
  = assert_norm (FStar.List.Tot.mem ES Dep.source_output_names /\
      FStar.List.Tot.mem ESALT Dep.source_output_names /\
      Dep.parents ESALT == (ES,BOT))
