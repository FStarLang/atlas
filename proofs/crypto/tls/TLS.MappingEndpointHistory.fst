module TLS.MappingEndpointHistory

open TLS.Types
module H = TLS.Handles
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Log = TLS.Log
module Map = TLS.Mapping
module Normal = TLS.MappingNormal
module Domain = TLS.MappingDomain
module Coverage = TLS.MappingCoverage
module MC = TLS.MappingCorrespondence
module History = TLS.MappingHistory
module State = TLS.EndpointState
module EP = TLS.EndpointPolicies
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare
module Prefix = SSProve.HoarePrefix
module Context = SSProve.Context

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let core_step (p:C.primitives) (dh:Core.dh) (limit:nat) : E.handler Core.request Core.response B.state =
  fun q s -> E.run (Core.implementation dh true limit q) (B.step p (EP.endpoint limit)) s

let invariant (limit:nat) (m:Map.table) (s:B.state) : prop =
  State.invariant limit s /\ History.invariant m s /\ Coverage.invariant m s

let relation (limit:nat) (m:Map.table) (s:B.state) (next_m:Map.table) (next:B.state) : prop =
  invariant limit next_m next /\ History.extends m next_m /\ State.extensions s next

unfold let post (#a:Type0) (limit:nat) (m:Map.table) (s:B.state) (q:Core.request)
  (result:E.result (a & Map.table)) (next:B.state) : prop =
  match result with
  | E.Win -> True
  | E.Normal (_,next_m) -> relation limit m s next_m next /\ Domain.changed q m next_m

let frame (limit:nat) (m:Map.table) (before after:B.state)
  : Lemma
      (requires invariant limit m before /\ State.invariant limit after /\ State.extensions before after /\
        Coverage.born_at H.ZeroSalt before after)
      (ensures relation limit m before m after)
  = History.frame m before after;
    Coverage.frame m before after

let ret_frame (#a:Type0) (p:C.primitives) (dh:Core.dh) (limit:nat) (m:Map.table)
  (before after:B.state) (q:Core.request) (value:a)
  : Lemma
      (requires invariant limit m before /\ State.invariant limit after /\ State.extensions before after /\
        Coverage.born_at H.ZeroSalt before after)
      (ensures Hoare.wp (O.Ret (E.Normal (value,m))) (core_step p dh limit) (post #a limit m before q) after)
  = frame limit m before after;
    Domain.reflexive q m;
    Prefix.ret #Core.request #(E.result (a & Map.table)) #B.state #Core.response
      (E.Normal (value,m)) (core_step p dh limit) (post #a limit m before q) after

let remember (p:C.primitives) (dh:Core.dh) (limit:nat) (m:Map.table) (before after:B.state)
  (q:Core.request) (h:H.handle) (translated:H.raw) (target:H.handle)
  : Lemma
      (requires invariant limit m before /\ State.invariant limit after /\ State.extensions before after /\
        MC.translate m h == Some translated /\ Log.query translated (after.stores (H.name_of h)).log == Some target /\
        Domain.created q h /\ Coverage.born_at translated before after)
      (ensures Hoare.wp (Map.remember m h target) (core_step p dh limit) (post #H.handle limit m before q) after)
  = if H.name_of h = H.name_of target then (
      History.advance limit m before after h translated target;
      State.homomorphic limit (Map.put m h target) after;
      History.translate m (Map.put m h target) h translated;
      MC.shape (Map.put m h target) h;
      Coverage.image (Map.put m h target) h translated target;
      Coverage.advance m (Map.put m h target) before after h translated target;
      assert (invariant limit (Map.put m h target) after);
      assert (relation limit m before (Map.put m h target) after);
      Domain.put q m h target;
      Prefix.ret #Core.request #(E.result (H.handle & Map.table)) #B.state #Core.response
        (E.Normal (h,Map.put m h target)) (core_step p dh limit) (post #H.handle limit m before q) after;
      Map.remember_returns_original m h target
    )

#push-options "--fuel 1 --ifuel 1"
let implementation (p:C.primitives) (dh:Core.dh) (original_limit limit:nat)
  (q:Core.request) (m:Map.table) (s:B.state)
  : Lemma
      (requires invariant limit m s)
      (ensures Hoare.wp (Map.implementation original_limit q m) (core_step p dh limit)
        (post #(Core.response q) limit m s q) s)
  = (match q as request returns
      (m:Map.table -> s:B.state{invariant limit m s} ->
        Lemma (Hoare.wp (Map.implementation original_limit request m) (core_step p dh limit)
          (post #(Core.response request) limit m s request) s)) with
    | Core.Register id a honest key -> fun m s ->
      let h = H.ApplicationPSK id a in
      Normal.register original_limit m id a honest key;
      State.core p dh limit (Core.Register id a honest key) s;
      Hoare.call_rule #Core.request #(E.result (H.handle & Map.table)) #B.state #Core.response (Core.Register id a honest key)
        (fun target -> Map.remember m (H.ApplicationPSK id a) target) (core_step p dh limit) (State.post limit s (Core.Register id a honest key))
        (post #H.handle limit m s (Core.Register id a honest key))
        (fun target next -> remember p dh limit m s next (Core.Register id a honest key) h h target) s
    | Core.Generate group -> fun m s ->
      Normal.generate original_limit m group;
      State.core p dh limit (Core.Generate group) s;
      Hoare.call_rule #Core.request #(E.result (nat & Map.table)) #B.state #Core.response (Core.Generate group)
        (fun value -> O.Ret (E.Normal (value,m))) (core_step p dh limit) (State.post limit s (Core.Generate group))
        (post #nat limit m s (Core.Generate group))
        (fun value next -> ret_frame p dh limit m s next (Core.Generate group) value) s
    | Core.Combine x y -> fun m s ->
      let h = H.dh_handle x y in
      Normal.combine original_limit m x y;
      State.core p dh limit (Core.Combine x y) s;
      Hoare.call_rule #Core.request #(E.result (H.handle & Map.table)) #B.state #Core.response (Core.Combine x y)
        (fun target -> match m (H.dh_handle x y) with
         | None -> Map.remember m (H.dh_handle x y) target
         | Some _ -> O.Ret (E.Normal (H.dh_handle x y,m)))
        (core_step p dh limit) (State.post limit s (Core.Combine x y)) (post #H.handle limit m s (Core.Combine x y))
        (fun target next -> match m h with
          | None -> remember p dh limit m s next (Core.Combine x y) h h target
          | Some _ -> ret_frame p dh limit m s next (Core.Combine x y) h) s
    | Core.Extract n left right -> fun m s ->
      let h = H.Extract n left right in
      if not (H.valid h) || H.level h > original_limit then ()
      else (match m left with
        | None ->
          Normal.extract_missing original_limit m n left right;
          Prefix.fail #Core.request #(E.result (H.handle & Map.table)) #B.state #Core.response
            (core_step p dh limit) (post #H.handle limit m s (Core.Extract n left right)) s
        | Some left' -> (match m right with
        | None ->
          Normal.extract_missing original_limit m n left right;
          Prefix.fail #Core.request #(E.result (H.handle & Map.table)) #B.state #Core.response
            (core_step p dh limit) (post #H.handle limit m s (Core.Extract n left right)) s
        | Some right' ->
          Normal.extract original_limit m n left right left' right';
          State.core p dh limit (Core.Extract n left' right') s;
          Hoare.call_rule #Core.request #(E.result (H.handle & Map.table)) #B.state #Core.response (Core.Extract n left' right')
            (fun target -> Map.remember m (H.Extract n left right) target) (core_step p dh limit) (State.post limit s (Core.Extract n left' right'))
            (post #H.handle limit m s (Core.Extract n left right))
            (fun target next -> remember p dh limit m s next (Core.Extract n left right) h (H.Extract n left' right') target) s
        ))
    | Core.Expand n parent resuming args -> fun m s ->
      (match Core.label n resuming with
       | None -> ()
       | Some label ->
         let h = H.Expand n label parent args in
         if not (H.valid h) || H.level h > original_limit then ()
         else (match m parent with
           | None -> ()
           | Some parent' ->
             Normal.expand original_limit m n parent resuming args label parent';
             State.core p dh limit (Core.Expand n parent' resuming args) s;
             Hoare.call_rule #Core.request #(E.result (H.handle & Map.table)) #B.state #Core.response (Core.Expand n parent' resuming args)
               (fun target -> Map.remember m (H.Expand n label parent args) target) (core_step p dh limit)
               (State.post limit s (Core.Expand n parent' resuming args))
               (post #H.handle limit m s (Core.Expand n parent resuming args))
               (fun target next -> remember p dh limit m s next (Core.Expand n parent resuming args)
                 h (H.Expand n label parent' args) target) s))
    | Core.GetOutput h -> fun m s ->
      (match m h with
       | None -> ()
       | Some canonical ->
         Normal.get original_limit m h canonical;
         State.core p dh limit (Core.GetOutput canonical) s;
         Hoare.call_rule #Core.request #(E.result ((TLS.Store.tagged & bool) & Map.table)) #B.state #Core.response (Core.GetOutput canonical)
           (fun value -> O.Ret (E.Normal (value,m))) (core_step p dh limit) (State.post limit s (Core.GetOutput canonical))
           (post #(TLS.Store.tagged & bool) limit m s (Core.GetOutput h))
           (fun value next -> ret_frame p dh limit m s next (Core.GetOutput h) value) s)) m s
#pop-options

let step (p:C.primitives) (dh:Core.dh) (original_limit limit:nat)
  (q:Core.request) (state:Map.table & B.state)
  : Lemma
      (requires invariant limit (fst state) (snd state))
      (ensures D.supported
        (Context.interpret (Map.implementation original_limit) (core_step p dh limit) q state)
        (Hoare.outcome #(Core.response q) (fun _ next -> invariant limit (fst next) (snd next))))
  = let m,s = state in
    let program = Map.implementation original_limit q m in
    let d = E.run program (core_step p dh limit) s in
    implementation p dh original_limit limit q m s;
    Hoare.sound program (core_step p dh limit) (post #(Core.response q) limit m s q) s;
    let per_result (x:E.result (E.result (Core.response q & Map.table) & B.state){
        Hoare.outcome (post #(Core.response q) limit m s q) x}) : Lemma
      (Hoare.outcome #(Core.response q) (fun _ next -> invariant limit (fst next) (snd next)) (Context.merge x))
      = match x with | E.Win | E.Normal (E.Win,_) | E.Normal (E.Normal _,_) -> () in
    FStar.Classical.forall_intro per_result;
    D.supported_mono d (Hoare.outcome (post #(Core.response q) limit m s q))
      (fun x -> Hoare.outcome #(Core.response q) (fun _ next -> invariant limit (fst next) (snd next)) (Context.merge x));
    D.supported_map d Context.merge (Hoare.outcome #(Core.response q) (fun _ next -> invariant limit (fst next) (snd next)))

let initialized (#a:Type0) (p:C.primitives) (dh:Core.dh) (original_limit limit:nat)
  (adversary:O.code Core.request Core.response a)
  : Lemma
      (D.supported (E.run adversary
        (Context.interpret (Map.implementation original_limit) (core_step p dh limit)) (Map.initial,B.initial))
        (Hoare.outcome #a (fun _ next -> invariant limit (fst next) (snd next))))
  = State.initial limit;
    History.initial ();
    Coverage.initial ();
    let handler = Context.interpret (Map.implementation original_limit) (core_step p dh limit) in
    Hoare.invariant adversary handler (fun next -> invariant limit (fst next) (snd next))
      (fun q state -> step p dh original_limit limit q state) (Map.initial,B.initial);
    Hoare.sound adversary handler (fun _ next -> invariant limit (fst next) (snd next)) (Map.initial,B.initial)
