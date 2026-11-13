module TLS.PreimageSimulation

open FStar.Real
open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module C = TLS.Crypto
module B = TLS.Components
module PG = TLS.PrimitiveGames
module R = TLS.PreimageReduction
module J = TLS.PreimageState
module PA = TLS.PreimageAccess
module Shared = TLS.SplitRemote
module Local = TLS.SplitLocal
module Pruning = TLS.CryptoPruning
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Context = SSProve.Context
module Projection = SSProve.Projection
module Access = SSProve.Access

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let remote_step (p:C.primitives) (family:PG.pi_family) (max_level:nat) (strong:bool)
  : E.handler PG.xp_request PG.xp_response B.state =
  fun q state -> E.run (PG.pi_implementation family max_level q) (Pruning.step p (PG.pi_policy family strong)) state

let remote_agrees (background:B.policy) (family:PG.pi_family) (max_level:nat) (strong:bool)
  : Lemma (Shared.agrees (J.layout family max_level) (PG.pi_policy family strong)
      (R.hybrid_policy background family max_level strong))
  = ()

let forward_law (p:C.primitives) (background:B.policy) (family:PG.pi_family) (max_level:nat) (strong:bool)
  (q:PG.xp_request) (local remote:B.state) (test:E.result (PG.xp_response q & B.state) -> Tot real)
  : Lemma
      (D.expect (E.run (Context.forward q local) (remote_step p family max_level strong) remote)
          (fun x -> test (Projection.result (J.join family max_level) (Context.merge x))) ==
       D.expect (E.run (PG.pi_implementation family max_level q)
          (Pruning.step p (R.hybrid_policy background family max_level strong))
          (J.join family max_level (local,remote))) test)
  = PA.primitive_access family max_level q;
    remote_agrees background family max_level strong;
    Context.forward_sound q local (remote_step p family max_level strong) remote
      (fun x -> test (Projection.result (J.join family max_level) x));
    Shared.run_sound p (J.layout family max_level) (PG.pi_policy family strong)
      (R.hybrid_policy background family max_level strong) (PG.pi_implementation family max_level q) local remote test;
    D.expect_ext (E.run (PG.pi_implementation family max_level q) (Pruning.step p (PG.pi_policy family strong)) remote)
      (fun x -> match x with | E.Win -> test (Projection.result (J.join family max_level) E.Win)
       | E.Normal (value,next) -> test (Projection.result (J.join family max_level) (E.Normal (value,(local,next)))))
      (fun x -> test (Projection.result (Shared.project (J.layout family max_level) local) x))

let local_request (family:PG.pi_family) (max_level:nat) (q:B.request) : bool =
  Local.allowed (J.layout family max_level) q &&
  (match q with | B.Eval input -> C.kind_of input <> C.Hash | _ -> true)

let local_implementation (p:C.primitives) (background:B.policy) (family:PG.pi_family) (max_level:nat)
  (q:B.request) (local:B.state)
  : Lemma
      (requires local_request family max_level q)
      (ensures R.backend p background family max_level q local == O.sample (Pruning.step p (R.local_policy background) q local))
  = match q with
    | B.Eval input -> (match input with | C.HashInput _ _ | C.ExtractInput _ _ _ | C.ExpandInput _ _ _ _ -> ())
    | _ -> ()

let local_target_step (p:C.primitives) (background:B.policy) (family:PG.pi_family) (max_level:nat) (strong:bool)
  (q:B.request) (state:B.state)
  : Lemma
      (requires local_request family max_level q)
      (ensures Pruning.step p (R.local_policy (R.hybrid_policy background family max_level strong)) q state ==
        Pruning.step p (R.hybrid_policy background family max_level strong) q state)
  = match q with
    | B.Eval input -> (match input with | C.HashInput _ _ | C.ExtractInput _ _ _ | C.ExpandInput _ _ _ _ -> ())
    | B.Get _ _ | B.Set _ _ _ _ _ | B.QueryLog _ _ | B.Unique _ _ _ _ | B.ReadExponent _ | B.WriteExponent _ _ -> ()

let local_law (p:C.primitives) (background:B.policy) (family:PG.pi_family) (max_level:nat) (strong:bool)
  (q:B.request) (local remote:B.state) (test:E.result (B.response q & B.state) -> Tot real)
  : Lemma
      (requires local_request family max_level q)
      (ensures
        D.expect (Context.interpret (R.backend p background family max_level)
          (remote_step p family max_level strong) q (local,remote))
          (fun x -> test (Projection.result (J.join family max_level) x)) ==
        D.expect (Pruning.step p (R.hybrid_policy background family max_level strong)
          q (J.join family max_level (local,remote))) test)
  = let handler = remote_step p family max_level strong in
    let score = fun x -> test (Projection.result (J.join family max_level) x) in
    local_implementation p background family max_level q local;
    assert (Local.agrees (J.layout family max_level) (R.local_policy background)
      (R.local_policy (R.hybrid_policy background family max_level strong)));
    local_target_step p background family max_level strong q (J.join family max_level (local,remote));
    D.expect_map (E.run (R.backend p background family max_level q local) handler remote) Context.merge score;
    Context.sample_sound (Pruning.step p (R.local_policy background) q local) handler remote score;
    Local.call_law p (J.layout family max_level) (R.local_policy background)
      (R.local_policy (R.hybrid_policy background family max_level strong)) remote q local test;
    D.expect_ext (Pruning.step p (R.local_policy background) q local)
      (fun x -> match x with | E.Win -> score E.Win
       | E.Normal (value,next) -> score (E.Normal (value,(next,remote))))
      (fun x -> test (Projection.result (Local.project (J.layout family max_level) remote) x))

let get_law (p:C.primitives) (background:B.policy) (family:PG.pi_family) (max_level:nat) (strong:bool)
  (n:name) (h:H.handle) (local remote:B.state) (test:E.result ((K.tagged & bool) & B.state) -> Tot real)
  : Lemma
      (requires J.owned family max_level n h /\ J.readable family n)
      (ensures
        D.expect (Context.interpret (R.backend p background family max_level)
          (remote_step p family max_level strong) (B.Get n h) (local,remote))
          (fun x -> test (Projection.result (J.join family max_level) x)) ==
        D.expect (Pruning.step p (R.hybrid_policy background family max_level strong)
          (B.Get n h) (J.join family max_level (local,remote))) test)
  = if H.name_of h <> n then ()
    else (
      D.expect_map (E.run (R.backend p background family max_level (B.Get n h) local)
        (remote_step p family max_level strong) remote) Context.merge
        (fun x -> test (Projection.result (J.join family max_level) x));
      forward_law p background family max_level strong (PG.ReadChild h) local remote test;
      E.run_invoke (B.Get n h) (Pruning.step p (R.hybrid_policy background family max_level strong))
        (J.join family max_level (local,remote))
    )

let root_set_law (p:C.primitives) (background:B.policy) (family:PG.pi_family) (max_level:nat) (strong:bool)
  (n:name) (at_level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (local remote:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires J.shared family n /\ PG.pi_root family n /\ H.level h <= max_level)
      (ensures
        D.expect (Context.interpret (R.backend p background family max_level)
          (remote_step p family max_level strong) (B.Set n at_level h honest key) (local,remote))
          (fun x -> test (Projection.result (J.join family max_level) x)) ==
        D.expect (Pruning.step p (R.hybrid_policy background family max_level strong)
          (B.Set n at_level h honest key) (J.join family max_level (local,remote))) test)
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match at_level with | None -> false | Some l -> H.level h <> l)
    then ()
    else (
      D.expect_map (E.run (R.backend p background family max_level (B.Set n at_level h honest key) local)
        (remote_step p family max_level strong) remote) Context.merge
        (fun x -> test (Projection.result (J.join family max_level) x));
      forward_law p background family max_level strong (PG.RegisterParent h honest key) local remote test;
      E.run_invoke (B.Set n (Some (H.level h)) h honest key)
        (Pruning.step p (R.hybrid_policy background family max_level strong)) (J.join family max_level (local,remote));
      B.set_level p (R.hybrid_policy background family max_level strong) n (Some (H.level h)) at_level h honest key
        (J.join family max_level (local,remote))
    )

let hash_law (p:C.primitives) (background:B.policy) (family:PG.pi_family) (max_level:nat) (strong:bool)
  (algorithm:hash_algorithm) (args:bytes) (local remote:B.state)
  (test:E.result (TLS.Secrets.secret & B.state) -> Tot real)
  : Lemma
      (D.expect (Context.interpret (R.backend p background family max_level)
          (remote_step p family max_level strong) (B.Eval (C.HashInput algorithm args)) (local,remote))
          (fun x -> test (Projection.result (J.join family max_level) x)) ==
       D.expect (Pruning.step p (R.hybrid_policy background family max_level strong)
          (B.Eval (C.HashInput algorithm args)) (J.join family max_level (local,remote))) test)
  = D.expect_map (E.run (R.backend p background family max_level (B.Eval (C.HashInput algorithm args)) local)
      (remote_step p family max_level strong) remote) Context.merge
      (fun x -> test (Projection.result (J.join family max_level) x));
    forward_law p background family max_level strong (PG.Hash algorithm args) local remote test;
    E.run_invoke (B.Eval (C.HashInput algorithm args))
      (Pruning.step p (R.hybrid_policy background family max_level strong)) (J.join family max_level (local,remote))

let call_law (p:C.primitives) (background:B.policy) (family:PG.pi_family) (max_level:nat) (strong:bool)
  (q:B.request) (state:B.state & B.state) (test:E.result (B.response q & B.state) -> Tot real)
  : Lemma
      (requires PA.allowed family max_level q)
      (ensures
        D.expect (Context.interpret (R.backend p background family max_level)
          (remote_step p family max_level strong) q state)
          (fun x -> test (Projection.result (J.join family max_level) x)) ==
        D.expect (Pruning.step p (R.hybrid_policy background family max_level strong) q (J.join family max_level state)) test)
  = let proof =
    match (q <: B.request) as q' returns
      (test:(E.result (B.response q' & B.state) -> Tot real) -> Lemma
        (requires PA.allowed family max_level q')
        (ensures
          D.expect (Context.interpret (R.backend p background family max_level)
            (remote_step p family max_level strong) q' state)
            (fun x -> test (Projection.result (J.join family max_level) x)) ==
          D.expect (Pruning.step p (R.hybrid_policy background family max_level strong)
            q' (J.join family max_level state)) test)) with
    | B.Get n h -> fun test ->
      if J.owned family max_level n h then get_law p background family max_level strong n h (fst state) (snd state) test
      else local_law p background family max_level strong (B.Get n h) (fst state) (snd state) test
    | B.Set n at_level h honest key -> fun test ->
      if J.shared family n then root_set_law p background family max_level strong n at_level h honest key (fst state) (snd state) test
      else local_law p background family max_level strong (B.Set n at_level h honest key) (fst state) (snd state) test
    | B.Eval (C.HashInput a args) -> fun test -> hash_law p background family max_level strong a args (fst state) (snd state) test
    | other -> fun test -> local_law p background family max_level strong other (fst state) (snd state) test
    in proof test

let run_sound (#a:Type0) (p:C.primitives) (background:B.policy) (family:PG.pi_family) (max_level:nat) (strong:bool)
  (program:O.code B.request B.response a) (local remote:B.state) (test:E.result (a & B.state) -> Tot real)
  : Lemma
      (requires Access.uses program (PA.allowed family max_level))
      (ensures
        D.expect (E.run (Context.reduce program (R.backend p background family max_level) local)
          (remote_step p family max_level strong) remote)
          (fun x -> test (Projection.result (J.join family max_level) (Context.merge x))) ==
        D.expect (E.run program (Pruning.step p (R.hybrid_policy background family max_level strong))
          (J.join family max_level (local,remote))) test)
  = Context.sound program (R.backend p background family max_level) (remote_step p family max_level strong)
      local remote (fun x -> test (Projection.result (J.join family max_level) x));
    Access.run_projection program (PA.allowed family max_level)
      (Pruning.step p (R.hybrid_policy background family max_level strong))
      (Context.interpret (R.backend p background family max_level) (remote_step p family max_level strong))
      (J.join family max_level)
      (fun q state test -> call_law p background family max_level strong q state test) (local,remote) test
