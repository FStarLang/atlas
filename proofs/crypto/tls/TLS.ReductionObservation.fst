module TLS.ReductionObservation

open FStar.Real
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Pruning = TLS.CryptoPruning
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Context = SSProve.Context
module Projection = SSProve.Projection

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let adversary (#q:Type0) (#r:q -> Type0)
  (implementation:(request:Core.request -> B.state -> O.code q r (E.result (Core.response request & B.state))))
  (program:O.code Core.request Core.response bool) (on_win:bool) : O.code q r bool =
  O.bind (Context.reduce program implementation B.initial)
    (fun outcome -> O.Ret (E.resolve on_win outcome))

let probability (#q:Type0) (#r:q -> Type0)
  (p:C.primitives) (global_policy primitive_policy:B.policy)
  (global_implementation:(request:Core.request -> O.code B.request B.response (Core.response request)))
  (primitive_implementation:(request:q -> O.code B.request B.response (r request)))
  (remote:E.handler q r B.state)
  (implementation:(request:Core.request -> B.state -> O.code q r (E.result (Core.response request & B.state))))
  (join:(B.state & B.state) -> B.state)
  (program:O.code Core.request Core.response bool) (on_win:bool)
  (law:(test:(E.result (bool & B.state) -> Tot real) ->
    Lemma
      (D.expect (E.run (Context.reduce program implementation B.initial) remote B.initial)
         (fun x -> test (Projection.result join (Context.merge x))) ==
       D.expect (E.run (O.link program global_implementation) (Pruning.step p global_policy)
         (join (B.initial,B.initial))) test)))
  : Lemma
      (requires join (B.initial,B.initial) == B.initial /\
        remote == (fun request state ->
          E.run (primitive_implementation request) (Pruning.step p primitive_policy) state))
      (ensures
        D.probability (E.observe (O.link (adversary implementation program on_win) primitive_implementation)
          (B.step p primitive_policy) (D.Return B.initial) on_win) (fun b -> b) ==
        D.probability (E.observe (O.link program global_implementation)
          (B.step p global_policy) (D.Return B.initial) on_win) (fun b -> b))
  = let score = fun (x:E.result (bool & B.state)) -> D.indicator (fun b -> b) (E.resolve on_win x) in
    Pruning.probability_sound p global_policy (O.link program global_implementation) on_win;
    Pruning.probability_sound p primitive_policy
      (O.link (adversary implementation program on_win) primitive_implementation) on_win;
    E.observe_link (adversary implementation program on_win) primitive_implementation
      (Pruning.step p primitive_policy) B.initial on_win (D.indicator (fun b -> b));
    Context.resolve_observe (Context.reduce program implementation B.initial)
      remote B.initial on_win (D.indicator (fun b -> b));
    law score;
    E.observe_return (O.link program global_implementation) (Pruning.step p global_policy) B.initial on_win;
    D.expect_map (E.run (O.link program global_implementation) (Pruning.step p global_policy) B.initial)
      (E.resolve on_win) (D.indicator (fun b -> b));
    D.expect_ext (E.run (Context.reduce program implementation B.initial) remote B.initial)
      (fun x -> score (Projection.result join (Context.merge x)))
      (fun x -> D.indicator (fun b -> b) (E.resolve on_win (Context.merge x)))
