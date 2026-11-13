module TLS.SplitLocal

open FStar.Real
open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module C = TLS.Crypto
module B = TLS.Components
module J = TLS.SplitState
module Pruning = TLS.CryptoPruning
module Shared = TLS.SplitRemote
module D = SSProve.Distribution
module E = SSProve.Stopped
module Projection = SSProve.Projection
module F = SSProve.Function

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let project (layout:J.layout) (remote local:B.state) : B.state = J.join layout (local,remote)

let agrees (layout:J.layout) (source target:B.policy) : prop =
  (forall n level. not (layout.shared n) ==> source.ideal n level == target.ideal n level) /\
  (forall n. not (layout.shared n) ==> source.pattern n == target.pattern n /\ source.mapping n == target.mapping n) /\
  (forall kind. not (source.reject_collision kind) /\ not (target.reject_collision kind))

let allowed (layout:J.layout) (q:B.request) : bool =
  match q with
  | B.Get n h -> not (layout.owned n h)
  | B.Set n _ _ _ _ | B.QueryLog n _ | B.Unique n _ _ _ -> not (layout.shared n)
  | B.Eval _ -> true
  | B.ReadExponent _ | B.WriteExponent _ _ -> not layout.remote_exponents

let set_law (p:C.primitives) (layout:J.layout) (source target:B.policy) (n:name)
  (at_level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (local remote:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires agrees layout source target /\ not (layout.shared n))
      (ensures
        D.expect (Pruning.step p source (B.Set n at_level h honest key) local)
          (fun x -> test (Projection.result (project layout remote) x)) ==
        D.expect (Pruning.step p target (B.Set n at_level h honest key) (project layout remote local)) test)
  = let distribution = K.set (source.ideal n (H.level h)) (source.pattern n) (source.mapping n)
      at_level h honest key (local.stores n) in
    B.set_step p source n at_level h honest key local;
    B.set_step p target n at_level h honest key (project layout remote local);
    D.expect_map distribution (B.lift_store local n)
      (fun x -> test (Projection.result (project layout remote) x));
    D.expect_map (K.set (target.ideal n (H.level h)) (target.pattern n) (target.mapping n)
      at_level h honest key ((project layout remote local).stores n))
      (B.lift_store (project layout remote local) n) test;
    let per_result (x:E.result (H.handle & K.state n)) : Lemma
      (test (Projection.result (project layout remote) (B.lift_store local n x)) ==
       test (B.lift_store (project layout remote local) n x))
      = match x with | E.Win -> () | E.Normal (_,next) -> J.replace_local layout local remote n next in
    FStar.Classical.forall_intro per_result;
    D.expect_ext distribution
      (fun x -> test (Projection.result (project layout remote) (B.lift_store local n x)))
      (fun x -> test (B.lift_store (project layout remote local) n x))

let get_law (p:C.primitives) (layout:J.layout) (source target:B.policy) (n:name)
  (h:H.handle) (local remote:B.state) (test:E.result ((K.tagged & bool) & B.state) -> Tot real)
  : Lemma
      (requires not (layout.owned n h))
      (ensures
        D.expect (Pruning.step p source (B.Get n h) local)
          (fun x -> test (Projection.result (project layout remote) x)) ==
        D.expect (Pruning.step p target (B.Get n h) (project layout remote local)) test)
  = J.get_lookup layout local remote n h;
    Shared.get_expect p source n h local (fun x -> test (Projection.result (project layout remote) x));
    Shared.get_expect p target n h (project layout remote local) test

let unique_law (p:C.primitives) (layout:J.layout) (source target:B.policy) (n:name)
  (h:Log.named_handle n) (honest:bool) (key:TLS.Secrets.secret) (local remote:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires agrees layout source target /\ not (layout.shared n))
      (ensures
        D.expect (Pruning.step p source (B.Unique n h honest key) local)
          (fun x -> test (Projection.result (project layout remote) x)) ==
        D.expect (Pruning.step p target (B.Unique n h honest key) (project layout remote local)) test)
  = match Log.unq (source.pattern n) (source.mapping n) h honest key (local.stores n).log with
    | Log.Rejected | Log.Won -> ()
    | Log.Logged _ log -> J.local_log layout local remote n log

let write_exponent_law (p:C.primitives) (layout:J.layout) (source target:B.policy)
  (x e:nat) (local remote:B.state) (test:E.result (unit & B.state) -> Tot real)
  : Lemma
      (requires not layout.remote_exponents)
      (ensures
        D.expect (Pruning.step p source (B.WriteExponent x e) local)
          (fun outcome -> test (Projection.result (project layout remote) outcome)) ==
        D.expect (Pruning.step p target (B.WriteExponent x e) (project layout remote local)) test)
  = J.local_exponents layout local remote
      (fun other -> if other = x then Some e else local.exponents other);
    F.abstract_ext
      (fun other -> if other = x then Some e else local.exponents other)
      (fun other -> if other = x then Some e else (project layout remote local).exponents other);
    B.write_exponent_step p source x e local;
    B.write_exponent_step p target x e (project layout remote local)

let call_law (p:C.primitives) (layout:J.layout) (source target:B.policy) (remote:B.state)
  (q:B.request) (local:B.state) (test:E.result (B.response q & B.state) -> Tot real)
  : Lemma
      (requires agrees layout source target /\ allowed layout q)
      (ensures
        D.expect (Pruning.step p source q local)
          (fun x -> test (Projection.result (project layout remote) x)) ==
        D.expect (Pruning.step p target q (project layout remote local)) test)
  = let proof =
    match (q <: B.request) as q' returns
      (test:(E.result (B.response q' & B.state) -> Tot real) -> Lemma
        (requires agrees layout source target /\ allowed layout q')
        (ensures
          D.expect (Pruning.step p source q' local)
            (fun x -> test (Projection.result (project layout remote) x)) ==
          D.expect (Pruning.step p target q' (project layout remote local)) test)) with
    | B.Get n h -> fun test -> get_law p layout source target n h local remote test
    | B.Set n at_level h honest key -> fun test ->
      set_law p layout source target n at_level h honest key local remote test
    | B.Unique n h honest key -> fun test -> unique_law p layout source target n h honest key local remote test
    | B.WriteExponent x e -> fun test -> write_exponent_law p layout source target x e local remote test
    | B.QueryLog _ _ | B.Eval _ | B.ReadExponent _ -> fun _ -> ()
    in proof test
