module TLS.SplitRemote

open FStar.Real
open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module C = TLS.Crypto
module B = TLS.Components
module J = TLS.SplitState
module Pruning = TLS.CryptoPruning
module L = FStar.List.Tot
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Projection = SSProve.Projection
module Access = SSProve.Access
module F = SSProve.Function

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let project (layout:J.layout) (local remote:B.state) : B.state = J.join layout (local,remote)

let agrees (layout:J.layout) (source target:B.policy) : prop =
  (forall n h. layout.owned n h ==> source.ideal n (H.level h) == target.ideal n (H.level h)) /\
  (forall n. layout.shared n ==> source.pattern n == target.pattern n /\ source.mapping n == target.mapping n) /\
  (forall kind. source.reject_collision kind == target.reject_collision kind)

let allowed (layout:J.layout) (q:B.request) : bool =
  match q with
  | B.Get n h | B.Set n _ h _ _ -> layout.owned n h
  | B.QueryLog n _ | B.Unique n _ _ _ -> layout.shared n
  | B.Eval _ -> true
  | B.ReadExponent _ | B.WriteExponent _ _ -> layout.remote_exponents

let commit_law (layout:J.layout) (pattern:Log.pattern) (mapping:Log.mapping) (n:name)
  (h:Log.named_handle n) (honest:bool) (key:secret) (local remote:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires layout.owned n h)
      (ensures
        D.expect (K.commit pattern mapping h honest key (remote.stores n))
          (fun x -> test (Projection.result (project layout local) (B.lift_store remote n x))) ==
        D.expect (K.commit pattern mapping h honest key ((project layout local remote).stores n))
          (fun x -> test (B.lift_store (project layout local remote) n x)))
  = J.log_lookup layout local remote n;
    match Log.unq pattern mapping h honest key (remote.stores n).log with
    | Log.Rejected | Log.Won -> ()
    | Log.Logged target log -> J.remote_install layout local remote n h target honest key log

let store_set_law (layout:J.layout) (ideal:bool) (pattern:Log.pattern) (mapping:Log.mapping) (n:name)
  (at_level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (local remote:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires layout.owned n h)
      (ensures
        D.expect (K.set ideal pattern mapping at_level h honest key (remote.stores n))
          (fun x -> test (Projection.result (project layout local) (B.lift_store remote n x))) ==
        D.expect (K.set ideal pattern mapping at_level h honest key ((project layout local remote).stores n))
          (fun x -> test (B.lift_store (project layout local remote) n x)))
  = J.log_lookup layout local remote n;
    if H.name_of h <> n || not (K.acceptable h key) ||
       (match at_level with | None -> false | Some l -> H.level h <> l)
    then ()
    else (
      match Log.query h (remote.stores n).log with
      | Some _ -> J.replace_remote layout local remote n (remote.stores n)
      | None ->
        if ideal && honest then (
          K.set_fresh ideal pattern mapping at_level h honest key (remote.stores n);
          K.set_fresh ideal pattern mapping at_level h honest key ((project layout local remote).stores n);
          let remote_score = fun x ->
            test (Projection.result (project layout local) (B.lift_store remote n x)) in
          let joined_score = fun x -> test (B.lift_store (project layout local remote) n x) in
          D.expect_bind (uniform (L.length key.value))
            (fun fresh -> K.commit pattern mapping h honest fresh (remote.stores n)) remote_score;
          D.expect_bind (uniform (L.length key.value))
            (fun fresh -> K.commit pattern mapping h honest fresh ((project layout local remote).stores n)) joined_score;
          FStar.Classical.forall_intro (fun fresh ->
            commit_law layout pattern mapping n h honest fresh local remote test);
          D.expect_ext (uniform (L.length key.value))
            (fun fresh -> D.expect (K.commit pattern mapping h honest fresh (remote.stores n)) remote_score)
            (fun fresh -> D.expect (K.commit pattern mapping h honest fresh
              ((project layout local remote).stores n)) joined_score)
        ) else commit_law layout pattern mapping n h honest key.value local remote test
    )

let set_law (p:C.primitives) (layout:J.layout) (source target:B.policy) (n:name)
  (at_level:option nat) (h:H.handle) (honest:bool) (key:K.tagged) (local remote:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires agrees layout source target /\ layout.owned n h)
      (ensures
        D.expect (Pruning.step p source (B.Set n at_level h honest key) remote)
          (fun x -> test (Projection.result (project layout local) x)) ==
        D.expect (Pruning.step p target (B.Set n at_level h honest key) (project layout local remote)) test)
  = assert (source.ideal n (H.level h) == target.ideal n (H.level h));
    assert (source.pattern n == target.pattern n /\ source.mapping n == target.mapping n);
    B.set_step p source n at_level h honest key remote;
    B.set_step p target n at_level h honest key (project layout local remote);
    store_set_law layout (source.ideal n (H.level h)) (source.pattern n) (source.mapping n)
      n at_level h honest key local remote test;
    D.expect_map (K.set (source.ideal n (H.level h)) (source.pattern n) (source.mapping n)
      at_level h honest key (remote.stores n)) (B.lift_store remote n)
      (fun x -> test (Projection.result (project layout local) x));
    D.expect_map (K.set (target.ideal n (H.level h)) (target.pattern n) (target.mapping n)
      at_level h honest key ((project layout local remote).stores n))
      (B.lift_store (project layout local remote) n) test

let get_expect (p:C.primitives) (policy:B.policy) (n:name) (h:H.handle) (state:B.state)
  (test:E.result ((K.tagged & bool) & B.state) -> Tot real)
  : Lemma
      (D.expect (B.step p policy (B.Get n h) state) test ==
       D.expect (K.get h (state.stores n)) (fun value -> test (E.Normal (value,state))))
  = D.expect_map (K.get h (state.stores n)) (fun value -> E.Normal (value,state)) test

let get_law (p:C.primitives) (layout:J.layout) (source target:B.policy) (n:name)
  (h:H.handle) (local remote:B.state)
  (test:E.result ((K.tagged & bool) & B.state) -> Tot real)
  : Lemma
      (requires layout.owned n h)
      (ensures
        D.expect (Pruning.step p source (B.Get n h) remote)
          (fun x -> test (Projection.result (project layout local) x)) ==
        D.expect (Pruning.step p target (B.Get n h) (project layout local remote)) test)
  = J.get_lookup layout local remote n h;
    get_expect p source n h remote (fun x -> test (Projection.result (project layout local) x));
    get_expect p target n h (project layout local remote) test

let unique_law (p:C.primitives) (layout:J.layout) (source target:B.policy) (n:name)
  (h:Log.named_handle n) (honest:bool) (key:secret) (local remote:B.state)
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (requires agrees layout source target /\ layout.shared n)
      (ensures
        D.expect (Pruning.step p source (B.Unique n h honest key) remote)
          (fun x -> test (Projection.result (project layout local) x)) ==
        D.expect (Pruning.step p target (B.Unique n h honest key) (project layout local remote)) test)
  = J.log_lookup layout local remote n;
    match Log.unq (source.pattern n) (source.mapping n) h honest key (remote.stores n).log with
    | Log.Rejected | Log.Won -> ()
    | Log.Logged _ log -> J.remote_log layout local remote n log

let write_exponent_law (p:C.primitives) (layout:J.layout) (source target:B.policy)
  (x e:nat) (local remote:B.state) (test:E.result (unit & B.state) -> Tot real)
  : Lemma
      (requires layout.remote_exponents)
      (ensures
        D.expect (Pruning.step p source (B.WriteExponent x e) remote)
          (fun outcome -> test (Projection.result (project layout local) outcome)) ==
        D.expect (Pruning.step p target (B.WriteExponent x e) (project layout local remote)) test)
  = J.remote_exponent_update layout local remote
      (fun other -> if other = x then Some e else remote.exponents other);
    F.abstract_ext
      (fun other -> if other = x then Some e else remote.exponents other)
      (fun other -> if other = x then Some e else (project layout local remote).exponents other);
    B.write_exponent_step p source x e remote;
    B.write_exponent_step p target x e (project layout local remote)

let call_law (p:C.primitives) (layout:J.layout) (source target:B.policy) (local:B.state)
  (q:B.request) (remote:B.state) (test:E.result (B.response q & B.state) -> Tot real)
  : Lemma
      (requires agrees layout source target /\ allowed layout q)
      (ensures
        D.expect (Pruning.step p source q remote)
          (fun x -> test (Projection.result (project layout local) x)) ==
        D.expect (Pruning.step p target q (project layout local remote)) test)
  = let proof =
    match (q <: B.request) as q' returns
      (test:(E.result (B.response q' & B.state) -> Tot real) -> Lemma
        (requires agrees layout source target /\ allowed layout q')
        (ensures
          D.expect (Pruning.step p source q' remote)
            (fun x -> test (Projection.result (project layout local) x)) ==
          D.expect (Pruning.step p target q' (project layout local remote)) test)) with
    | B.Get n h -> fun test -> get_law p layout source target n h local remote test
    | B.Set n at_level h honest key -> fun test ->
      set_law p layout source target n at_level h honest key local remote test
    | B.QueryLog n _ -> fun _ -> J.log_lookup layout local remote n
    | B.Unique n h honest key -> fun test ->
      unique_law p layout source target n h honest key local remote test
    | B.Eval input -> fun _ -> J.remote_crypto layout local remote (C.record input (C.evaluate p input) remote.crypto)
    | B.ReadExponent _ -> fun _ -> ()
    | B.WriteExponent x e -> fun test -> write_exponent_law p layout source target x e local remote test
    in proof test

let run_sound (#a:Type0) (p:C.primitives) (layout:J.layout) (source target:B.policy)
  (program:O.code B.request B.response a) (local remote:B.state)
  (test:E.result (a & B.state) -> Tot real)
  : Lemma
      (requires agrees layout source target /\ Access.uses program (allowed layout))
      (ensures
        D.expect (E.run program (Pruning.step p source) remote)
          (fun x -> test (Projection.result (project layout local) x)) ==
        D.expect (E.run program (Pruning.step p target) (project layout local remote)) test)
  = Access.run_projection program (allowed layout) (Pruning.step p target) (Pruning.step p source)
      (project layout local) (fun q state test -> call_law p layout source target local q state test)
      remote test
