module Atlas.KeySchedule.ActiveFocusedRefresh

open FStar.Real
module A = Atlas.KeySchedule.ActiveFocusedDH
module C = TLS.Core
module P = TLS.Crypto
module B = TLS.Components
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module Ex = Atlas.KeySchedule.DHExecution
module Bytes = TLS13.Bytes
module R = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module U = Atlas.KeySchedule.Entropy
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module S = FStar.Seq

type nonce = Bytes.bytes_of_len 32
type aux = Bytes.bytes_of_len 64
type next (b:Type0) = nonce -> nat -> aux -> A.code b

let tail (#b:Type0) (k:next b) (r:nonce) (pk:nat) : A.code b =
  O.bind (O.sample (U.sample 64)) (k r pk)

let fresh (#b:Type0) (k:next b) (r:nonce) : A.code b =
  O.Call (C.Generate DH.group_id) (tail k r)

let refresh (#b:Type0) (w:D.weight) (fail:A.code b) (k:next b) : A.code b =
  O.Choose w fail (O.bind (O.sample (U.sample 32)) (fresh k))

module Q = SSProve.QueryBound
let budget (#b:Type0) (w:D.weight) (fail:A.code b) (k:next b) (n:nat) :
  Lemma (requires Q.bounded fail n /\ (forall r pk aux. Q.bounded (k r pk aux) n))
    (ensures Q.bounded (refresh w fail k) (n+1)) =
  Atlas.KeySchedule.ActiveTrafficFinished.no_calls #C.request #C.response (U.sample 32);
  Atlas.KeySchedule.ActiveTrafficFinished.no_calls #C.request #C.response (U.sample 64);
  let one (r:nonce) : Lemma (Q.bounded (fresh k r) (n+1)) =
    let each (pk:nat) : Lemma (Q.bounded (tail k r pk) n) =
      Q.bind (O.sample (U.sample 64)) (k r pk) 0 n in
    FStar.Classical.forall_intro each;
    Q.call (C.Generate DH.group_id) (tail k r) n in
  FStar.Classical.forall_intro one;
  Q.bind (O.sample (U.sample 32)) (fresh k) 0 (n+1);
  Q.monotone fail n (n+1)

let success (#b:Type0) (p:P.primitives) (f:X.functions) (parse:TLS.Check.transcript) (s:B.state)
  (k:next b) (test:E.result (b & B.state) -> Tot real) (r x:nonce) (v:aux) =
  D.expect (E.run (k r (DH.encode (f.public x)) v) (A.step p f parse) (Ex.written f x s)) test

let draw_value (#b:Type0) (p:P.primitives) (f:X.functions) (parse:TLS.Check.transcript) (s:B.state)
  (fail:A.code b) (k:next b) (test:E.result (b & B.state) -> Tot real) (draw:option (Bytes.bytes_of_len 128)) =
  match draw with | None -> D.expect (E.run fail (A.step p f parse) s) test | Some v ->
    success p f parse s k test (S.slice v 0 32) (S.slice v 32 64) (S.slice v 64 128)

let exact (#b:Type0) (p:P.primitives) (f:X.functions) (parse:TLS.Check.transcript) (s:B.state)
  (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (history:RT.trace)
  (fail:A.code b) (k:next b) (test:E.result (b & B.state) -> Tot real) :
  Lemma (let w = policy (RT.public_history history) 128 in
    let missed = D.expect (E.run fail (A.step p f parse) s) test in
    D.expect (E.run (refresh w fail k) (A.step p f parse) s) test ==
    D.expect (rng history 128) (fun draw -> match draw with | None -> missed | Some v ->
      success p f parse s k test (S.slice v 0 32) (S.slice v 32 64) (S.slice v 64 128))) =
  let step = A.step p f parse in let w = policy (RT.public_history history) 128 in
  let missed = D.expect (E.run fail step s) test in
  let ok = success p f parse s k test in
  let one (r:nonce) : Lemma (D.expect (E.run (fresh k r) step s) test ==
    D.expect (U.sample 32) (fun x -> D.expect (U.sample 64) (ok r x))) =
    A.generate p f parse s (tail k r) test;
    let each (x:nonce) : Lemma (let pk = DH.encode (f.public x) in
      D.expect (E.run (tail k r pk) step (Ex.written f x s)) test ==
      D.expect (U.sample 64) (ok r x)) =
      let pk = DH.encode (f.public x) in let ss = Ex.written f x s in
      E.run_sample_bind (U.sample 64) (k r pk) step ss test;
      D.expect_ext (U.sample 64) (fun v -> D.expect (E.run (k r pk v) step ss) test) (ok r x) in
    FStar.Classical.forall_intro each;
    D.expect_ext (U.sample 32) (fun x -> D.expect (E.run (tail k r (DH.encode (f.public x))) (A.step p f parse) (Ex.written f x s)) test)
      (fun x -> D.expect (U.sample 64) (ok r x)) in
  FStar.Classical.forall_intro one;
  E.run_sample_bind (U.sample 32) (fresh k) step s test;
  D.expect_ext (U.sample 32) (fun r -> D.expect (E.run (fresh k r) step s) test)
    (fun r -> D.expect (U.sample 32) (fun x -> D.expect (U.sample 64) (ok r x)));
  let obs (draw:option (Bytes.bytes_of_len 128)) = match draw with | None -> missed | Some v ->
    ok (S.slice v 0 32) (S.slice v 32 64) (S.slice v 64 128) in
  assert (D.expect (rng history 128) obs == D.expect (R.ideal_source policy history 128) obs);
  Atlas.KeySchedule.EntropyPartition.server_attempt w missed ok;
  let body : A.code b = O.bind (O.sample (U.sample 32)) (fresh k) in
  assert (E.run (refresh w fail k) step s == D.Weighted w (E.run fail step s) (E.run body step s));
  assert (D.expect (E.run (refresh w fail k) step s) test ==
    D.weight_value w *. missed +. (1.0R -. D.weight_value w) *. D.expect (E.run body step s) test);
  D.expect_ext (rng history 128) obs (fun draw -> match draw with | None -> D.expect (E.run fail (A.step p f parse) s) test
    | Some v -> success p f parse s k test (S.slice v 0 32) (S.slice v 32 64) (S.slice v 64 128))

let measured (#b:Type0) (p:P.primitives) (f:X.functions) (parse:TLS.Check.transcript) (s:B.state)
  (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (history:RT.trace)
  (fail:A.code b) (k:next b) (test:E.result (b & B.state) -> Tot real) :
  Lemma (D.expect (E.run (refresh (policy (RT.public_history history) 128) fail k) (A.step p f parse) s) test ==
    D.expect (rng history 128) (draw_value p f parse s fail k test)) =
  exact p f parse s rng policy history fail k test;
  D.expect_ext (rng history 128) (fun draw -> match draw with
    | None -> D.expect (E.run fail (A.step p f parse) s) test
    | Some v -> success p f parse s k test (S.slice v 0 32) (S.slice v 32 64) (S.slice v 64 128))
    (draw_value p f parse s fail k test)
