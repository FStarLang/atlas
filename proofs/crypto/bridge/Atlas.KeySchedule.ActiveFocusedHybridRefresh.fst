module Atlas.KeySchedule.ActiveFocusedHybridRefresh

(* The hybrid twin of [ActiveFocusedRefresh]: the server's 128-byte flight
   draw on the X25519MLKEM768 path.  The buffered driver reads the
   ServerHello random at bytes 0..32 and the hybrid server private key at
   bytes 64..128 ([HybridServerShare.seed]); bytes 32..64 are the auxiliary
   part.  In the focused program the key is not drawn locally but by Core's
   responder Generate(30 + client) ([HybridServerShare.responder]), which
   samples the same 64-byte uniform exponent.  [exact] states that running
   the Core program equals the expectation over the real draw. *)

open FStar.Real
module A = Atlas.KeySchedule.ActiveFocusedHybridDH
module Core = TLS.Core
module P = TLS.Crypto
module B = TLS.Components
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module DH = Atlas.KeySchedule.DH
module Share = Atlas.KeySchedule.HybridServerShare
module Bytes = TLS13.Bytes
module R = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module U = Atlas.KeySchedule.Entropy
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module S = FStar.Seq
module Q = SSProve.QueryBound

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

type nonce = Bytes.bytes_of_len 32
type aux = Bytes.bytes_of_len 32
type next (b:Type0) = nonce -> nat -> aux -> A.code b

let resume_at (#b:Type0) (k:next b) (r:nonce) (v:aux) (pk:nat) : A.code b = k r pk v

let fresh (#b:Type0) (client:K.client_share) (k:next b) (r:nonce) (v:aux) : A.code b =
  O.Call (Core.Generate (Share.responder client)) (resume_at k r v)

let middle (#b:Type0) (client:K.client_share) (k:next b) (r:nonce) : A.code b =
  O.bind (O.sample (U.sample 32)) (fresh client k r)

let refresh (#b:Type0) (w:D.weight) (fail:A.code b) (client:K.client_share) (k:next b) : A.code b =
  O.Choose w fail (O.bind (O.sample (U.sample 32)) (middle client k))

let budget (#b:Type0) (w:D.weight) (fail:A.code b) (client:K.client_share) (k:next b) (n:nat) :
  Lemma (requires Q.bounded fail n /\ (forall r pk v. Q.bounded (k r pk v) n))
    (ensures Q.bounded (refresh w fail client k) (n+1)) =
  Atlas.KeySchedule.ActiveTrafficFinished.no_calls #Core.request #Core.response (U.sample 32);
  let one (r:nonce) : Lemma (Q.bounded (middle client k r) (n+1)) =
    let each (v:aux) : Lemma (Q.bounded (fresh client k r v) (n+1)) =
      let at (pk:nat) : Lemma (Q.bounded (resume_at k r v pk) n) = () in
      FStar.Classical.forall_intro at;
      Q.call (Core.Generate (Share.responder client)) (resume_at k r v) n in
    FStar.Classical.forall_intro each;
    Q.bind (O.sample (U.sample 32)) (fresh client k r) 0 (n+1) in
  FStar.Classical.forall_intro one;
  Q.bind (O.sample (U.sample 32)) (middle client k) 0 (n+1);
  Q.monotone fail n (n+1)

(* The observed value for one draw: nonce, auxiliary bytes, server key. *)
let success (#b:Type0) (p:P.primitives) (f:X.functions) (pq:bool) (parse:TLS.Check.transcript)
  (s:B.state) (client:K.client_share) (k:next b) (test:E.result (b & B.state) -> Tot real)
  (r:nonce) (v:aux) (ssk:K.server_private) : real =
  A.responded p f pq parse client s (resume_at k r v) test ssk

let draw_value (#b:Type0) (p:P.primitives) (f:X.functions) (pq:bool) (parse:TLS.Check.transcript)
  (s:B.state) (fail:A.code b) (client:K.client_share) (k:next b)
  (test:E.result (b & B.state) -> Tot real) (draw:option (Bytes.bytes_of_len 128)) : real =
  match draw with | None -> D.expect (E.run fail (A.step p f pq parse) s) test | Some v ->
    success p f pq parse s client k test (S.slice v 0 32) (S.slice v 32 64) (S.slice v 64 128)

let exact (#b:Type0) (p:P.primitives) (f:X.functions{X.realizes f}) (pq:bool) (parse:TLS.Check.transcript)
  (s:B.state) (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (history:RT.trace)
  (fail:A.code b) (client:K.client_share) (k:next b) (test:E.result (b & B.state) -> Tot real) :
  Lemma (requires DH.initiator_ok f (DH.encode_bytes client))
    (ensures D.expect (E.run (refresh (policy (RT.public_history history) 128) fail client k)
        (A.step p f pq parse) s) test ==
      D.expect (rng history 128) (draw_value p f pq parse s fail client k test)) =
  let step = A.step p f pq parse in let w = policy (RT.public_history history) 128 in
  let missed = D.expect (E.run fail step s) test in
  let ok = success p f pq parse s client k test in
  let one (r:nonce) : Lemma (D.expect (E.run (middle client k r) step s) test ==
      D.expect (U.sample 32) (fun v -> D.expect (U.sample 64) (ok r v))) =
    let each (v:aux) : Lemma (D.expect (E.run (fresh client k r v) step s) test ==
        D.expect (U.sample 64) (ok r v)) =
      A.generate_responder p f pq parse client s (resume_at k r v) test;
      D.expect_ext (U.sample 64) (A.responded p f pq parse client s (resume_at k r v) test) (ok r v) in
    FStar.Classical.forall_intro each;
    E.run_sample_bind (U.sample 32) (fresh client k r) step s test;
    D.expect_ext (U.sample 32) (fun v -> D.expect (E.run (fresh client k r v) step s) test)
      (fun v -> D.expect (U.sample 64) (ok r v)) in
  FStar.Classical.forall_intro one;
  E.run_sample_bind (U.sample 32) (middle client k) step s test;
  D.expect_ext (U.sample 32) (fun r -> D.expect (E.run (middle client k r) step s) test)
    (fun r -> D.expect (U.sample 32) (fun v -> D.expect (U.sample 64) (ok r v)));
  let obs (draw:option (Bytes.bytes_of_len 128)) = match draw with | None -> missed | Some v ->
    ok (S.slice v 0 32) (S.slice v 32 64) (S.slice v 64 128) in
  assert (D.expect (rng history 128) obs == D.expect (R.ideal_source policy history 128) obs);
  Atlas.KeySchedule.EntropyPartition.server_attempt w missed ok;
  let body : A.code b = O.bind (O.sample (U.sample 32)) (middle client k) in
  assert (E.run (refresh w fail client k) step s == D.Weighted w (E.run fail step s) (E.run body step s));
  assert (D.expect (E.run (refresh w fail client k) step s) test ==
    D.weight_value w *. missed +. (1.0R -. D.weight_value w) *. D.expect (E.run body step s) test);
  D.expect_ext (rng history 128) obs (draw_value p f pq parse s fail client k test)
