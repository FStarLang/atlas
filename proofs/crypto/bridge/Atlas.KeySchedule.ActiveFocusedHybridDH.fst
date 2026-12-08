module Atlas.KeySchedule.ActiveFocusedHybridDH

(* The X25519MLKEM768 twin of [ActiveFocusedDH]: the focused client issues
   Core Generate(28) for its hybrid share; when the server's receipt carries
   exactly that share (1216 bytes encoding the Core public), the reduction
   issues Core Generate(30 + client) for the server's response and the
   client's Combine(client, response); otherwise it runs [miss], the local
   path (adversarial or unnormalized shares).

   [exact] computes the Core execution: a uniform 96-byte client key, the
   receiver's answer, then a uniform 64-byte server key, ending in the state
   [HDX.pair_combined] where the handle holds the client's secret
   [DH.client_secret] (equal to the server's on correct coins:
   [HDX.agreement]).  An invalid encapsulation key aborts (score 0).  The
   analysis is parametric in [pq] ([DH.completion f] or [DH.pq_completion f]). *)

open FStar.Real
module Core = TLS.Core
module C = TLS13.Crypto.Spec
module KX = TLS13.Crypto.Kex.Spec
module P = TLS.Crypto
module B = TLS.Components
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module DH = Atlas.KeySchedule.DH
module MDH = Atlas.KeySchedule.MultiDH
module Start = Atlas.KeySchedule.HybridStartShare
module Share = Atlas.KeySchedule.HybridServerShare
module HDX = Atlas.KeySchedule.HybridDHExecution
module J = TLS.MappingCorrespondence
module U = Atlas.KeySchedule.Entropy
module H = TLS.Handles
module Q = SSProve.QueryBound
module Bytes = TLS13.Bytes
module Focus = Atlas.KeySchedule.ActiveFocusedDH

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

type code (a:Type0) = O.code Core.request Core.response a
type selected (a:Type0) = Focus.selected a
type receiver (a:Type0) = Focus.receiver a
type resume (a b:Type0) = Focus.resume a b

let combine (#a #b:Type0) (k:resume a b) (v:a) (client server:nat) : code b =
  O.Call (Core.Combine client server) (k v client server)

let matches (client:nat) (wire:Bytes.bytes) : bool =
  Bytes.length wire = 1216 && DH.encode_bytes wire = client

let flight (#a #b:Type0) (client:nat) (k:resume a b) (miss:code b) (r:option (selected a)) : code b =
  match r with | None -> miss | Some v ->
    if matches client v.Focus.wire then
      O.Call (Core.Generate (DH.hybrid_base + client)) (combine k v.Focus.local client)
    else miss

let between (#a #b:Type0) (wait:receiver a) (k:resume a b) (miss:code b) (client:nat) : code b =
  O.bind (O.sample (wait client)) (flight client k miss)

let embed (#a #b:Type0) (wait:receiver a) (k:resume a b) (miss:code b) : code b =
  O.Call (Core.Generate DH.hybrid_client_group) (between wait k miss)

let step (p:P.primitives) (f:X.functions) (pq:bool) (parse:TLS.Check.transcript) =
  Atlas.KeySchedule.Plan.checked_handler p parse (Start.record f pq)

let observe (#b:Type0) (#a:Type0) (k:a -> code b) (p:P.primitives) (f:X.functions) (pq:bool)
  (parse:TLS.Check.transcript) (test:E.result (b & B.state) -> Tot real) (z:E.result (a & B.state)) =
  match z with | E.Win -> test E.Win | E.Normal rs -> D.expect (E.run (k (fst rs)) (step p f pq parse) (snd rs)) test

let call (#b:Type0) (q:Core.request) (k:Core.response q -> code b) (p:P.primitives) (f:X.functions)
  (pq:bool) (parse:TLS.Check.transcript) (s:B.state) (test:E.result (b & B.state) -> Tot real) :
  Lemma (D.expect (E.run (O.Call q k) (step p f pq parse) s) test ==
    D.expect (step p f pq parse q s) (observe k p f pq parse test)) =
  let resume (rs:Core.response q & B.state) = E.run (k (fst rs)) (step p f pq parse) (snd rs) in
  assert (E.run (O.Call q k) (step p f pq parse) s == E.bind (step p f pq parse q s)
    (fun rs -> E.run (k (fst rs)) (step p f pq parse) (snd rs))) by (FStar.Tactics.trefl ());
  assert (E.run (O.Call q k) (step p f pq parse) s == E.bind (step p f pq parse q s) resume);
  E.expect_bind (step p f pq parse q s) resume test;
  D.expect_ext (step p f pq parse q s)
    (fun z -> match z with | E.Win -> test E.Win | E.Normal rs -> D.expect (resume rs) test)
    (observe k p f pq parse test)

(* Generate(28) through the checked handler. *)
let generate_initiator (#b:Type0) (p:P.primitives) (f:X.functions{X.realizes f}) (pq:bool)
  (parse:TLS.Check.transcript) (s:B.state) (k:nat -> code b) (test:E.result (b & B.state) -> Tot real) :
  Lemma (D.expect (E.run (O.Call (Core.Generate DH.hybrid_client_group) k) (step p f pq parse) s) test ==
    D.expect (U.sample 96) (fun csk ->
      D.expect (E.run (k (HDX.client_pub f csk)) (step p f pq parse) (HDX.written_initiator f csk s)) test)) =
  let op = Core.Generate DH.hybrid_client_group in
  let obs = observe k p f pq parse test in
  call op k p f pq parse s test;
  E.run_invoke op (Atlas.KeySchedule.Plan.handler p (Start.record f pq)) s;
  assert (step p f pq parse op s ==
    E.run (Core.generate (Start.record f pq) DH.hybrid_client_group) (B.step p Core.real_policy) s);
  HDX.generate_initiator p Core.real_policy f pq s obs;
  D.expect_ext (U.sample 96) (fun csk -> obs (E.Normal (HDX.client_pub f csk,HDX.written_initiator f csk s)))
    (fun csk -> D.expect (E.run (k (HDX.client_pub f csk)) (step p f pq parse) (HDX.written_initiator f csk s)) test)

(* Generate(30 + client) through the checked handler, for an honest client. *)
let responded (#b:Type0) (p:P.primitives) (f:X.functions) (pq:bool) (parse:TLS.Check.transcript)
  (client:K.client_share) (s:B.state) (k:nat -> code b) (test:E.result (b & B.state) -> Tot real)
  (ssk:K.server_private) : real =
  match KX.kex_server_share C.KexX25519MLKEM768 ssk client with
  | Some server ->
    let y = DH.response_encode client server in
    D.expect (E.run (k y) (step p f pq parse) (J.write_exponent s y (DH.encode_bytes ssk))) test
  | None -> 0.0R

let generate_responder (#b:Type0) (p:P.primitives) (f:X.functions{X.realizes f}) (pq:bool)
  (parse:TLS.Check.transcript) (client:K.client_share) (s:B.state) (k:nat -> code b)
  (test:E.result (b & B.state) -> Tot real) :
  Lemma (requires DH.initiator_ok f (DH.encode_bytes client))
    (ensures D.expect (E.run (O.Call (Core.Generate (Share.responder client)) k) (step p f pq parse) s) test ==
      D.expect (U.sample 64) (responded p f pq parse client s k test)) =
  let op = Core.Generate (Share.responder client) in
  let obs = observe k p f pq parse test in
  call op k p f pq parse s test;
  E.run_invoke op (Atlas.KeySchedule.Plan.handler p (Start.record f pq)) s;
  assert (step p f pq parse op s ==
    E.run (Core.generate (Start.record f pq) (Share.responder client)) (B.step p Core.real_policy) s);
  HDX.generate_responder p Core.real_policy f pq client s obs;
  D.expect_ext (U.sample 64) (HDX.responded f client s obs) (responded p f pq parse client s k test)

(* ---------------------------------------------------------------------- *)
(* The focused execution.                                                   *)

let success (#a #b:Type0) (p:P.primitives) (f:X.functions) (pq:bool) (parse:TLS.Check.transcript)
  (csk:K.client_private) (k:resume a b) (v:a) (test:E.result (b & B.state) -> Tot real)
  (ssk:K.server_private) : real =
  let client = f.X.kem.K.client_public csk in
  match KX.kex_server_share C.KexX25519MLKEM768 ssk client with
  | None -> 0.0R
  | Some server ->
    let x = HDX.client_pub f csk in
    let y = HDX.response f csk server in
    D.expect (E.run (k v x y (H.dh_handle x y)) (step p f pq parse) (HDX.pair_combined f csk ssk server)) test

let after (#a #b:Type0) (p:P.primitives) (f:X.functions) (pq:bool) (parse:TLS.Check.transcript)
  (csk:K.client_private) (k:resume a b) (miss:code b) (r:option (selected a))
  (test:E.result (b & B.state) -> Tot real) : real =
  let lost = fun () -> D.expect (E.run miss (step p f pq parse) (HDX.written_initiator f csk B.initial)) test in
  match r with | None -> lost () | Some v ->
    if v.Focus.wire <> f.X.kem.K.client_public csk then lost () else
    D.expect (U.sample 64) (success p f pq parse csk k v.Focus.local test)

let matches_exact (f:X.functions{X.realizes f}) (csk:K.client_private) (wire:Bytes.bytes)
  : Lemma (matches (HDX.client_pub f csk) wire <==> wire == f.X.kem.K.client_public csk)
  = MDH.encode_roundtrip (f.X.kem.K.client_public csk);
    if Bytes.length wire = 1216 then MDH.encode_roundtrip wire

let flight_exact (#a #b:Type0) (p:P.primitives) (f:X.functions{X.realizes f}) (pq:bool)
  (parse:TLS.Check.transcript) (csk:K.client_private) (k:resume a b) (miss:code b)
  (r:option (selected a)) (test:E.result (b & B.state) -> Tot real) :
  Lemma (let x = HDX.client_pub f csk in
    D.expect (E.run (flight x k miss r) (step p f pq parse) (HDX.written_initiator f csk B.initial)) test ==
      after p f pq parse csk k miss r test) =
  let x = HDX.client_pub f csk in
  let base = HDX.written_initiator f csk B.initial in
  let client = f.X.kem.K.client_public csk in
  match r with | None -> () | Some v ->
  matches_exact f csk v.Focus.wire;
  if matches x v.Focus.wire then (
    let cont = combine k v.Focus.local x in
    Share.honest_initiator f csk;
    assert (flight x k miss r == O.Call (Core.Generate (Share.responder client)) cont);
    generate_responder p f pq parse client base cont test;
    let one (ssk:K.server_private) : Lemma
      (responded p f pq parse client base cont test ssk == success p f pq parse csk k v.Focus.local test ssk) =
      match KX.kex_server_share C.KexX25519MLKEM768 ssk client with
      | None -> ()
      | Some server ->
        let y = HDX.response f csk server in
        let st = HDX.pair_written f csk ssk server in
        assert (J.write_exponent base y (DH.encode_bytes ssk) == st);
        HDX.combine_initialized p f pq csk ssk server;
        E.run_invoke (Core.Combine x y) (Atlas.KeySchedule.Plan.handler p (Start.record f pq)) st;
        call (Core.Combine x y) (k v.Focus.local x y) p f pq parse st test in
    FStar.Classical.forall_intro one;
    D.expect_ext (U.sample 64) (responded p f pq parse client base cont test)
      (success p f pq parse csk k v.Focus.local test))

let exact (#a #b:Type0) (p:P.primitives) (f:X.functions{X.realizes f}) (pq:bool)
  (parse:TLS.Check.transcript) (wait:receiver a) (k:resume a b) (miss:code b)
  (test:E.result (b & B.state) -> Tot real) :
  Lemma (D.expect (E.run (embed wait k miss) (step p f pq parse) B.initial) test ==
    D.expect (U.sample 96) (fun csk ->
      D.expect (wait (HDX.client_pub f csk)) (fun r -> after p f pq parse csk k miss r test))) =
  let cont = between wait k miss in
  generate_initiator p f pq parse B.initial cont test;
  let one (csk:K.client_private) : Lemma (let x = HDX.client_pub f csk in
    D.expect (E.run (cont x) (step p f pq parse) (HDX.written_initiator f csk B.initial)) test ==
    D.expect (wait x) (fun r -> after p f pq parse csk k miss r test)) =
    let x = HDX.client_pub f csk in let s = HDX.written_initiator f csk B.initial in
    E.run_sample_bind (wait x) (flight x k miss) (step p f pq parse) s test;
    FStar.Classical.forall_intro (fun r -> flight_exact p f pq parse csk k miss r test);
    D.expect_ext (wait x) (fun r -> D.expect (E.run (flight x k miss r) (step p f pq parse) s) test)
      (fun r -> after p f pq parse csk k miss r test) in
  FStar.Classical.forall_intro one;
  D.expect_ext (U.sample 96) (fun csk ->
    D.expect (E.run (cont (HDX.client_pub f csk)) (step p f pq parse) (HDX.written_initiator f csk B.initial)) test)
    (fun csk -> D.expect (wait (HDX.client_pub f csk)) (fun r -> after p f pq parse csk k miss r test))

let budget (#a #b:Type0) (wait:receiver a) (k:resume a b) (miss:code b) (n:nat) :
  Lemma (requires Q.bounded miss n /\ (forall v x y h. Q.bounded (k v x y h) n))
    (ensures Q.bounded (embed wait k miss) (n+3)) =
  let one (client:nat) : Lemma (Q.bounded (between wait k miss client) (n+2)) =
    let each (r:option (selected a)) : Lemma (Q.bounded (flight client k miss r) (n+2)) =
      Q.monotone miss n (n+2);
      match r with | None -> () | Some v ->
        if matches client v.Focus.wire then (
          let server (y:nat) : Lemma (Q.bounded (combine k v.Focus.local client y) (n+1)) =
            Q.call (Core.Combine client y) (k v.Focus.local client y) n in
          FStar.Classical.forall_intro server;
          Q.call (Core.Generate (DH.hybrid_base + client)) (combine k v.Focus.local client) (n+1)) in
    FStar.Classical.forall_intro each;
    Atlas.KeySchedule.ActiveTrafficFinished.no_calls #Core.request #Core.response (wait client);
    Q.bind (O.sample (wait client)) (flight client k miss) 0 (n+2) in
  FStar.Classical.forall_intro one;
  Q.call (Core.Generate DH.hybrid_client_group) (between wait k miss) (n+2)
