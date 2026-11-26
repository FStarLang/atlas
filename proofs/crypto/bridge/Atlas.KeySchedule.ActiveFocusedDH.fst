module Atlas.KeySchedule.ActiveFocusedDH

open FStar.Real
module Core = TLS.Core
module C = TLS13.Crypto.Spec
module P = TLS.Crypto
module B = TLS.Components
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module Ex = Atlas.KeySchedule.DHExecution
module U = Atlas.KeySchedule.Entropy
module H = TLS.Handles
module Q = SSProve.QueryBound
module Bytes = TLS13.Bytes

type code (a:Type0) = O.code Core.request Core.response a

// Work outside the two selected samples is local to the reduction. A
// session that it sampled can take an arbitrary peer, even the challenge
// public share; the exponent comes from that session, not an oracle table.
let owned (f:X.functions) (seed:C.x25519_private) (peer:Bytes.bytes) : option C.x25519_shared_secret =
  if Bytes.length peer = 32 then f.shared seed peer else None

let owned_exact (f:X.functions{X.realizes f}) (seed:C.x25519_private) (peer:Bytes.bytes) :
  Lemma (owned f seed peer == C.x25519_shared seed peer) =
  if Bytes.length peer <> 32 then Atlas.KeySchedule.X25519CurveGuard.wrong_width seed peer

type selected (a:Type0) = {local:a; wire:Bytes.bytes}
type receiver (a:Type0) = nat -> D.dist (option (selected a))
type resume (a b:Type0) = a -> nat -> nat -> H.handle -> code b

private let combine (#a #b:Type0) (k:resume a b) (v:a) (client server:nat) : code b =
  O.Call (Core.Combine client server) (k v client server)

let flight (#a #b:Type0) (client:nat) (k:resume a b) (miss:code b) (r:option (selected a)) : code b =
  match r with | None -> miss | Some v ->
    if Bytes.length v.wire = 32 && DH.encode v.wire = client then
      O.Call (Core.Generate DH.group_id) (combine k v.local client)
    else miss

private let between (#a #b:Type0) (wait:receiver a) (k:resume a b) (miss:code b) (client:nat) : code b =
  O.bind (O.sample (wait client)) (flight client k miss)

let embed (#a #b:Type0) (wait:receiver a) (k:resume a b) (miss:code b) : code b =
  O.Call (Core.Generate DH.group_id) (between wait k miss)

let step (p:P.primitives) (f:X.functions) (parse:TLS.Check.transcript) =
  Atlas.KeySchedule.Plan.checked_handler p parse (DH.completion f)

private let observe (#b:Type0) (#a:Type0) (k:a -> code b) (p:P.primitives) (f:X.functions)
  (parse:TLS.Check.transcript) (test:E.result (b & B.state) -> Tot real) (z:E.result (a & B.state)) =
  match z with | E.Win -> test E.Win | E.Normal rs -> D.expect (E.run (k (fst rs)) (step p f parse) (snd rs)) test

private let call (#b:Type0) (q:Core.request) (k:Core.response q -> code b) (p:P.primitives) (f:X.functions)
  (parse:TLS.Check.transcript) (s:B.state) (test:E.result (b & B.state) -> Tot real) :
  Lemma (D.expect (E.run (O.Call q k) (step p f parse) s) test ==
    D.expect (step p f parse q s) (observe k p f parse test)) =
  let resume (rs:Core.response q & B.state) = E.run (k (fst rs)) (step p f parse) (snd rs) in
  assert (E.run (O.Call q k) (step p f parse) s == E.bind (step p f parse q s)
    (fun rs -> E.run (k (fst rs)) (step p f parse) (snd rs))) by (FStar.Tactics.trefl ());
  assert (E.run (O.Call q k) (step p f parse) s == E.bind (step p f parse q s) resume);
  E.expect_bind (step p f parse q s) resume test;
  D.expect_ext (step p f parse q s)
    (fun z -> match z with | E.Win -> test E.Win | E.Normal rs -> D.expect (resume rs) test)
    (observe k p f parse test)

let generate (#b:Type0) (p:P.primitives) (f:X.functions) (parse:TLS.Check.transcript) (s:B.state)
  (k:nat -> code b) (test:E.result (b & B.state) -> Tot real) :
  Lemma (D.expect (E.run (O.Call (Core.Generate DH.group_id) k) (step p f parse) s) test ==
    D.expect (U.sample 32) (fun seed ->
      D.expect (E.run (k (DH.encode (f.public seed))) (step p f parse) (Ex.written f seed s)) test)) =
  let op = Core.Generate DH.group_id in
  let obs = observe k p f parse test in
  call op k p f parse s test;
  assert (D.expect (E.run (O.Call op k) (step p f parse) s) test == D.expect (step p f parse op s) obs);
  E.run_invoke op (Atlas.KeySchedule.Plan.handler p (DH.completion f)) s;
  assert (step p f parse op s ==
    E.run (Core.generate (DH.completion f) DH.group_id) (B.step p Core.real_policy) s);
  Ex.generate p Core.real_policy f s obs;
  D.expect_ext (U.sample 32) (fun seed -> obs (E.Normal (DH.encode (f.public seed),Ex.written f seed s)))
    (fun seed -> D.expect (E.run (k (DH.encode (f.public seed))) (step p f parse) (Ex.written f seed s)) test)

private let success (#a #b:Type0) (p:P.primitives) (f:X.functions) (parse:TLS.Check.transcript) (x:C.x25519_private)
  (k:resume a b) (v:a) (test:E.result (b & B.state) -> Tot real) (y:C.x25519_private) =
  let pub = DH.encode (f.public x) in let pk = DH.encode (f.public y) in
  D.expect (E.run (k v pub pk (H.dh_handle pub pk)) (step p f parse) (Ex.combined f x y)) test

let after (#a #b:Type0) (p:P.primitives) (f:X.functions{X.realizes f}) (parse:TLS.Check.transcript)
  (x:C.x25519_private) (k:resume a b) (miss:code b) (r:option (selected a)) (test:E.result (b & B.state) -> Tot real) =
  let lost = fun () -> D.expect (E.run miss (step p f parse) (Ex.written f x B.initial)) test in
  match r with | None -> lost () | Some v ->
    if v.wire <> f.public x then lost () else
    D.expect (U.sample 32) (success p f parse x k v.local test)

private let flight_exact (#a #b:Type0) (p:P.primitives) (f:X.functions{X.realizes f}) (parse:TLS.Check.transcript)
  (x:C.x25519_private) (k:resume a b) (miss:code b) (r:option (selected a)) (test:E.result (b & B.state) -> Tot real) :
  Lemma (let pub = DH.encode (f.public x) in
    D.expect (E.run (flight pub k miss r) (step p f parse) (Ex.written f x B.initial)) test ==
      after p f parse x k miss r test) =
  let pub = DH.encode (f.public x) in let base = Ex.written f x B.initial in
  match r with | None -> () | Some v ->
  if Bytes.length v.wire = 32 then (
    DH.roundtrip v.wire; DH.roundtrip (f.public x);
    if v.wire = f.public x then (
      let cont = combine k v.local pub in
      assert (flight pub k miss r == O.Call (Core.Generate DH.group_id) cont);
      assert (after p f parse x k miss r test == D.expect (U.sample 32) (success p f parse x k v.local test));
      generate p f parse base cont test;
      let one (y:C.x25519_private) : Lemma (let pk = DH.encode (f.public y) in
        D.expect (E.run (cont pk) (step p f parse) (Ex.written f y base)) test ==
        D.expect (E.run (k v.local pub pk (H.dh_handle pub pk)) (step p f parse) (Ex.combined f x y)) test) =
        let pk = DH.encode (f.public y) in Ex.combine_initialized p f x y;
        E.run_invoke (Core.Combine pub pk) (Atlas.KeySchedule.Plan.handler p (DH.completion f)) (Ex.written f y base);
        call (Core.Combine pub pk) (k v.local pub pk) p f parse (Ex.written f y base) test in
      FStar.Classical.forall_intro one;
      D.expect_ext (U.sample 32) (fun y -> D.expect (E.run (cont (DH.encode (f.public y))) (step p f parse) (Ex.written f y base)) test)
        (success p f parse x k v.local test)))

let exact (#a #b:Type0) (p:P.primitives) (f:X.functions{X.realizes f}) (parse:TLS.Check.transcript)
  (wait:receiver a) (k:resume a b) (miss:code b) (test:E.result (b & B.state) -> Tot real) :
  Lemma (D.expect (E.run (embed wait k miss) (step p f parse) B.initial) test ==
    D.expect (U.sample 32) (fun x -> D.expect (wait (DH.encode (f.public x))) (fun r -> after p f parse x k miss r test))) =
  let cont = between wait k miss in
  generate p f parse B.initial cont test;
  let one (x:C.x25519_private) : Lemma (let pub = DH.encode (f.public x) in
    D.expect (E.run (cont pub) (step p f parse) (Ex.written f x B.initial)) test ==
    D.expect (wait pub) (fun r -> after p f parse x k miss r test)) =
    let pub = DH.encode (f.public x) in let s = Ex.written f x B.initial in
    E.run_sample_bind (wait pub) (flight pub k miss) (step p f parse) s test;
    FStar.Classical.forall_intro (fun r -> flight_exact p f parse x k miss r test);
    D.expect_ext (wait pub) (fun r -> D.expect (E.run (flight pub k miss r) (step p f parse) s) test)
      (fun r -> after p f parse x k miss r test) in
  FStar.Classical.forall_intro one;
  D.expect_ext (U.sample 32) (fun x ->
    D.expect (E.run (cont (DH.encode (f.public x))) (step p f parse) (Ex.written f x B.initial)) test)
    (fun x -> D.expect (wait (DH.encode (f.public x))) (fun r -> after p f parse x k miss r test))

let budget (#a #b:Type0) (wait:receiver a) (k:resume a b) (miss:code b) (n:nat) :
  Lemma (requires Q.bounded miss n /\ (forall v x y h. Q.bounded (k v x y h) n))
    (ensures Q.bounded (embed wait k miss) (n+3)) =
  let one (client:nat) : Lemma (Q.bounded (between wait k miss client) (n+2)) =
    let each (r:option (selected a)) : Lemma (Q.bounded (flight client k miss r) (n+2)) =
      Q.monotone miss n (n+2);
      match r with | None -> () | Some v ->
        if Bytes.length v.wire = 32 && DH.encode v.wire = client then (
          let server (y:nat) : Lemma (Q.bounded (combine k v.local client y) (n+1)) =
            Q.call (Core.Combine client y) (k v.local client y) n in
          FStar.Classical.forall_intro server;
          Q.call (Core.Generate DH.group_id) (combine k v.local client) (n+1)) in
    FStar.Classical.forall_intro each;
    Atlas.KeySchedule.ActiveTrafficFinished.no_calls #Core.request #Core.response (wait client);
    Q.bind (O.sample (wait client)) (flight client k miss) 0 (n+2) in
  FStar.Classical.forall_intro one;
  Q.call (Core.Generate DH.group_id) (between wait k miss) (n+2)

module CS = TLS13.Spec.StateMachine
module Pair = Atlas.KeySchedule.ActiveOrderedPair
module HT = TLS13.Impl.Server.HandshakeTrace
module Install = Atlas.KeySchedule.ActiveFinishedInstall

let preflight (#a:Type0) (local:a) (before:CS.connection_state) : GTot (option (selected a)) =
  match before.cs_model.model_handshake.hs_client_hello with | None -> None | Some ch ->
    match CS.client_hello_kex ch C.KexX25519 with | None -> None | Some wire -> Some {local;wire}

let matched_flight (#a #b:Type0) (f:X.functions{X.realizes f}) (v:CS.handshake_start)
  (d:Bytes.bytes_of_len 128) (op:HT.step) (h:Install.handle) (x:C.x25519_private)
  (local:a) (k:resume a b) (miss:code b) :
  Lemma (requires Pair.derives v d op h /\ v.start_client_key_share_private == Some x)
    (ensures (let pub = DH.encode (f.public x) in
      flight pub k miss (preflight local op.before) ==
        O.Call (Core.Generate DH.group_id) (combine k local pub))) =
  let hs = op.after.cs_model.model_handshake in
  match TLS13.Spec.StateMachine.Correspondence.transcript_checkpoint_bytes
          TLS13.Spec.StateMachine.KeyIdentifiers.TH_SH hs, hs.hs_keys.ks_shared_secret with
  | Some _, Some _ ->
    assert (op.before.cs_model.model_handshake.hs_client_hello == hs.hs_client_hello);
    assert (preflight local op.before == Some {local;wire=f.public x})
  | _ -> false_elim ()
