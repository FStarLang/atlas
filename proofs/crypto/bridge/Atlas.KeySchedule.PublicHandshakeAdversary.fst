module Atlas.KeySchedule.PublicHandshakeAdversary

open FStar.Real

module A = Atlas.KeySchedule.AdaptiveFlight
module Run = Atlas.KeySchedule.AdaptiveFlightExecution
module Generated = Atlas.KeySchedule.AdaptiveDHExecution
module DH = Atlas.KeySchedule.DH
module DHExecution = Atlas.KeySchedule.DHExecution
module X = Atlas.KeySchedule.X25519
module C = TLS13.Crypto.Spec
module P = TLS.Crypto
module B = TLS.Components
module Core = TLS.Core
module Check = TLS.Check
module Schedule = Atlas.KeySchedule.NoPSKExecution
module Plan = Atlas.KeySchedule.Plan
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Q = SSProve.QueryBound
module Entropy = Atlas.KeySchedule.Entropy
module H = TLS.Handles
module Material = Atlas.KeySchedule.Derivations

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let protected_result p exchange selected client server =
  assert (fst (Run.pair_result p exchange (adapter selected) client server) ==
    (let keys = Material.no_psk p
      (DH.shared exchange (DH.encode client) (DH.encode (exchange.public server))) selected.hello [] in
     selected.observe keys.client_handshake keys.server_handshake))
    by (FStar.Tactics.norm [delta_only [`%Run.pair_result; `%Run.evaluate; `%Run.finished;
      `%Run.layout_transcript; `%adapter; `%Material.no_psk]; iota; zeta]; FStar.Tactics.smt ())

let bounded d =
  let client (x:nat) : Lemma (Q.bounded (server_generation d x) 15) =
    let server (y:nat) : Lemma (Q.bounded (dispatch d x y) 14) =
      match d x y with
      | Stopped _ -> ()
      | Protected selected ->
        A.bounded (adapter selected);
        assert (Q.bounded (A.server_generation (adapter selected) x) 15);
        assert (Q.bounded (A.combine_schedule (adapter selected) x y) 14) in
    FStar.Classical.forall_intro server;
    Q.call #Core.request #bool #Core.response (Core.Generate DH.group_id) (dispatch d x) 14 in
  FStar.Classical.forall_intro client;
  Q.call #Core.request #bool #Core.response (Core.Generate DH.group_id) (server_generation d) 15

private let adapter_layout (p:P.primitives) (selected:protected) (x y:nat) (shared:SSProve.Word.word 256)
  : Lemma (Run.layout_transcript p (adapter selected) x y shared == selected.hello)
  =
  assert (Run.layout_transcript p (adapter selected) x y shared == selected.hello)
    by (FStar.Tactics.norm [delta_only [`%Run.layout_transcript; `%Run.finished; `%adapter]; iota; zeta];
      FStar.Tactics.smt ())

private let dispatched (p:P.primitives) (parse:Check.transcript) (exchange:X.functions{X.realizes exchange})
  (d:driver) (client server:C.x25519_private) (test:E.result (bool & B.state) -> Tot real)
  : Lemma
      (requires pair_compatible parse exchange d)
      (ensures D.expect
        (E.run (dispatch d (DH.encode (exchange.public client)) (DH.encode (exchange.public server)))
          (Plan.checked_handler p parse (DH.completion exchange))
          (DHExecution.written exchange server (DHExecution.written exchange client B.initial))) test ==
        test (E.Normal (evaluate p exchange d client server)))
  =
  let x = DH.encode (exchange.public client) in
  let y = DH.encode (exchange.public server) in
  assert (compatible parse d x y);
  match d x y with
  | Stopped _ -> ()
  | Protected selected ->
    let s = DHExecution.written exchange server (DHExecution.written exchange client B.initial) in
    let next = DHExecution.combined exchange client server in
    let driver = adapter selected in
    DHExecution.combine_initialized p exchange client server;
    E.run_invoke (Core.Combine x y) (Plan.handler p (DH.completion exchange)) s;
    E.call_normal #Core.request #bool #B.state #Core.response (Core.Combine x y)
      (fun _ -> A.schedule driver x y) (Plan.checked_handler p parse (DH.completion exchange)) s next
      (H.dh_handle x y);
    Schedule.initialized p exchange client server;
    adapter_layout p selected x y (DH.shared exchange (DH.encode client) y);
    assert (Schedule.compatible parse x y selected.hello selected.hello);
    Run.schedule p parse (DH.completion exchange) next driver x y
      (DH.shared exchange (DH.encode client) y) test

let run p parse exchange d test =
  Generated.generate p parse exchange B.initial (server_generation d) test;
  let result (client server:C.x25519_private) : real =
    test (E.Normal (evaluate p exchange d client server)) in
  let one (client:C.x25519_private) : Lemma
      (D.expect (E.run (server_generation d (DH.encode (exchange.public client)))
        (Plan.checked_handler p parse (DH.completion exchange))
        (DHExecution.written exchange client B.initial)) test ==
       D.expect (Entropy.sample 32) (result client)) =
    let x = DH.encode (exchange.public client) in
    let s = DHExecution.written exchange client B.initial in
    Generated.generate p parse exchange s (dispatch d x) test;
    FStar.Classical.forall_intro (fun (server:C.x25519_private) -> dispatched p parse exchange d client server test);
    D.expect_ext (Entropy.sample 32)
      (fun server -> D.expect (E.run (dispatch d x (DH.encode (exchange.public server)))
        (Plan.checked_handler p parse (DH.completion exchange))
        (DHExecution.written exchange server s)) test)
      (result client) in
  FStar.Classical.forall_intro one;
  D.expect_ext (Entropy.sample 32)
    (fun client -> D.expect (E.run (server_generation d (DH.encode (exchange.public client)))
      (Plan.checked_handler p parse (DH.completion exchange))
      (DHExecution.written exchange client B.initial)) test)
    (fun client -> D.expect (Entropy.sample 32) (result client));
  Entropy.independent_joint_expectation 32 32 result;
  D.expect_ext (Entropy.independent 32 32) (fun (client,server) -> result client server)
    (fun (client,server) -> test (E.Normal (evaluate p exchange d client server)));
  Plan.interpret_checked p parse (DH.completion exchange) B.initial (program d) test

#push-options "--fuel 1 --ifuel 1"
let observe p parse exchange d on_win test =
  E.observe_return (O.link (program d) (Check.implementation parse (DH.completion exchange) false 0))
    (B.step p Core.real_policy) B.initial on_win;
  assert (Check.observe p parse (DH.completion exchange) Core.real_policy false 0 (program d) on_win ==
    D.map (E.resolve on_win)
      (E.run (O.link (program d) (Check.implementation parse (DH.completion exchange) false 0))
        (B.step p Core.real_policy) B.initial)) by (FStar.Tactics.trefl ());
  D.expect_map
    (E.run (O.link (program d) (Check.implementation parse (DH.completion exchange) false 0))
      (B.step p Core.real_policy) B.initial) (E.resolve on_win) test;
  run p parse exchange d (fun result -> test (E.resolve on_win result));
  D.expect_map (Entropy.independent 32 32) (public_result p exchange d) test;
  assert (model p exchange d == D.map (public_result p exchange d) (Entropy.independent 32 32))
    by (FStar.Tactics.trefl ());
  D.expect_ext (Entropy.independent 32 32)
    (fun (client,server) -> test (E.resolve on_win (E.Normal (evaluate p exchange d client server))))
    (fun seeds -> test (public_result p exchange d seeds))
#pop-options

let security p parse exchange canonical_limit d on_win preprocess entry sodh xtr xpd hash
    endpoint_hash early output_cost =
  bounded d;
  TLS.Security.bound p parse (DH.completion exchange) 0 canonical_limit 16 (program d) on_win
    preprocess entry sodh xtr xpd hash endpoint_hash early output_cost;
  observe p parse exchange d on_win (D.indicator (fun b -> b))
