module Atlas.KeySchedule.AdaptiveDHExecution

module C = TLS13.Crypto.Spec
module P = TLS.Crypto
module B = TLS.Components
module H = TLS.Handles
module Core = TLS.Core
module Check = TLS.Check
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module DHExecution = Atlas.KeySchedule.DHExecution
module Entropy = Atlas.KeySchedule.Entropy
module A = Atlas.KeySchedule.Adaptive
module Execution = Atlas.KeySchedule.AdaptiveExecution
module Schedule = Atlas.KeySchedule.NoPSKExecution
module Plan = Atlas.KeySchedule.Plan

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let generate (p:P.primitives) (parse:Check.transcript) (f:X.functions) (s:B.state)
  (continue:nat -> A.code) (test:E.result (bool & B.state) -> Tot FStar.Real.real)
  : Lemma
      (D.expect (E.run (O.Call (Core.Generate DH.group_id) continue)
        (Plan.checked_handler p parse (DH.completion f)) s) test ==
       D.expect (Entropy.sample 32) (fun seed ->
         D.expect (E.run (continue (DH.encode (f.public seed)))
           (Plan.checked_handler p parse (DH.completion f)) (DHExecution.written f seed s)) test)) =
  let handler = Plan.checked_handler p parse (DH.completion f) in
  let request = Core.Generate DH.group_id in
  E.run_invoke request (Plan.handler p (DH.completion f)) s;
  assert (handler request s ==
    E.run (Core.generate (DH.completion f) DH.group_id) (B.step p Core.real_policy) s);
  assert (E.run (O.Call request continue) handler s ==
    E.bind (handler request s) (fun xs -> E.run (continue (fst xs)) handler (snd xs)))
    by (FStar.Tactics.trefl ());
  E.expect_bind (handler request s)
    (fun xs -> E.run (continue (fst xs)) handler (snd xs)) test;
  let outer (result:E.result (nat & B.state)) : FStar.Real.real =
    match result with
    | E.Win -> test E.Win
    | E.Normal (value,next) -> D.expect (E.run (continue value) handler next) test in
  D.expect_ext (handler request s)
    (fun result -> match result with
      | E.Win -> test E.Win
      | E.Normal xs -> D.expect (E.run (continue (fst xs)) handler (snd xs)) test) outer;
  assert (D.expect (E.run (O.Call request continue) handler s) test ==
    D.expect (handler request s) outer);
  DHExecution.generate p Core.real_policy f s outer;
  D.expect_ext (Entropy.sample 32)
    (fun seed -> outer (E.Normal (DH.encode (f.public seed),DHExecution.written f seed s)))
    (fun seed -> D.expect (E.run (continue (DH.encode (f.public seed)))
      (Plan.checked_handler p parse (DH.completion f)) (DHExecution.written f seed s)) test)

let combine (p:P.primitives) (parse:Check.transcript) (f:X.functions{X.realizes f}) (d:A.driver)
  (client server:C.x25519_private)
  (test:E.result (bool & B.state) -> Tot FStar.Real.real)
  : Lemma
      (requires compatible p parse f d)
      (ensures
        (let x = DH.encode (f.public client) in
         let y = DH.encode (f.public server) in
         D.expect (E.run (A.combine_schedule d x y)
           (Plan.checked_handler p parse (DH.completion f))
           (DHExecution.written f server (DHExecution.written f client B.initial))) test ==
           test (E.Normal (evaluate p f d client server)))) =
  let x = DH.encode (f.public client) in
  let y = DH.encode (f.public server) in
  let s = DHExecution.written f server (DHExecution.written f client B.initial) in
  let next = DHExecution.combined f client server in
  DHExecution.combine_initialized p f client server;
  E.run_invoke (Core.Combine x y) (Plan.handler p (DH.completion f)) s;
  E.call_normal #Core.request #bool #B.state #Core.response (Core.Combine x y)
    (fun _ -> A.schedule d x y) (Plan.checked_handler p parse (DH.completion f)) s next (H.dh_handle x y);
  Schedule.initialized p f client server;
  Execution.schedule p parse (DH.completion f) next d x y (DH.shared f (DH.encode client) y) test

let run p parse f d test =
  assert (A.program d == O.Call (Core.Generate DH.group_id) (A.server_generation d))
    by (FStar.Tactics.trefl ());
  generate p parse f B.initial (A.server_generation d) test;
  let observe (client server:C.x25519_private) : FStar.Real.real =
    test (E.Normal (evaluate p f d client server)) in
  let one (client:C.x25519_private) : Lemma
      (D.expect (E.run (A.server_generation d (DH.encode (f.public client)))
        (Plan.checked_handler p parse (DH.completion f))
        (DHExecution.written f client B.initial)) test ==
       D.expect (Entropy.sample 32) (observe client)) =
    let x = DH.encode (f.public client) in
    let s = DHExecution.written f client B.initial in
    assert (A.server_generation d x == O.Call (Core.Generate DH.group_id) (A.combine_schedule d x))
      by (FStar.Tactics.trefl ());
    generate p parse f s (A.combine_schedule d x) test;
    FStar.Classical.forall_intro (fun (server:C.x25519_private) -> combine p parse f d client server test);
    D.expect_ext (Entropy.sample 32)
      (fun server -> D.expect (E.run (A.combine_schedule d x (DH.encode (f.public server)))
        (Plan.checked_handler p parse (DH.completion f))
        (DHExecution.written f server s)) test)
      (observe client) in
  FStar.Classical.forall_intro one;
  D.expect_ext (Entropy.sample 32)
    (fun client -> D.expect (E.run (A.server_generation d (DH.encode (f.public client)))
      (Plan.checked_handler p parse (DH.completion f))
      (DHExecution.written f client B.initial)) test)
    (fun client -> D.expect (Entropy.sample 32) (observe client));
  Entropy.independent_joint_expectation 32 32 observe;
  D.expect_ext (Entropy.independent 32 32) (fun (client,server) -> observe client server)
    (fun (client,server) -> test (E.Normal (evaluate p f d client server)));
  Plan.interpret_checked p parse (DH.completion f) B.initial (A.program d) test

#push-options "--fuel 1 --ifuel 1"
let observe p parse f d on_win test =
  E.observe_return (O.link (A.program d) (Check.implementation parse (DH.completion f) false 0))
    (B.step p Core.real_policy) B.initial on_win;
  assert (Check.observe p parse (DH.completion f) Core.real_policy false 0 (A.program d) on_win ==
    D.map (E.resolve on_win)
      (E.run (O.link (A.program d) (Check.implementation parse (DH.completion f) false 0))
        (B.step p Core.real_policy) B.initial))
    by (FStar.Tactics.trefl ());
  D.expect_map
    (E.run (O.link (A.program d) (Check.implementation parse (DH.completion f) false 0))
      (B.step p Core.real_policy) B.initial)
    (E.resolve on_win) test;
  run p parse f d (fun result -> test (E.resolve on_win result));
  D.expect_map (Entropy.independent 32 32) (public_result p f d) test;
  assert (model p f d == D.map (public_result p f d) (Entropy.independent 32 32))
    by (FStar.Tactics.trefl ());
  D.expect_ext (Entropy.independent 32 32)
    (fun (client,server) -> test (E.resolve on_win (E.Normal (evaluate p f d client server))))
    (fun seeds -> test (public_result p f d seeds))
#pop-options

let security p parse f canonical_limit d on_win preprocess entry sodh xtr xpd hash endpoint_hash early output_cost =
  A.security p parse (DH.completion f) canonical_limit d on_win
    preprocess entry sodh xtr xpd hash endpoint_hash early output_cost;
  observe p parse f d on_win (D.indicator (fun b -> b))
