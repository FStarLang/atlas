module Atlas.KeySchedule.AdaptiveFlightExecution

module A = Atlas.KeySchedule.AdaptiveFlight
module Base = Atlas.KeySchedule.Adaptive
module Execution = Atlas.KeySchedule.AdaptiveExecution
module Material = Atlas.KeySchedule.Derivations
module Schedule = Atlas.KeySchedule.NoPSKExecution
module Plan = Atlas.KeySchedule.Plan
module B = TLS.Components
module K = TLS.Store
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module L = FStar.List.Tot
module Hello = Atlas.KeySchedule.Hellos
module Flight = Atlas.KeySchedule.ServerFlight
module Front = Atlas.KeySchedule.AdaptiveFrontend
module DH = Atlas.KeySchedule.DH
module Seq = FStar.Seq
module X = Atlas.KeySchedule.X25519
module DHExecution = Atlas.KeySchedule.DHExecution
module Generated = Atlas.KeySchedule.AdaptiveDHExecution
module Entropy = Atlas.KeySchedule.Entropy
module P = TLS.Crypto
module C = TLS13.Crypto.Spec
module Check = TLS.Check
module Core = TLS.Core
module Handles = TLS.Handles

open FStar.Real

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let constructed p parse input d client server shared =
  let x = DH.encode client in
  let y = DH.encode server in
  let hello = d.A.hello x y in
  Hello.bounded input client server;
  match d.A.flight hello with
  | None ->
    Hello.compatible (16798 + Flight.suffix_bound) parse input d.A.hello
      client server Seq.empty;
    Seq.append_empty_r (Hello.raw input client server)
  | Some tail ->
    let constant (_:TLS.Types.bytes) = tail in
    Front.compatible_output Flight.suffix_bound parse input d.A.hello
      constant d.A.finish d.A.observe client server
      (Material.no_psk p shared hello []).Material.server_handshake

let pair_constructed p exchange parse input d =
  let each (client server:C.x25519_private) : Lemma
      (compatible p parse d (DH.encode (exchange.X.public client)) (DH.encode (exchange.X.public server))
        (DH.shared exchange (DH.encode client) (DH.encode (exchange.X.public server)))) =
    constructed p parse input d (exchange.X.public client) (exchange.X.public server)
      (DH.shared exchange (DH.encode client) (DH.encode (exchange.X.public server))) in
  FStar.Classical.forall_intro (fun client -> FStar.Classical.forall_intro (each client))

let schedule p parse dh s d x y shared test =
  let hello = d.A.hello x y in
  let fin = layout_transcript p d x y shared in
  let old = Schedule.make_nodes x y hello [] in
  let r = Schedule.make_nodes x y hello fin in
  let m = Material.no_psk p shared hello fin in
  let first = Schedule.handshake_witnesses r m in
  let second = Schedule.application_witnesses r m in
  let middle = Plan.finish p s first in
  Schedule.materialized p s x y shared hello fin r;
  Schedule.authorized parse x y hello fin r;
  Schedule.commands_match r m;
  Execution.shapes x y hello fin old r m;
  FStar.List.Tot.Properties.append_mem_forall first second;
  let each (e:Plan.entry) : Lemma
      (L.mem e first \/ L.mem e second ==> Plan.authorized parse e.operation) =
    if L.mem e first || L.mem e second then
      Plan.operation_member e (Schedule.witnesses r m) in
  FStar.Classical.forall_intro each;
  assert (m.server_handshake == (Material.no_psk p shared hello []).server_handshake)
    by (FStar.Tactics.norm [delta_only [`%Material.no_psk]; iota; zeta]; FStar.Tactics.smt ());
  (match d.A.flight hello with
   | None -> ()
   | Some _ ->
     Execution.application p parse dh middle (A.application_driver d) x y hello fin m test);
  Execution.answer_value (Plan.address old.client_handshake) {K.value=m.client_handshake; K.honest=true};
  Execution.answer_value (Plan.address old.server_handshake) {K.value=m.server_handshake; K.honest=true};
  Execution.outputs p parse dh middle (Plan.address old.client_handshake) (Plan.address old.server_handshake)
    {K.value=m.client_handshake; K.honest=true} {K.value=m.server_handshake; K.honest=true}
    (fun client server ->
      A.continue d x y hello (fst client).K.value (fst server).K.value);
  Execution.plan_then p parse dh s first (Base.handshake_commands old)
    (A.handshake_outputs d x y hello old) test

private let combine (p:P.primitives) (parse:Check.transcript) (exchange:X.functions{X.realizes exchange})
  (d:A.driver) (client server:C.x25519_private)
  (test:E.result (bool & B.state) -> Tot real)
  : Lemma
      (requires pair_compatible p parse exchange d)
      (ensures D.expect
        (E.run (A.combine_schedule d (DH.encode (exchange.public client)) (DH.encode (exchange.public server)))
          (Plan.checked_handler p parse (DH.completion exchange))
          (DHExecution.written exchange server (DHExecution.written exchange client B.initial))) test ==
        test (E.Normal (pair_result p exchange d client server))) =
  let x = DH.encode (exchange.X.public client) in
  let y = DH.encode (exchange.X.public server) in
  let s = DHExecution.written exchange server (DHExecution.written exchange client B.initial) in
  let next = DHExecution.combined exchange client server in
  DHExecution.combine_initialized p exchange client server;
  E.run_invoke (Core.Combine x y) (Plan.handler p (DH.completion exchange)) s;
  E.call_normal #Core.request #bool #B.state #Core.response (Core.Combine x y)
    (fun _ -> A.schedule d x y) (Plan.checked_handler p parse (DH.completion exchange)) s next
    (Handles.dh_handle x y);
  Schedule.initialized p exchange client server;
  schedule p parse (DH.completion exchange) next d x y
    (DH.shared exchange (DH.encode client) y) test

let run p parse exchange d test =
  Generated.generate p parse exchange B.initial (A.server_generation d) test;
  let result (client server:C.x25519_private) : real =
    test (E.Normal (pair_result p exchange d client server)) in
  let one (client:C.x25519_private) : Lemma
      (D.expect (E.run (A.server_generation d (DH.encode (exchange.X.public client)))
        (Plan.checked_handler p parse (DH.completion exchange))
        (DHExecution.written exchange client B.initial)) test ==
       D.expect (Entropy.sample 32) (result client)) =
    let x = DH.encode (exchange.X.public client) in
    let s = DHExecution.written exchange client B.initial in
    Generated.generate p parse exchange s (A.combine_schedule d x) test;
    FStar.Classical.forall_intro (fun (server:C.x25519_private) ->
      combine p parse exchange d client server test);
    D.expect_ext (Entropy.sample 32)
      (fun server -> D.expect (E.run (A.combine_schedule d x (DH.encode (exchange.X.public server)))
        (Plan.checked_handler p parse (DH.completion exchange))
        (DHExecution.written exchange server s)) test)
      (result client) in
  FStar.Classical.forall_intro one;
  D.expect_ext (Entropy.sample 32)
    (fun client -> D.expect (E.run (A.server_generation d (DH.encode (exchange.X.public client)))
      (Plan.checked_handler p parse (DH.completion exchange))
      (DHExecution.written exchange client B.initial)) test)
    (fun client -> D.expect (Entropy.sample 32) (result client));
  Entropy.independent_joint_expectation 32 32 result;
  D.expect_ext (Entropy.independent 32 32) (fun (client,server) -> result client server)
    (fun (client,server) -> test (E.Normal (pair_result p exchange d client server)));
  Plan.interpret_checked p parse (DH.completion exchange) B.initial (A.program d) test

#push-options "--fuel 1 --ifuel 1"
let observe p parse exchange d on_win test =
  E.observe_return (O.link (A.program d) (Check.implementation parse (DH.completion exchange) false 0))
    (B.step p Core.real_policy) B.initial on_win;
  assert (Check.observe p parse (DH.completion exchange) Core.real_policy false 0 (A.program d) on_win ==
    D.map (E.resolve on_win)
      (E.run (O.link (A.program d) (Check.implementation parse (DH.completion exchange) false 0))
        (B.step p Core.real_policy) B.initial))
    by (FStar.Tactics.trefl ());
  D.expect_map
    (E.run (O.link (A.program d) (Check.implementation parse (DH.completion exchange) false 0))
      (B.step p Core.real_policy) B.initial)
    (E.resolve on_win) test;
  run p parse exchange d (fun result -> test (E.resolve on_win result));
  D.expect_map (Entropy.independent 32 32) (public_result p exchange d) test;
  assert (model p exchange d == D.map (public_result p exchange d) (Entropy.independent 32 32))
    by (FStar.Tactics.trefl ());
  D.expect_ext (Entropy.independent 32 32)
    (fun (client,server) -> test (E.resolve on_win (E.Normal (pair_result p exchange d client server))))
    (fun seeds -> test (public_result p exchange d seeds))
#pop-options

let security p parse exchange canonical_limit d on_win preprocess entry sodh xtr xpd hash
    endpoint_hash early output_cost =
  A.security p parse (DH.completion exchange) canonical_limit d on_win
    preprocess entry sodh xtr xpd hash endpoint_hash early output_cost;
  observe p parse exchange d on_win (D.indicator (fun b -> b))
