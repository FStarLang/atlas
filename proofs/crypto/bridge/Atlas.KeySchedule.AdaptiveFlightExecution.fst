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
