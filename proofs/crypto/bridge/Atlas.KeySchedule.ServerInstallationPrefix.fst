module Atlas.KeySchedule.ServerInstallationPrefix

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Server.HandshakeTrace
module LT = TLS13.Impl.Server.LocalTrace
module ST = TLS13.Impl.Server.Types
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module Schedule = TLS13.Impl.Server.Schedule
module Install = Atlas.KeySchedule.ServerKeyInstallation
module Prefix = Atlas.KeySchedule.ServerLocalPrefix
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let installation_ready (before:CS.connection_state)
  : Lemma
      (requires Some? (Schedule.installation_kind before))
      (ensures Schedule.local_available before /\ not (BL.unsupported before) /\
        before.cs_model.model_control <> CS.ControlNew /\
        before.cs_model.model_control <> CS.ControlHandshaking CS.HsClientHelloReceived)
  =
  match before.cs_model.model_control with
  | CS.ControlHandshaking CS.HsServerHelloSent -> ()
  | CS.ControlHandshaking CS.HsServerFinishedSent -> ()
  | CS.ControlHandshaking CS.HsClientFinishedReceived -> ()
  | _ -> ()

let next identity secret mixed =
  installation_ready mixed.before;
  match mixed.action with
  | HT.Local last steps ->
    (match steps with
     | [] -> false_elim ()
     | local::rest ->
       assert (rest == []);
       Install.next_kind identity secret local;
       Install.succeeds identity secret local;
       Install.frame identity secret local;
       assert (last == BL.LocalProcessed);
       HT.step_sent_complete identity secret mixed;
       local)
  | _ -> false_elim ()

let first_pending (identity secret:B.bytes) (local:LT.step)
  : Lemma
      (requires Install.pending local.before /\ LT.valid identity secret local)
      (ensures
        Schedule.installation_kind local.after == Some ST.LocalInstallClientHandshakeTrafficKeys /\
        local.after.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloSent)
  =
  Install.next_kind identity secret local;
  Install.succeeds identity secret local;
  let _ = Install.recorded identity secret local in
  ()

let pair_cut (before:CS.connection_state) (first second:HT.step) (remaining:list HT.step)
  (first_local second_local:LT.step)
  : Lemma
      (requires first.action == HT.Local BL.LocalProcessed [first_local] /\
        second.action == HT.Local BL.LocalProcessed [second_local])
      (ensures Prefix.cut 2 before (first::second::remaining) ==
        { Prefix.front=[first;second]; Prefix.local_steps=[first_local;second_local];
          Prefix.remaining=remaining; Prefix.middle=second.after; Prefix.last=BL.LocalProcessed })
  =
  assert (Prefix.cut 1 first.after (second::remaining) ==
    { Prefix.front=[second]; Prefix.local_steps=[second_local];
      Prefix.remaining=remaining; Prefix.middle=second.after; Prefix.last=BL.LocalProcessed });
  assert (L.append [first_local] [second_local] == [first_local;second_local])

let no_empty_return (fuel:nat{fuel > 0}) (after:CS.connection_state)
  : Lemma
      (requires CS.ControlHandshaking? after.cs_model.model_control)
      (ensures Workflow.replay_status fuel after [] == None)
  =
  match after.cs_model.model_control with
  | CS.ControlHandshaking _ -> ()
  | _ -> ()

let extract identity secret traffic fuel last before after steps =
  let budget = if fuel < 2 then fuel else 2 in
  Prefix.cut_correct budget identity secret before after steps
    before.cs_wire_log.raw_sent before.cs_wire_log.raw_received;
  if fuel = 0 then ()
  else match steps with
  | [] -> no_empty_return fuel after
  | first::rest ->
    let first_local = next identity secret first in
    Install.frame identity secret first_local;
    first_pending identity secret first_local;
    assert (Workflow.replay_status (fuel-1) after rest == Some last);
    if fuel = 1 then ()
    else match rest with
    | [] -> no_empty_return (fuel-1) after
    | second::remaining ->
      let remaining_fuel : nat = fuel-2 in
      assert (budget == 2);
      let second_local = next identity secret second in
      assert (Workflow.replay_status remaining_fuel after remaining == Some last);
      pair_cut before first second remaining first_local second_local;
      Install.handshake_pair identity secret first_local second_local traffic

let application identity secret traffic fuel last before after steps initial =
  let budget = if fuel = 0 then 0 else 1 in
  Prefix.cut_correct budget identity secret before after steps
    initial before.cs_wire_log.raw_received;
  if fuel = 0 then ()
  else match steps with
  | [] -> no_empty_return fuel after
  | first::rest ->
    let local = next identity secret first in
    assert (Prefix.cut 1 before steps ==
      { Prefix.front=[first]; Prefix.local_steps=[local]; Prefix.remaining=rest;
        Prefix.middle=first.after; Prefix.last=BL.LocalProcessed });
    assert (Workflow.replay_status (fuel-1) after rest == Some last);
    Install.frame identity secret local;
    FStar.Seq.append_empty_r initial;
    assert (HT.sent initial [first] == initial);
    Install.application_write identity secret local traffic
