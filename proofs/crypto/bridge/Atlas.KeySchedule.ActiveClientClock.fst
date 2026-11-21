module Atlas.KeySchedule.ActiveClientClock

module N = Atlas.KeySchedule.ActiveHandshake
module H = TLS13.Impl.Client.HandshakeTrace
module W = TLS13.Impl.Client.HandshakeTrace.Workflow
module DS = TLS13.Impl.Client.Driver.State
module CT = TLS13.Impl.Client.Types
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module CS = TLS13.Spec.StateMachine
module RT = TLS13.Crypto.RandomTrace
module SZ = FStar.SizeT

type cursor =
  | Tick : pos -> cursor
  | Drain : pos -> cursor
  | Read : pos -> cursor
  | Stop : DS.driver_workflow_status -> cursor

let boundary (fuel:nat) (st:CS.connection_state) : cursor =
  if fuel = 0 then Stop DS.DriverWorkflowExhausted
  else if W.application_ready st then Stop DS.DriverWorkflowOk
  else if CS.ControlFailed? st.cs_model.model_control then Stop DS.DriverWorkflowStepFailed
  else Tick fuel

let advance (pc:cursor) (s:H.step) : GTot (option cursor) =
  match pc,s.action with
  | Tick fuel,H.Local local _ _ ->
    if not (W.entry_active s.before) then None
    else if local.DS.ready_local_processed then
      if local.ready_local_resp.CT.status = CT.StepOk && H.write_complete s.action then Some (Drain fuel)
      else Some (Stop DS.DriverWorkflowStepFailed)
    else if local.ready_local_action.CT.next_local_ready || not (W.handshake_read_allowed s.before)
    then Some (Stop DS.DriverWorkflowStepFailed)
    else Some (Read fuel)
  | Drain fuel,H.Drained -> Some (boundary (fuel-1) s.after)
  | Read fuel,H.Network _ _ _ _ result ->
    if SZ.v (Ghost.reveal result.BN.completed_drive_read_fuel) <> fuel then None
    else (match result.completed_drive_outcome with
      | BS.DriveYield _ _ _ _ | BS.DriveProgress _ _ _ -> Some (boundary (fuel-1) s.after)
      | BS.DriveExhausted -> Some (Stop DS.DriverWorkflowExhausted)
      | _ -> Some (Stop DS.DriverWorkflowStepFailed))
  | _ -> None

let public_status (pc:cursor) : N.status =
  match pc with | Stop DS.DriverWorkflowOk -> N.Success | Stop _ -> N.Failure | _ -> N.Running

let rec run (pc:cursor) (steps:list H.step) : GTot (option DS.driver_workflow_status) (decreases steps) =
  match steps with
  | [] -> (match pc with | Stop status -> Some status | _ -> None)
  | s::tl -> (match advance pc s with | None -> None | Some next -> run next tl)

let rec exact (fuel:nat) (before after:CS.connection_state) (history final:RT.trace)
  (ss:list H.step{H.follows before after history final ss})
  : Lemma (run (boundary fuel before) ss == W.replay_status fuel after ss) (decreases ss) =
  match ss with
  | [] -> ()
  | s::tl ->
    assert (s.before == before);
    if fuel = 0 then () else if not (W.entry_active before) then () else
    let remaining : nat = fuel-1 in
    assert (boundary fuel before == Tick fuel);
    match s.action with
    | H.Local local _ _ ->
      if local.ready_local_processed then (
        if local.ready_local_resp.status = CT.StepOk && H.write_complete s.action then (
          assert (advance (Tick fuel) s == Some (Drain fuel));
          assert (run (Tick fuel) ss == run (Drain fuel) tl);
          match tl with
          | [] -> ()
          | next::tail -> (match next.action with
            | H.Drained ->
              assert (run (Drain fuel) tl == run (boundary remaining next.after) tail);
              exact remaining next.after after next.final_history final tail
            | _ -> ()))
        else (
          assert (advance (Tick fuel) s == Some (Stop DS.DriverWorkflowStepFailed));
          assert (run (Tick fuel) ss == run (Stop DS.DriverWorkflowStepFailed) tl);
          match tl with | [] -> W.local_stops fuel after s | _::_ -> ()))
      else if local.ready_local_action.next_local_ready || not (W.handshake_read_allowed s.before)
      then (match tl with | [] | _::_ -> ())
      else (
        assert (advance (Tick fuel) s == Some (Read fuel));
        assert (run (Tick fuel) ss == run (Read fuel) tl);
        match tl with
        | [] -> ()
        | next::tail -> (match next.action with
          | H.Network _ _ _ _ result ->
            if SZ.v (Ghost.reveal result.completed_drive_read_fuel) = fuel then
              (match result.completed_drive_outcome with
               | BS.DriveYield _ _ _ _ | BS.DriveProgress _ _ _ ->
                 assert (advance (Read fuel) next == Some (boundary remaining next.after));
                 assert (run (Read fuel) tl == run (boundary remaining next.after) tail);
                 exact remaining next.after after next.final_history final tail
               | _ -> (match tail with | [] | _::_ -> ()))
          | _ -> ()))
    | _ -> ()
