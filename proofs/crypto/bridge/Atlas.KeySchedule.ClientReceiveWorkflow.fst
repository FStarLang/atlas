module Atlas.KeySchedule.ClientReceiveWorkflow

module HT = TLS13.Impl.Client.HandshakeTrace
module BS = Common.BufferedStream
module Local = Atlas.KeySchedule.ClientAuthenticationLocal
module Finished = Atlas.KeySchedule.ClientFinished
module CT = TLS13.Impl.Client.Types

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let head fuel after first rest final_history last =
  Finished.replay_local fuel after first rest last;
  Local.complete first;
  match first.HT.action with
  | HT.Local action _ _ ->
    if action.ready_local_action.next_local_ready then (
      if HT.continuing first.action then (
        match rest with
        | [] -> false_elim ()
        | drained::tail -> ()
      )
    ) else (
      assert (not action.ready_local_processed);
      match rest with
      | [] -> false_elim ()
      | network::tail ->
        match network.HT.action with
        | HT.Network _ _ _ _ execution ->
          (match execution.completed_drive_outcome with
           | BS.DriveYield _ _ _ _ | BS.DriveReject _ _ _ | BS.DriveExhausted -> ()
           | _ -> false_elim ())
        | _ -> false_elim ()
    )
  | _ -> false_elim ()

let rec status fuel after steps last =
  if fuel = 0 then ()
  else match steps with
  | first::second::tail ->
    (match first.HT.action, second.HT.action with
     | HT.Local action _ _, HT.Drained ->
       if action.ready_local_processed && action.ready_local_resp.status = CT.StepOk &&
         HT.write_complete first.action then status (fuel-1) after tail last
     | HT.Local action _ _, HT.Network _ _ _ _ execution ->
       if not action.ready_local_processed && not action.ready_local_action.next_local_ready then (
         match execution.completed_drive_outcome with
         | BS.DriveYield _ _ _ _ | BS.DriveProgress _ _ _ -> status (fuel-1) after tail last
         | _ -> ()
       )
     | _ -> ())
  | _ -> ()
