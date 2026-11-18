module Atlas.KeySchedule.ClientEntropyPrefix

module CS = TLS13.Spec.StateMachine
module CH = TLS13.Impl.Client.HandshakeTrace
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module SP = TLS13.Impl.Client.StartPreservation
module RT = TLS13.Crypto.RandomTrace
module Initial = Atlas.KeySchedule.ClientInitialPrefix
module Source = Atlas.KeySchedule.ClientStartup
module Startup = Atlas.KeySchedule.PeerStartup
module Sample = Atlas.KeySchedule.ClientStartupSampling
module L = FStar.List.Tot
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let step s =
  match s.action with
  | CH.Local result _ _ ->
    if result.ready_local_processed then (
      assert (result.ready_local_action.next_local_kind <> CT.LocalStartHandshake);
      assert (s.final_history == s.history)
    )
  | CH.Drained -> SP.drained s.before s.after
  | CH.Network old_network network old_app app result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
       SP.network s.before s.after input.DS.buffered_network_read.DS.network_read_buffer_resp
         (Ghost.reveal input.DS.buffered_network_read.DS.network_read_prefix)
         old_network network old_app app
     | BS.DriveExhausted -> ()
     | _ -> false_elim ())

let rec started before after history final_history steps =
  match steps with
  | [] -> ()
  | first::rest ->
    step first;
    started first.after after first.final_history final_history rest

let completed config after history final_history steps fuel status last =
  Initial.public_initial config after history final_history steps fuel status last;
  if not (Some? last && fuel > 0) then (
    match last with | None -> () | Some _ -> ()
  ) else (
    Initial.initial config;
    match steps with
    | first::rest ->
      let start = Sample.actual first in
      if start.successful then (
        Source.selected_frame first.before first.after start.draws;
        started first.after after first.final_history final_history rest
      ) else (
        let draws = ID.indefinite_description_ghost RT.trace
          (Source.outcome (CS.initial config) after history final_history first rest fuel (Some?.v last)) in
        match first.action with | CH.Local _ _ _ -> () | _ -> false_elim ()
      );
      FStar.Classical.exists_intro
        (fun (draws:Sample.samples Sample.widths) -> final_history == L.append history draws) start.draws
    | [] -> false_elim ())

let actual identity secret r =
  completed r.client_config r.client_after r.history r.final_history
    r.client_steps r.client_fuel r.client_status r.client_last;
  if Startup.reached r then Some (Startup.actual identity secret r) else None
