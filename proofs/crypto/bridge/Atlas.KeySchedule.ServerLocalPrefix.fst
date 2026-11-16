module Atlas.KeySchedule.ServerLocalPrefix

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Server.HandshakeTrace
module LT = TLS13.Impl.Server.LocalTrace
module Local = TLS13.Impl.Server.Driver.BufferedLocal
module Schedule = TLS13.Impl.Server.Schedule
module Replay = Atlas.KeySchedule.ServerFlightReplay
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module Sampling = Atlas.KeySchedule.ServerFlightSampling
module E = Atlas.KeySchedule.Encoding

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let rec cut_correct budget identity secret before after steps initial_sent initial_received =
  if budget > 0 then
    match steps with
    | [] -> ()
    | step::rest ->
      match step.HT.action with
      | HT.Local status local_steps ->
        assert (HT.step_draws step.HT.action == LT.draws local_steps);
        if status = Local.LocalProcessed then (
          let tail = cut (budget-1) step.HT.after rest in
          cut_correct (budget-1) identity secret step.HT.after after rest
            (LT.sent initial_sent local_steps) initial_received;
          Local.append_execution before step.HT.after tail.middle identity secret
            1 (L.length tail.front) tail.last local_steps tail.local_steps;
          LT.sent_append initial_sent local_steps tail.local_steps;
          assert (HT.draws (step::tail.front) ==
            L.append (LT.draws local_steps) (HT.draws tail.front))
        ) else LP.append_l_nil (LT.draws local_steps)
      | _ -> ()

let ready_action position identity secret step =
  match step.HT.action with
  | HT.StartServer -> ()
  | HT.Local _ _ -> ()
  | HT.Flight _ _ _ -> ()
  | HT.Network _ _ _ _ _ -> ()
  | HT.StoppedRefresh _ _ -> ()

let maximal chain identity secret signer hello epoch alg traffic config budget before after steps =
  cut_correct budget identity secret before after steps B.empty B.empty;
  let part = cut budget before steps in
  if part.last = Local.LocalProcessed && L.length part.front < budget then (
    Replay.prefix_available chain identity secret signer hello epoch alg traffic config
      before part.middle part.local_steps;
    match part.remaining with
    | [] -> ()
    | step::_ -> ready_action (L.length part.local_steps) identity secret step
  )

let observed_prefix chain identity secret signer hello epoch alg traffic config budget before after steps
    f write index initial =
  cut_correct budget identity secret before after steps (E.to_bytes initial) B.empty;
  let part = cut budget before steps in
  Sampling.recorded_journal chain identity secret signer hello epoch alg 0 traffic config
    before part.middle f (L.length part.front) part.last write index initial part.local_steps
