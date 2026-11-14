module Atlas.KeySchedule.Adaptive

module H = TLS.Handles
module Core = TLS.Core
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module Plan = Atlas.KeySchedule.Plan
module Schedule = Atlas.KeySchedule.NoPSKExecution
module DH = Atlas.KeySchedule.DH

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let outputs_bounded (left right:H.output_handle) (continue:answer -> answer -> code) (budget:nat)
  : Lemma
      (requires forall first second. Q.bounded (continue first second) budget)
      (ensures Q.bounded (outputs left right continue) (budget+2)) =
  let each (first:answer) : Lemma
      (Q.bounded (O.Call (Core.GetOutput right) (continue first)) (budget+1)) =
    Q.call #Core.request #bool #Core.response (Core.GetOutput right) (continue first) budget in
  FStar.Classical.forall_intro each;
  Q.call #Core.request #bool #Core.response (Core.GetOutput left)
    (fun first -> O.Call (Core.GetOutput right) (continue first)) (budget+1)

let application_outputs_bounded d x y hello finished client_handshake server_handshake r
  : Lemma (Q.bounded (application_outputs d x y hello finished client_handshake server_handshake r ()) 2) =
  outputs_bounded (Plan.address r.Schedule.client_application) (Plan.address r.Schedule.server_application)
    (fun client server -> O.Ret (d.observe x y hello finished client_handshake server_handshake
      (fst client).TLS.Store.value (fst server).TLS.Store.value)) 0

let application_bounded d x y hello finished client_handshake server_handshake
  : Lemma (Q.bounded (application d x y hello finished client_handshake server_handshake) 4) =
  let r = Schedule.make_nodes x y hello finished in
  Plan.bounded (application_commands r);
  application_outputs_bounded d x y hello finished client_handshake server_handshake r;
  assert (FStar.List.Tot.length (application_commands r) == 2)
    by (FStar.Tactics.norm [delta_only [`%application_commands; `%FStar.List.Tot.length]; iota; zeta]);
  Q.bind (Plan.program (application_commands r))
    (application_outputs d x y hello finished client_handshake server_handshake r) 2 2

let handshake_outputs_bounded d x y hello r
  : Lemma (Q.bounded (handshake_outputs d x y hello r ()) 6) =
  let each (client:answer) : Lemma
      (forall (server:answer).
        Q.bounded (application d x y hello (d.finish_transcript hello (fst server).TLS.Store.value)
          (fst client).TLS.Store.value (fst server).TLS.Store.value) 4) =
    FStar.Classical.forall_intro (fun (server:answer) ->
      application_bounded d x y hello (d.finish_transcript hello (fst server).TLS.Store.value)
        (fst client).TLS.Store.value (fst server).TLS.Store.value) in
  FStar.Classical.forall_intro each;
  outputs_bounded (Plan.address r.Schedule.client_handshake) (Plan.address r.Schedule.server_handshake)
    (fun client server ->
      application d x y hello (d.finish_transcript hello (fst server).TLS.Store.value)
        (fst client).TLS.Store.value (fst server).TLS.Store.value) 4

let schedule_bounded d x y : Lemma (Q.bounded (schedule d x y) 13) =
  let hello = d.hello x y in
  let r = Schedule.make_nodes x y hello [] in
  Plan.bounded (handshake_commands r);
  handshake_outputs_bounded d x y hello r;
  assert (FStar.List.Tot.length (handshake_commands r) == 7)
    by (FStar.Tactics.norm [delta_only [`%handshake_commands; `%FStar.List.Tot.length]; iota; zeta]);
  Q.bind (Plan.program (handshake_commands r)) (handshake_outputs d x y hello r) 7 6

let bounded d =
  let client (x:nat) : Lemma
      (Q.bounded (O.Call (Core.Generate DH.group_id) (fun y ->
        O.Call (Core.Combine x y) (fun _ -> schedule d x y))) 15) =
    let server (y:nat) : Lemma
        (Q.bounded (O.Call (Core.Combine x y) (fun _ -> schedule d x y)) 14) =
      schedule_bounded d x y;
      Q.call #Core.request #bool #Core.response (Core.Combine x y) (fun _ -> schedule d x y) 13 in
    FStar.Classical.forall_intro server;
    Q.call #Core.request #bool #Core.response (Core.Generate DH.group_id) (fun y ->
      O.Call (Core.Combine x y) (fun _ -> schedule d x y)) 14 in
  FStar.Classical.forall_intro client;
  Q.call #Core.request #bool #Core.response (Core.Generate DH.group_id) (fun x ->
    O.Call (Core.Generate DH.group_id) (fun y ->
      O.Call (Core.Combine x y) (fun _ -> schedule d x y))) 15

let security p parse dh canonical_limit d on_win preprocess entry sodh xtr xpd hash endpoint_hash early output_cost =
  bounded d;
  TLS.Security.bound p parse dh 0 canonical_limit 16 (program d) on_win
    preprocess entry sodh xtr xpd hash endpoint_hash early output_cost
