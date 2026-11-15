module Atlas.KeySchedule.AdaptiveFlight

module A = Atlas.KeySchedule.Adaptive
module B = TLS13.Bytes
module E = Atlas.KeySchedule.Encoding
module Core = TLS.Core
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module Plan = Atlas.KeySchedule.Plan
module Schedule = Atlas.KeySchedule.NoPSKExecution
module DH = Atlas.KeySchedule.DH
module K = TLS.Store

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

private let continue_bounded d x y hello client server
  : Lemma (Q.bounded (continue d x y hello client server) 4) =
  match d.flight hello with
  | None -> ()
  | Some tail ->
    let before = E.from_bytes (B.append (E.to_bytes hello) (E.to_bytes tail)) in
    A.application_bounded (application_driver d) x y hello (d.finish before server) client server

private let outputs_bounded d x y hello r
  : Lemma (Q.bounded (handshake_outputs d x y hello r ()) 6) =
  let each (client:A.answer) : Lemma
      (forall (server:A.answer).
        Q.bounded (continue d x y hello (fst client).K.value (fst server).K.value) 4) =
    FStar.Classical.forall_intro (fun (server:A.answer) ->
      continue_bounded d x y hello (fst client).K.value (fst server).K.value) in
  FStar.Classical.forall_intro each;
  A.outputs_bounded (Plan.address r.Schedule.client_handshake)
    (Plan.address r.Schedule.server_handshake)
    (fun client server -> continue d x y hello (fst client).K.value (fst server).K.value) 4

private let schedule_bounded d x y : Lemma (Q.bounded (schedule d x y) 13) =
  let hello = d.hello x y in
  let r = Schedule.make_nodes x y hello [] in
  Plan.bounded (A.handshake_commands r);
  outputs_bounded d x y hello r;
  assert (FStar.List.Tot.length (A.handshake_commands r) == 7)
    by (FStar.Tactics.norm [delta_only [`%A.handshake_commands; `%FStar.List.Tot.length]; iota; zeta]);
  Q.bind (Plan.program (A.handshake_commands r)) (handshake_outputs d x y hello r) 7 6

let bounded d =
  let client (x:nat) : Lemma (Q.bounded (server_generation d x) 15) =
    let server (y:nat) : Lemma (Q.bounded (combine_schedule d x y) 14) =
      schedule_bounded d x y;
      Q.call #Core.request #bool #Core.response (Core.Combine x y) (fun _ -> schedule d x y) 13 in
    FStar.Classical.forall_intro server;
    Q.call #Core.request #bool #Core.response (Core.Generate DH.group_id) (combine_schedule d x) 14 in
  FStar.Classical.forall_intro client;
  Q.call #Core.request #bool #Core.response (Core.Generate DH.group_id) (server_generation d) 15

let security p parse dh canonical_limit d on_win preprocess entry sodh xtr xpd hash endpoint_hash early output_cost =
  bounded d;
  TLS.Security.bound p parse dh 0 canonical_limit 16 (program d) on_win
    preprocess entry sodh xtr xpd hash endpoint_hash early output_cost
