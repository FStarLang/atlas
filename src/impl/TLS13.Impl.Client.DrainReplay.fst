module TLS13.Impl.Client.DrainReplay

module B = TLS13.Bytes
module C = TLS13.Impl.Client
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module ID = FStar.IndefiniteDescription
module M = TLS13.Messages

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let operation (before after:CS.connection_state) (result:option CT.client_response) : prop =
  C.pending_input_result before after result /\
  CT.pending_protected_handshake_result_correct before after result

let terminal (result:option CT.client_response) : prop =
  match result with
  | None -> True
  | Some response -> response.CT.status <> CT.StepOk

let accepted (before after:CS.connection_state) : prop =
  exists response.
    operation before after (Some response) /\ response.CT.status == CT.StepOk

let blocked (st:CS.connection_state) : prop =
  st.CS.cs_model.CS.model_control == CS.ControlHandshaking CS.HsCertificateReceived \/
  st.CS.cs_model.CS.model_control == CS.ControlHandshaking CS.HsCertificateVerifyReceived \/
  st.CS.cs_model.CS.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified

let blocked_not_ready (st:CS.connection_state)
  : Lemma (requires blocked st) (ensures ~(C.pending_dispatch_ready st))
=
  match C.pending_prefix st with
  | None -> ()
  | Some (msg, _) -> (match msg with
    | M.Certificate _ -> ()
    | M.CertificateVerify _ -> ()
    | M.Finished _ -> ()
    | _ -> ())

let step_blocks (before after:CS.connection_state) (response:CT.client_response)
  (msg:M.handshake_msg) (consumed:nat)
  : Lemma
      (requires C.protected_drain_ready before msg consumed /\
        CT.protected_handshake_step_correct before after response
          (C.pending_step before msg consumed) B.empty B.empty B.empty)
      (ensures blocked after)
=
  let step = C.pending_step before msg consumed in
  assert (CT.legal_delta before after (CS.ConnProtectedHandshake step) B.empty B.empty);
  assert (CS.step_protected_handshake before.CS.cs_model step == Some after.CS.cs_model);
  match msg with
  | M.Certificate _ -> ()
  | M.CertificateVerify _ -> ()
  | M.Finished _ -> ()
  | _ -> ()

let accepted_blocks (before after:CS.connection_state)
  : Lemma (requires accepted before after)
      (ensures ~(C.pending_dispatch_ready after))
=
  let response = ID.indefinite_description_ghost CT.client_response
    (fun response -> operation before after (Some response) /\
      response.CT.status == CT.StepOk) in
  match C.pending_prefix before with
  | None -> ()
  | Some (msg, consumed) ->
    step_blocks before after response msg consumed;
    blocked_not_ready after

let receipt (calls:nat) (before after:CS.connection_state)
  (quiet:bool) (result:option CT.client_response) : prop =
  ((calls == 1 /\ after == before) \/ (calls == 2 /\ accepted before after)) /\
  operation after after result /\ terminal result /\
  (quiet <==> None? result)

let completion (before after:CS.connection_state) (quiet:bool) : prop =
  exists calls result. receipt calls before after quiet result

let completed (before after:CS.connection_state) : prop =
  exists quiet. completion before after quiet

let network (before after:CS.connection_state) (response:CT.client_buffer_response)
  (input old_network output old_application application:B.bytes) : prop =
  exists middle.
    CT.coalesced_network_bytes_end_to_end_correct before middle response input
      old_network output old_application application /\
    C.coalesced_execution before middle response input
      old_network output old_application application /\
    completed middle after

let network_intro (before middle after:CS.connection_state)
  (response:CT.client_buffer_response)
  (input old_network output old_application application:B.bytes)
  : Lemma
      (requires CT.coalesced_network_bytes_end_to_end_correct before middle response input
          old_network output old_application application /\
        C.coalesced_execution before middle response input
          old_network output old_application application /\ completed middle after)
      (ensures network before after response input old_network output old_application application)
= ()

let active (budget:nat) (before current:CS.connection_state) (remaining:nat) : prop =
  (remaining == budget /\ current == before) \/
  (remaining + 1 == budget /\ accepted before current /\
    ~(C.pending_dispatch_ready current))

let loop_invariant (budget:nat) (before current:CS.connection_state)
  (remaining:nat) (quiet:bool) : prop =
  if remaining = 0 then completion before current quiet
  else active budget before current remaining /\ not quiet

let start (budget:nat{2 <= budget}) (before:CS.connection_state)
  : Lemma (ensures loop_invariant budget before before budget false)
= ()

let advance (budget:nat{2 <= budget}) (before current after:CS.connection_state)
  (remaining:nat{0 < remaining}) (quiet:bool) (response:CT.client_response)
  : Lemma
      (requires loop_invariant budget before current remaining quiet /\
        operation current after (Some response) /\ response.CT.status == CT.StepOk)
      (ensures loop_invariant budget before after (remaining-1) false)
=
  assert (C.pending_dispatch_ready current);
  assert (current == before /\ remaining == budget);
  assert (accepted before after);
  accepted_blocks before after

let finish (budget:nat{2 <= budget}) (before current after:CS.connection_state)
  (remaining:nat{0 < remaining}) (quiet:bool) (result:option CT.client_response)
  : Lemma
      (requires loop_invariant budget before current remaining quiet /\
        operation current after result /\ terminal result)
      (ensures loop_invariant budget before after 0 (None? result))
=
  assert (after == current);
  if remaining = budget
  then assert (receipt 1 before after (None? result) result)
  else assert (receipt 2 before after (None? result) result)
