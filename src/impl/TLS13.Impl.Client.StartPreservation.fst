module TLS13.Impl.Client.StartPreservation

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module CT = TLS13.Impl.Client.Types
module D = TLS13.Impl.Client.Drain
module ID = FStar.IndefiniteDescription
module M = TLS13.Messages
module SZ = FStar.SizeT

#set-options "--z3rlimit 10 --fuel 3 --ifuel 1"

let model_step (before after:CS.connection_model) (event:CS.conn_event)
  : Lemma
      (requires CS.step_model before event == Some after /\
        (match event with
         | CS.ConnLocalEvent (CS.LocalStartHandshake _) -> False
         | _ -> True))
      (ensures after.model_handshake.hs_start == before.model_handshake.hs_start)
=
  match event with
  | CS.ConnLocalEvent local ->
    (match local with
     | CS.LocalStartHandshake _ -> assert False
     | _ -> ())
  | CS.ConnNetworkEvent msg ->
    (match msg.CL.message_value with
     | M.TlsHandshake _ -> ()
     | _ -> ())
  | CS.ConnProtectedHandshake _ -> ()

let response (before after:CS.connection_state) (resp:CT.client_response)
  (event:CS.conn_event) (sent received network_out app_out:B.bytes)
  : Lemma
      (requires CT.legal_response_for_event
        before after resp event sent received network_out app_out /\
        (match event with
         | CS.ConnLocalEvent (CS.LocalStartHandshake _) -> False
         | _ -> True))
      (ensures same_start before after)
=
  model_step before.cs_model after.cs_model event

let failed (before after:CS.connection_state) (resp:CT.client_response)
  (network_out app_out:B.bytes)
  : Lemma
      (requires
        CT.unexpected_message_response before after resp network_out app_out \/
        CT.bad_finished_response before after resp network_out app_out \/
        CT.decode_error_response before after resp network_out app_out)
      (ensures same_start before after)
=
  if CT.unexpected_message_response before after resp network_out app_out then
    response before after resp
      (CS.ConnLocalEvent (CS.LocalFail CT.tls_unexpected_message_error))
      B.empty B.empty network_out app_out
  else if CT.bad_finished_response before after resp network_out app_out then
    response before after resp
      (CS.ConnLocalEvent (CS.LocalFail CT.tls_bad_finished_error))
      B.empty B.empty network_out app_out
  else
    response before after resp
      (CS.ConnLocalEvent (CS.LocalFail CT.tls_decode_error))
      B.empty B.empty network_out app_out

let local (before after:CS.connection_state) (resp:CT.client_response)
  (kind:CT.local_event_kind) (payload network_out app_out:B.bytes)
  : Lemma
      (requires kind <> CT.LocalStartHandshake /\
        CT.local_event_end_to_end_correct before after resp kind payload network_out app_out)
      (ensures same_start before after)
=
  if CT.unexpected_message_response before after resp network_out app_out \/
     CT.bad_finished_response before after resp network_out app_out then
    failed before after resp network_out app_out
  else
    let event = ID.indefinite_description_ghost CS.conn_event
      (fun event -> exists sent received.
        CT.legal_local_response before after resp kind payload
          event sent received network_out app_out) in
    let sent = ID.indefinite_description_ghost B.bytes
      (fun sent -> exists received.
        CT.legal_local_response before after resp kind payload
          event sent received network_out app_out) in
    let received = ID.indefinite_description_ghost B.bytes
      (fun received ->
        CT.legal_local_response before after resp kind payload
          event sent received network_out app_out) in
    assert (CT.local_event_kind_matches before kind payload event);
    response before after resp event sent received network_out app_out

let rec chain (fuel:nat) (before after:CS.connection_state)
  : Lemma
      (requires D.drain_chain fuel before after)
      (ensures same_start before after)
      (decreases fuel)
=
  if fuel = 0 || before == after then ()
  else
    let middle = ID.indefinite_description_ghost CS.connection_state
      (fun middle -> D.drain_step before middle /\ D.drain_chain (fuel - 1) middle after) in
    let (_, step) = D.drain_step_witness before middle in
    model_step before.cs_model middle.cs_model (CS.ConnProtectedHandshake step);
    chain (fuel - 1) middle after

let drained (before after:CS.connection_state)
  : Lemma
      (requires D.drained before after)
      (ensures same_start before after)
=
  let fuel = ID.indefinite_description_ghost nat
    (fun fuel -> D.drain_chain fuel before after) in
  chain fuel before after

let direct_network (before after:CS.connection_state) (resp:CT.client_buffer_response)
  (input old_network_out network_out old_app_out app_out:B.bytes)
  : Lemma
      (requires CT.network_bytes_end_to_end_correct
        before after resp input old_network_out network_out old_app_out app_out)
      (ensures same_start before after)
=
  if CT.response_stuttered before after resp.response
      old_network_out network_out old_app_out app_out then ()
  else if resp.response.status = CT.DecodeError then
    failed before after resp.response network_out app_out
  else if resp.consumed_len = 0sz then (
    if resp.response.status = CT.IllegalTransition then
      failed before after resp.response network_out app_out
    else
      CT.lemma_raw_record_parse_success_nonempty
        (CT.network_consumed_prefix input resp.consumed_len))
  else
    let msg = ID.indefinite_description_ghost M.tls_message
      (fun msg -> CT.decoded_message_event_projection
        before after resp.response msg
        (CT.network_consumed_prefix input resp.consumed_len) network_out app_out) in
    if CT.unexpected_message_response before after resp.response network_out app_out then
      failed before after resp.response network_out app_out
    else
      response before after resp.response
        (CS.ConnNetworkEvent { CL.message_direction = CL.Received; CL.message_value = msg })
        B.empty (CT.network_consumed_prefix input resp.consumed_len) network_out app_out

let coalesced (before after:CS.connection_state) (resp:CT.client_buffer_response)
  (input old_network_out network_out old_app_out app_out:B.bytes)
  : Lemma
      (requires CT.coalesced_network_bytes_end_to_end_correct
        before after resp input old_network_out network_out old_app_out app_out)
      (ensures same_start before after)
=
  if CT.network_bytes_end_to_end_correct
      before after resp input old_network_out network_out old_app_out app_out then
    direct_network before after resp input old_network_out network_out old_app_out app_out
  else
    let step = ID.indefinite_description_ghost CS.protected_handshake_step
      (fun step -> CT.protected_handshake_step_correct
        before after resp.response step
        (CT.network_consumed_prefix input resp.consumed_len) network_out app_out) in
    model_step before.cs_model after.cs_model (CS.ConnProtectedHandshake step)

let network (before after:CS.connection_state) (resp:CT.client_buffer_response)
  (input old_network_out network_out old_app_out app_out:B.bytes)
  : Lemma
      (requires D.drained_network_bytes_end_to_end_correct
        before after resp input old_network_out network_out old_app_out app_out)
      (ensures same_start before after)
=
  let middle = D.drained_network_middle before after resp input
    old_network_out network_out old_app_out app_out in
  coalesced before middle resp input old_network_out network_out old_app_out app_out;
  drained middle after
