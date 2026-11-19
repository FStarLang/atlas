module Atlas.KeySchedule.ClientFlightStream

module L = FStar.List.Tot

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module Client = TLS13.Impl.Client
module HH = TLS13.Impl.Handle.Handshake
module HT = TLS13.Impl.Client.HandshakeTrace
module DR = TLS13.Impl.Client.DrainReplay
module DW = TLS13.Impl.Parser.DecoderWF
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module M = TLS13.Messages
module T = TLS13.Types
module W = TLS13.Wire.Spec
module R = TLS13.Record.Spec
module RT = TLS13.Crypto.RandomTrace
module F = Atlas.KeySchedule.ClientFinished
module Flight = Atlas.KeySchedule.ClientFlight
module Prefix = Atlas.KeySchedule.ClientInstallationPrefix
module Records = Atlas.KeySchedule.Records
module Wire = Atlas.KeySchedule.ClientFlightWire
module Transport = Atlas.KeySchedule.ClientFlightTransport
module SF = Atlas.KeySchedule.ServerFlight
module Send = TLS13.Impl.Server.Send
module History = Common.TCP.History
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module DS = TLS13.Impl.Client.Driver.State
module Seq = FStar.Seq
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type phase = n:nat{n < 4}

let position (st:CS.connection_state) : option phase =
  match st.cs_model.model_control with
  | CS.ControlHandshaking CS.HsServerHelloReceived -> Some 0
  | CS.ControlHandshaking CS.HsEncryptedExtensionsReceived -> Some 1
  | CS.ControlHandshaking CS.HsCertificateReceived
  | CS.ControlHandshaking CS.HsCertificateValidated -> Some 2
  | CS.ControlHandshaking CS.HsCertificateVerifyReceived
  | CS.ControlHandshaking CS.HsCertificateVerifyVerified -> Some 3
  | _ -> None

let read_alignment (alg:C.aead_alg) (traffic:C.secret) (st:CS.connection_state) : GTot prop =
  match position st with
  | Some n -> st.cs_model.model_record.record_read == Records.traffic_state R.Handshake alg n traffic
  | None -> True

let installed_read (origin:CS.connection_state{Prefix.pending origin})
  : Lemma
      (read_alignment (CS.negotiated_aead_alg origin.cs_model.model_handshake)
        (Prefix.handshake_install origin CS.TrafficRead).install_material.traffic_secret (Prefix.state origin 2))
  =
  Prefix.completed_keys origin;
  Prefix.phase_control origin 2

let protected_read (alg:C.aead_alg) (traffic:C.secret) (before after:CS.connection_state)
  (response:CT.client_response) (msg:M.handshake_msg) (consumed:nat) (raw:B.bytes)
  : Lemma
      (requires read_alignment alg traffic before /\
        HH.protected_receive_result before after response msg consumed raw /\
        (M.EncryptedExtensions? msg \/ M.Certificate? msg \/ M.CertificateVerify? msg \/ M.Finished? msg))
      (ensures read_alignment alg traffic after)
  =
  match msg with
  | M.EncryptedExtensions _ -> ()
  | M.Certificate _ -> ()
  | M.CertificateVerify _ -> ()
  | M.Finished _ -> ()
  | _ -> false_elim ()

let direct_read (alg:C.aead_alg) (traffic:C.secret) (before after:CS.connection_state)
  (response:CT.client_buffer_response) (input:B.bytes)
  : Lemma
      (requires read_alignment alg traffic before /\ Flight.whole_input before input /\
        Client.direct_execution before after response input)
      (ensures read_alignment alg traffic after)
  =
  match DW.buffered_plaintext before.cs_model.model_record.record_read input with
  | None -> ()
  | Some (count, _, pt) ->
    (match W.parse_tls_message T.Handshake pt.M.fragment with
     | Some (M.TlsHandshake msg) ->
       protected_read alg traffic before after response.response msg
         (B.length pt.M.fragment) (Seq.slice input 0 count)
     | _ -> false_elim ())

let network_read (alg:C.aead_alg) (traffic:C.secret) (before after:CS.connection_state)
  (response:CT.client_buffer_response) (input old_network network old_app app:B.bytes)
  : Lemma
      (requires read_alignment alg traffic before /\ Flight.whole_input before input /\
        CS.protected_handshake_buffer_empty before.cs_model /\
        DR.network before after response input old_network network old_app app)
      (ensures read_alignment alg traffic after)
  =
  let middle = ID.indefinite_description_ghost CS.connection_state
    (fun middle -> Client.coalesced_execution before middle response input old_network network old_app app /\
      DR.completed middle after) in
  (match DW.buffered_plaintext before.cs_model.model_record.record_read input with
   | None -> ()
   | Some _ -> ());
  assert (Client.direct_execution before middle response input);
  direct_read alg traffic before middle response input;
  Flight.direct_empty before middle response input;
  Flight.empty_drain middle after

private let authentication_read (alg:C.aead_alg) (traffic:C.secret)
  (before after:CS.connection_state) (kind:CT.local_event_kind)
  : Lemma
      (requires read_alignment alg traffic before /\
        after.cs_model.model_record.record_read == before.cs_model.model_record.record_read /\
        F.authentication_control before after kind)
      (ensures read_alignment alg traffic after)
  =
  match kind with
  | CT.LocalValidateCertificate -> ()
  | CT.LocalVerifyCertificateSignature -> ()
  | _ -> false_elim ()

let step_read (alg:C.aead_alg) (traffic:C.secret) (step:HT.step)
  : Lemma
      (requires HT.valid step /\ F.receiving_step step /\ Flight.whole_network step /\
        F.completion_frame step.before /\ CS.protected_handshake_buffer_empty step.before.cs_model /\
        read_alignment alg traffic step.before)
      (ensures read_alignment alg traffic step.after)
  =
  match step.action with
  | HT.Local result _ _ ->
    if result.ready_local_processed then (
      F.authentication_frame step;
      if result.ready_local_resp.status = CT.StepOk then
        authentication_read alg traffic step.before step.after result.ready_local_action.next_local_kind
    )
  | HT.Drained -> Flight.empty_drain step.before step.after
  | HT.Network old_network network old_app app result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
       network_read alg traffic step.before step.after input.buffered_network_read.network_read_buffer_resp
         (BN.result_input input) old_network network old_app app
     | BS.DriveExhausted -> ()
     | _ -> false_elim ())

let rec prefix_read (alg:C.aead_alg) (traffic:C.secret) (before after middle:CS.connection_state)
  (history final_history:RT.trace) (steps:list HT.step)
  : Lemma
      (requires F.completion_frame before /\ CS.protected_handshake_buffer_empty before.cs_model /\
        read_alignment alg traffic before /\ Flight.whole_networks steps /\
        HT.follows before after history final_history steps /\
        F.receiving_prefix_receipt before after history final_history steps middle)
      (ensures read_alignment alg traffic middle)
      (decreases steps)
  =
  match steps with
  | [] -> ()
  | first::rest ->
    if F.receiving_control before then (
      assert (F.receiving_step first);
      F.receiving_step_frame first;
      Flight.step_empty first;
      step_read alg traffic first;
      assert (F.receiving_prefix_receipt first.after after history final_history rest middle);
      prefix_read alg traffic first.after after middle history final_history rest
    ) else F.receiving_prefix_stops before after middle history final_history steps

let message_at (flight:Flight.server_flight) (n:phase)
  : GTot (msg:M.handshake_msg{Flight.message flight msg}) =
  if n = 0 then M.EncryptedExtensions []
  else if n = 1 then M.Certificate (Send.mk_cert_witness flight.certificate_chain)
  else if n = 2 then M.CertificateVerify (SF.certificate_verify flight.signature)
  else M.Finished flight.finished

let packet (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret) (n:phase) : GTot B.bytes =
  Records.packet alg n traffic (W.serialize_handshake (message_at flight n))

let rec wire_prefix (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret)
  (count:nat{count <= 4}) : GTot B.bytes (decreases count) =
  if count = 0 then B.empty
  else B.append (wire_prefix flight alg traffic (count-1)) (packet flight alg traffic (count-1))

let rec wire_suffix (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret)
  (count:nat{count <= 4}) : GTot B.bytes (decreases (4-count)) =
  if count = 4 then B.empty
  else B.append (packet flight alg traffic count) (wire_suffix flight alg traffic (count+1))

private let append_empty (bytes:B.bytes) : Lemma (B.append bytes B.empty == bytes) =
  Seq.lemma_eq_intro (B.append bytes B.empty) bytes;
  Seq.lemma_eq_elim (B.append bytes B.empty) bytes

let rec wire_split (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret) (count:nat{count <= 4})
  : Lemma
      (wire_prefix flight alg traffic 4 ==
        B.append (wire_prefix flight alg traffic count) (wire_suffix flight alg traffic count))
      (decreases (4-count))
  =
  if count = 4 then (
    assert (wire_suffix flight alg traffic 4 == B.empty) by (FStar.Tactics.trefl ());
    append_empty (wire_prefix flight alg traffic 4)
  )
  else (
    wire_split flight alg traffic (count+1);
    Seq.append_assoc (wire_prefix flight alg traffic count) (packet flight alg traffic count)
      (wire_suffix flight alg traffic (count+1))
  )

let wire_alignment (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret)
  (initial:B.bytes) (st:CS.connection_state) : GTot prop =
  match position st with
  | Some n -> st.cs_wire_log.raw_received == B.append initial (wire_prefix flight alg traffic n)
  | None ->
    st.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified ==>
      st.cs_wire_log.raw_received == B.append initial (wire_prefix flight alg traffic 4)

let installed_wire (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret)
  (origin:CS.connection_state{Prefix.pending origin})
  : Lemma (wire_alignment flight alg traffic origin.cs_wire_log.raw_received (Prefix.state origin 2))
  =
  Prefix.state_frame origin 2;
  append_empty origin.cs_wire_log.raw_received

let protected_wire (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret) (initial:B.bytes)
  (before after:CS.connection_state) (response:CT.client_response) (n:phase) (consumed:nat)
  : Lemma
      (requires wire_alignment flight alg traffic initial before /\ position before == Some n /\
        HH.protected_receive_result before after response (message_at flight n) consumed (packet flight alg traffic n))
      (ensures wire_alignment flight alg traffic initial after)
  =
  Seq.append_assoc initial (wire_prefix flight alg traffic n) (packet flight alg traffic n);
  if n = 0 then () else if n = 1 then () else if n = 2 then () else ()

let delivered_wire (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret) (initial:B.bytes)
  (before after:CS.connection_state) (response:CT.client_buffer_response) (n:phase)
  (input old_network network old_app app:B.bytes)
  : Lemma
      (requires wire_alignment flight alg traffic initial before /\ position before == Some n /\
        CS.protected_handshake_buffer_empty before.cs_model /\
        DR.network before after response input old_network network old_app app /\
        B.length (packet flight alg traffic n) <= B.length input /\
        Seq.slice input 0 (B.length (packet flight alg traffic n)) == packet flight alg traffic n /\
        DW.buffered_plaintext before.cs_model.model_record.record_read input ==
          Some (B.length (packet flight alg traffic n), true,
            {M.content_type=T.Handshake; M.fragment=W.serialize_handshake (message_at flight n)}))
      (ensures wire_alignment flight alg traffic initial after)
  =
  Wire.message_roundtrip flight (message_at flight n);
  let middle = ID.indefinite_description_ghost CS.connection_state
    (fun middle -> Client.coalesced_execution before middle response input old_network network old_app app /\
      DR.completed middle after) in
  assert (Client.direct_execution before middle response input);
  protected_wire flight alg traffic initial before middle response.response n
    (B.length (W.serialize_handshake (message_at flight n)));
  Flight.direct_empty before middle response input;
  Flight.empty_drain middle after

let network_aligned (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret)
  (initial:B.bytes) (step:HT.step)
  : Lemma
      (requires HT.valid step /\ HT.Network? step.action /\ F.receiving_control step.before /\
        read_alignment alg traffic step.before /\ wire_alignment flight alg traffic initial step.before /\
        CS.protected_handshake_buffer_empty step.before.cs_model /\
        History.bytes_exact_prefix (Transport.received step) (B.append initial (wire_prefix flight alg traffic 4)))
      (ensures Flight.flight_network flight step /\ read_alignment alg traffic step.after /\
        wire_alignment flight alg traffic initial step.after)
  =
  let n = match position step.before with | Some n -> n | None -> false_elim () in
  wire_split flight alg traffic n;
  Seq.append_assoc initial (wire_prefix flight alg traffic n) (wire_suffix flight alg traffic n);
  Transport.input_prefix step (wire_suffix flight alg traffic n);
  match step.action with
  | HT.Network old_network network old_app app result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
       let bytes = BN.result_input input in
       let response = input.buffered_network_read.network_read_buffer_resp in
       Wire.complete_message_prefix flight (message_at flight n) R.Handshake alg n traffic
         bytes (wire_suffix flight alg traffic (n+1));
       Wire.message_roundtrip flight (message_at flight n);
       assert (Flight.input flight step.before bytes);
       network_read alg traffic step.before step.after response bytes old_network network old_app app;
       delivered_wire flight alg traffic initial step.before step.after response n bytes old_network network old_app app
     | BS.DriveExhausted -> ()
     | _ -> false_elim ())
  | _ -> false_elim ()

let causal_step (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret)
  (initial:B.bytes) (step:HT.step) : GTot prop =
  match step.action with
  | HT.Network _ _ _ _ _ ->
    History.bytes_exact_prefix (Transport.received step) (B.append initial (wire_prefix flight alg traffic 4))
  | _ -> True

let rec causal_reads (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret)
  (initial:B.bytes) (steps:list HT.step) : GTot prop =
  match steps with
  | [] -> True
  | step::rest ->
    (F.receiving_control step.before ==> causal_step flight alg traffic initial step) /\
    causal_reads flight alg traffic initial rest

let rec journal_causal (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret)
  (initial physical:B.bytes) (steps:list HT.step)
  : Lemma
      (requires HT.reads_from physical steps /\
        History.bytes_exact_prefix (HT.received physical steps)
          (B.append initial (wire_prefix flight alg traffic 4)))
      (ensures causal_reads flight alg traffic initial steps)
      (decreases steps)
  =
  match steps with
  | [] -> ()
  | first::rest ->
    let next = HT.step_received physical first.action in
    Transport.journal_extends next rest;
    Transport.prefix_transitive next (HT.received next rest)
      (B.append initial (wire_prefix flight alg traffic 4));
    (match first.action with | HT.Network _ _ _ _ _ -> () | _ -> ());
    journal_causal flight alg traffic initial next rest

let rec causal_suffix (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret)
  (initial:B.bytes) (count:nat) (steps:list HT.step)
  : Lemma
      (requires causal_reads flight alg traffic initial steps)
      (ensures causal_reads flight alg traffic initial (snd (L.splitAt count steps)))
      (decreases count)
  =
  if count = 0 then (
    assert (L.splitAt 0 steps == ([],steps)) by (FStar.Tactics.trefl ())
  ) else match steps with
  | [] -> ()
  | _::rest -> causal_suffix flight alg traffic initial (count-1) rest

let receiving_state (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret)
  (initial:B.bytes) (st:CS.connection_state) : GTot prop =
  F.completion_frame st /\ F.receiving_exit st /\
  Some? st.cs_model.model_handshake.hs_keys.ks_handshake_secret /\
  Some? st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic /\
  CS.protected_handshake_buffer_empty st.cs_model /\ Flight.transcript flight st /\
  read_alignment alg traffic st /\ wire_alignment flight alg traffic initial st

let installed_state (flight:Flight.server_flight) (origin:CS.connection_state{Prefix.pending origin})
  : Lemma
      (requires origin.cs_model.model_handshake.hs_client_finished == None /\
        CS.protected_handshake_buffer_empty origin.cs_model /\
        origin.cs_model.model_handshake.hs_transcript == flight.hello)
      (ensures receiving_state flight (CS.negotiated_aead_alg origin.cs_model.model_handshake)
        (Prefix.handshake_install origin CS.TrafficRead).install_material.traffic_secret
        origin.cs_wire_log.raw_received (Prefix.state origin 2))
  =
  F.installed_frame origin;
  Prefix.completed_keys origin;
  Prefix.state_frame origin 2;
  installed_read origin;
  installed_wire flight (CS.negotiated_aead_alg origin.cs_model.model_handshake)
    (Prefix.handshake_install origin CS.TrafficRead).install_material.traffic_secret origin;
  reveal_opaque (`%Prefix.state) Prefix.state

let step_state (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret)
  (initial:B.bytes) (step:HT.step)
  : Lemma
      (requires HT.valid step /\ receiving_state flight alg traffic initial step.before /\
        F.receiving_control step.before /\ causal_step flight alg traffic initial step)
      (ensures receiving_state flight alg traffic initial step.after /\ F.receiving_step step /\
        Flight.flight_network flight step /\ F.receiving_keys step.before step.after /\
        (F.finished_material step.before ==> F.finished_material step.after) /\
        step.after.cs_model.model_handshake.hs_keys.ks_client_application_traffic ==
          step.before.cs_model.model_handshake.hs_keys.ks_client_application_traffic /\
        step.final_history == step.history)
  =
  (match step.action with
   | HT.Local result _ _ ->
     F.receiving_local step;
     if result.ready_local_processed then F.authentication_frame step
   | HT.Drained -> Flight.empty_drain step.before step.after
   | HT.Network _ _ _ _ _ -> network_aligned flight alg traffic initial step);
  assert (F.receiving_step step);
  F.receiving_step_frame step;
  Flight.step_empty step;
  Flight.step_transcript flight step;
  step_read alg traffic step

let rec stream_prefix (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret)
  (initial:B.bytes) (before after:CS.connection_state) (history final_history:RT.trace) (steps:list HT.step)
  : Lemma
      (requires receiving_state flight alg traffic initial before /\
        causal_reads flight alg traffic initial steps /\ HT.follows before after history final_history steps)
      (ensures exists middle.
        F.receiving_prefix_receipt before after history final_history steps middle /\
        receiving_state flight alg traffic initial middle)
      (decreases steps)
  =
  let receipt middle =
    F.receiving_prefix_receipt before after history final_history steps middle /\
    receiving_state flight alg traffic initial middle in
  match steps with
  | [] -> FStar.Classical.exists_intro receipt before
  | first::rest ->
    if F.receiving_control before then (
      step_state flight alg traffic initial first;
      stream_prefix flight alg traffic initial first.after after history final_history rest;
      let middle = ID.indefinite_description_ghost CS.connection_state
        (fun middle -> F.receiving_prefix_receipt first.after after history final_history rest middle /\
          receiving_state flight alg traffic initial middle) in
      let front, remaining = F.receiving_split rest in
      assert (F.receiving_split steps == (first::front, remaining));
      assert (receipt middle);
      FStar.Classical.exists_intro receipt middle
    ) else FStar.Classical.exists_intro receipt before

let receive_workflow (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret) (initial:B.bytes)
  (before after:CS.connection_state) (history final_history:RT.trace) (steps:list HT.step)
  (fuel:nat) (last:DS.driver_workflow_status)
  : Lemma
      (requires receiving_state flight alg traffic initial before /\ F.receiving_control before /\
        before.cs_model.model_config.config_role == CS.ClientEndpoint /\
        before.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        causal_reads flight alg traffic initial steps /\ F.network_room steps /\
        HT.follows before after history final_history steps /\
        Workflow.replay_status fuel after steps == Some last)
      (ensures exists middle.
        Flight.completion_receipt flight before after history final_history steps fuel last middle /\
        read_alignment alg traffic middle /\ wire_alignment flight alg traffic initial middle)
  =
  stream_prefix flight alg traffic initial before after history final_history steps;
  let middle = ID.indefinite_description_ghost CS.connection_state
    (fun middle -> F.receiving_prefix_receipt before after history final_history steps middle /\
      receiving_state flight alg traffic initial middle) in
  if middle.cs_model.model_control = CS.ControlHandshaking CS.HsServerFinishedVerified then (
    Flight.finished_room flight middle;
    F.prefix_completion_entry before after middle history final_history steps;
    F.receiving_application_workflow before after middle history final_history steps fuel last
  );
  FStar.Classical.exists_intro
    (fun middle -> Flight.completion_receipt flight before after history final_history steps fuel last middle /\
      read_alignment alg traffic middle /\ wire_alignment flight alg traffic initial middle) middle
