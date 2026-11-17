module Atlas.KeySchedule.ClientFlightStream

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

let step_read (alg:C.aead_alg) (traffic:C.secret) (step:HT.step)
  : Lemma
      (requires HT.valid step /\ F.receiving_step step /\ Flight.whole_network step /\
        F.completion_frame step.before /\ CS.protected_handshake_buffer_empty step.before.cs_model /\
        read_alignment alg traffic step.before)
      (ensures read_alignment alg traffic step.after)
  =
  match step.action with
  | HT.Local result _ _ ->
    if result.ready_local_processed then F.authentication_frame step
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
