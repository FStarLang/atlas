module Atlas.KeySchedule.ClientReceiveBounds

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Client.HandshakeTrace
module W = TLS13.Wire.Spec
module R = TLS13.Record.Spec
module Flight = Atlas.KeySchedule.ClientFlight
module Finished = Atlas.KeySchedule.ClientFinished
module Stream = Atlas.KeySchedule.ClientFlightStream
module Wire = Atlas.KeySchedule.ClientFlightWire
module Server = Atlas.KeySchedule.ServerFlight
module Transport = Atlas.KeySchedule.ClientFlightTransport
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module Seq = FStar.Seq
module History = Common.TCP.History

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let transcript flight st =
  Server.unsigned_length flight.Flight.certificate_chain;
  Server.length flight.certificate_chain flight.signature;
  match st.CS.cs_model.model_control with
  | CS.ControlHandshaking CS.HsServerHelloReceived
  | CS.ControlHandshaking CS.HsEncryptedExtensionsReceived
  | CS.ControlHandshaking CS.HsCertificateReceived
  | CS.ControlHandshaking CS.HsCertificateValidated
  | CS.ControlHandshaking CS.HsCertificateVerifyReceived
  | CS.ControlHandshaking CS.HsCertificateVerifyVerified -> ()
  | _ -> false_elim ()

let rec suffix flight alg traffic count =
  if count = 4 then ()
  else (
    let msg = Stream.message_at flight count in
    Wire.message_bound flight msg;
    Wire.protected_packet R.Handshake alg count traffic (W.serialize_handshake msg);
    suffix flight alg traffic (count+1);
    Seq.lemma_len_append (Stream.packet flight alg traffic count) (Stream.wire_suffix flight alg traffic (count+1))
  )

private let bounded_prefix (bytes source:B.bytes)
  : Lemma
      (requires History.bytes_exact_prefix bytes source /\ B.length source <= input_limit)
      (ensures B.length bytes <= input_limit)
  = ()

let network flight alg traffic initial step =
  transcript flight step.HT.before;
  Stream.network_aligned flight alg traffic initial step;
  Flight.flight_scope flight [step];
  assert (Flight.whole_network step);
  let count = match Stream.position step.before with | Some n -> n | None -> false_elim () in
  Stream.wire_split flight alg traffic count;
  Seq.append_assoc initial (Stream.wire_prefix flight alg traffic count) (Stream.wire_suffix flight alg traffic count);
  Transport.input_prefix step (Stream.wire_suffix flight alg traffic count);
  suffix flight alg traffic count;
  match step.action with
  | HT.Network _ _ _ _ execution ->
    (match execution.BN.completed_drive_outcome with
     | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
       assert (History.bytes_exact_prefix (BN.result_input input) (Stream.wire_suffix flight alg traffic count));
       bounded_prefix (BN.result_input input) (Stream.wire_suffix flight alg traffic count);
       assert (Flight.whole_input step.before (BN.result_input input))
     | BS.DriveExhausted -> ()
     | _ -> false_elim ())
  | _ -> false_elim ()

let rec journal flight alg traffic initial before after history final_history steps
  key_limit signature_input_limit signature_limit =
  match steps with
  | [] -> ()
  | first::rest ->
    if Finished.receiving_control before then (
      (match first.HT.action with
       | HT.Network _ _ _ _ _ -> network flight alg traffic initial first
       | _ -> ());
      Stream.step_state flight alg traffic initial first;
      journal flight alg traffic initial first.after after history final_history rest
        key_limit signature_input_limit signature_limit
    )
