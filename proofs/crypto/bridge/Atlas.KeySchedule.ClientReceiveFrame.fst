module Atlas.KeySchedule.ClientReceiveFrame

module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Client.HandshakeTrace
module Flight = Atlas.KeySchedule.ClientFlight
module Finished = Atlas.KeySchedule.ClientFinished
module Stream = Atlas.KeySchedule.ClientFlightStream
module Prefix = Atlas.KeySchedule.ClientInstallationPrefix
module Local = Atlas.KeySchedule.ClientAuthenticationLocal

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let installed origin =
  Prefix.completed_keys origin;
  Prefix.phase_control origin 2;
  Finished.installed_frame origin;
  Stream.installed_read origin;
  reveal_opaque (`%Prefix.state) Prefix.state

let step alg traffic step =
  (match step.HT.action with
   | HT.Local _ _ _ ->
     Finished.receiving_local step;
     Local.complete step
   | _ -> ());
  assert (Finished.receiving_step step);
  Finished.receiving_step_frame step;
  Flight.step_empty step;
  Stream.step_read alg traffic step;
  HT.step_sent_complete step

let projection alg traffic st =
  match st.CS.cs_model.CS.model_control with
  | CS.ControlHandshaking CS.HsServerHelloReceived
  | CS.ControlHandshaking CS.HsEncryptedExtensionsReceived
  | CS.ControlHandshaking CS.HsCertificateReceived
  | CS.ControlHandshaking CS.HsCertificateValidated
  | CS.ControlHandshaking CS.HsCertificateVerifyReceived
  | CS.ControlHandshaking CS.HsCertificateVerifyVerified -> ()
  | _ -> false_elim ()

let rec prefix alg traffic before after middle history final_history steps =
  match steps with
  | [] -> ()
  | first::rest ->
    if Finished.receiving_control before then (
      assert (Finished.receiving_step first);
      Finished.receiving_step_frame first;
      step alg traffic first;
      assert (Finished.receiving_prefix_receipt first.after after history final_history rest middle);
      prefix alg traffic first.after after middle history final_history rest
    ) else Finished.receiving_prefix_stops before after middle history final_history steps
