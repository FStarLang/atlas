module Atlas.KeySchedule.ClientReceiveController

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module Receive = Atlas.KeySchedule.ClientReceive
module Input = Atlas.KeySchedule.ClientInput
module Auth = Atlas.KeySchedule.ClientAuthenticationInput
module Local = Atlas.KeySchedule.ClientAuthenticationLocal
module Certificate = Atlas.KeySchedule.ClientCertificate
module Signature = Atlas.KeySchedule.ClientSignature
module Finished = Atlas.KeySchedule.Finished
module Read = Atlas.KeySchedule.ReadReplay
module Transport = Atlas.KeySchedule.ClientReceiveTransport
module L = FStar.List.Tot

type state = {
  public: Receive.state;
  authentication: Auth.state;
  received: TLS.Types.bytes;
  pending: TLS.Types.bytes;
  read_index: nat
}

let position (control:CS.connection_control_state) : option (n:nat{n < 4}) =
  match control with
  | CS.ControlHandshaking CS.HsServerHelloReceived -> Some 0
  | CS.ControlHandshaking CS.HsEncryptedExtensionsReceived -> Some 1
  | CS.ControlHandshaking CS.HsCertificateReceived
  | CS.ControlHandshaking CS.HsCertificateValidated -> Some 2
  | CS.ControlHandshaking CS.HsCertificateVerifyReceived
  | CS.ControlHandshaking CS.HsCertificateVerifyVerified -> Some 3
  | _ -> None

let flight_received (before:state) : bool =
  before.public.metadata.control = CS.ControlHandshaking CS.HsServerFinishedVerified

let failed (before:state) : bool = CS.ControlFailed? before.public.metadata.control

let supported_control (control:CS.connection_control_state) : prop =
  Some? (position control) \/ control == CS.ControlHandshaking CS.HsServerFinishedVerified \/
  CS.ControlFailed? control

let supported (before:state) : prop = supported_control before.public.metadata.control

let local_state (before:state) (result:Local.result) : state =
  {before with public=result.public; authentication=result.authentication}

type round_status = | Proceed | Rejected | InputExhausted | OutsideProfile
type round_result = { next: state; outcome: round_status }

let receive_state (decode:Receive.decoder) (finished:Finished.builder) (build:Auth.builder)
  (before:state) (traffic:TLS.Secrets.secret) (result:Receive.result) : state =
  {public=result.final_state;
   authentication=(if None? result.receive.Input.response then before.authentication
     else Auth.advance decode finished build before.public before.authentication traffic
       result.receive.Input.input.Read.pending);
   received=result.receive.Input.input.Read.received;
   pending=Transport.pending result;
   read_index=before.read_index + L.length result.receive.Input.input.Read.chunks}

let round (fuel:pos) (hostname:B.bytes)
  (certificate:Certificate.verifier) (signature:Signature.verifier)
  (more:Read.classifier) (read:Read.reader) (decoders:Receive.decoder_family)
  (finished:Finished.builder) (build:Auth.builder) (traffic:TLS.Secrets.secret)
  (before:state) : round_result =
  let local = Local.run hostname certificate signature before.public before.authentication in
  if local.selected then
    {next=local_state before local; outcome=(if local.continuing then Proceed else Rejected)}
  else
    match position before.public.metadata.control with
    | None -> {next=before; outcome=OutsideProfile}
    | Some sequence ->
      let result = Receive.run fuel more read before.read_index (decoders sequence) finished
        before.public traffic before.received before.pending in
      {next=receive_state (decoders sequence) finished build before traffic result;
       outcome=(match result.receive.Input.response with
         | None -> InputExhausted
         | Some (CT.StepOk,_) -> Proceed
         | _ -> Rejected)}

type stop = | FlightReceived | AuthenticationOrInputRejected | Exhausted | UnsupportedControl
type result = { final_state:state; remaining:nat; stopped:stop }

let rec run (fuel:nat) (hostname:B.bytes)
  (certificate:Certificate.verifier) (signature:Signature.verifier)
  (more:Read.classifier) (read:Read.reader) (decoders:Receive.decoder_family)
  (finished:Finished.builder) (build:Auth.builder) (traffic:TLS.Secrets.secret)
  (before:state) : Tot result (decreases fuel) =
  if flight_received before then {final_state=before; remaining=fuel; stopped=FlightReceived}
  else if failed before then {final_state=before; remaining=fuel; stopped=AuthenticationOrInputRejected}
  else if fuel = 0 then {final_state=before; remaining=0; stopped=Exhausted}
  else
    let result = round fuel hostname certificate signature more read decoders finished build traffic before in
    match result.outcome with
    | Proceed ->
      run (fuel-1) hostname certificate signature more read decoders finished build traffic result.next
    | Rejected ->
      {final_state=result.next; remaining=fuel-1; stopped=AuthenticationOrInputRejected}
    | InputExhausted -> {final_state=result.next; remaining=fuel-1; stopped=Exhausted}
    | OutsideProfile -> {final_state=result.next; remaining=fuel-1; stopped=UnsupportedControl}

val round_consistent (fuel:pos) (hostname:B.bytes)
  (certificate:Certificate.verifier) (signature:Signature.verifier)
  (more:Read.classifier) (read:Read.reader) (decoders:Receive.decoder_family)
  (finished:Finished.builder) (build:Auth.builder) (traffic:TLS.Secrets.secret) (before:state)
  : Lemma
      (requires Auth.certificate_consistent before.authentication)
      (ensures Auth.certificate_consistent
        (round fuel hostname certificate signature more read decoders finished build traffic before).next.authentication)

val round_supported (fuel:pos) (hostname:B.bytes)
  (certificate:Certificate.verifier) (signature:Signature.verifier)
  (more:Read.classifier) (read:Read.reader) (decoders:Receive.decoder_family)
  (finished:Finished.builder) (build:Auth.builder) (traffic:TLS.Secrets.secret) (before:state)
  : Lemma
      (requires Some? (position before.public.metadata.control))
      (ensures (
        let result = round fuel hostname certificate signature more read decoders finished build traffic before in
        supported result.next /\ result.outcome <> OutsideProfile))

val round_progress (fuel:pos) (hostname:B.bytes)
  (certificate:Certificate.verifier) (signature:Signature.verifier)
  (more:Read.classifier) (read:Read.reader) (decoders:Receive.decoder_family)
  (finished:Finished.builder) (build:Auth.builder) (traffic:TLS.Secrets.secret) (before:state)
  : Lemma
      (requires not (failed before) /\
        (round fuel hostname certificate signature more read decoders finished build traffic before).outcome == Proceed)
      (ensures not (failed
        (round fuel hostname certificate signature more read decoders finished build traffic before).next))

val round_continued (fuel:pos) (hostname:B.bytes)
  (certificate:Certificate.verifier) (signature:Signature.verifier)
  (more:Read.classifier) (read:Read.reader) (decoders:Receive.decoder_family)
  (finished:Finished.builder) (build:Auth.builder) (traffic:TLS.Secrets.secret) (before:state)
  : Lemma
      (requires Some? (position before.public.metadata.control) /\
        (round fuel hostname certificate signature more read decoders finished build traffic before).outcome == Proceed)
      (ensures run fuel hostname certificate signature more read decoders finished build traffic before ==
        run (fuel-1) hostname certificate signature more read decoders finished build traffic
          (round fuel hostname certificate signature more read decoders finished build traffic before).next)

val round_stopped (fuel:pos) (hostname:B.bytes)
  (certificate:Certificate.verifier) (signature:Signature.verifier)
  (more:Read.classifier) (read:Read.reader) (decoders:Receive.decoder_family)
  (finished:Finished.builder) (build:Auth.builder) (traffic:TLS.Secrets.secret) (before:state)
  : Lemma
      (requires Some? (position before.public.metadata.control) /\
        (round fuel hostname certificate signature more read decoders finished build traffic before).outcome <> Proceed)
      (ensures (
        let result = round fuel hostname certificate signature more read decoders finished build traffic before in
        not (flight_received result.next) /\
        run fuel hostname certificate signature more read decoders finished build traffic before ==
          {final_state=result.next; remaining=fuel-1;
           stopped=(if result.outcome = InputExhausted then Exhausted else AuthenticationOrInputRejected)}))

val invariant (fuel:nat) (hostname:B.bytes)
  (certificate:Certificate.verifier) (signature:Signature.verifier)
  (more:Read.classifier) (read:Read.reader) (decoders:Receive.decoder_family)
  (finished:Finished.builder) (build:Auth.builder) (traffic:TLS.Secrets.secret) (before:state)
  : Lemma
      (requires Auth.certificate_consistent before.authentication)
      (ensures (
        let result = run fuel hostname certificate signature more read decoders finished build traffic before in
        result.remaining <= fuel /\
        Auth.certificate_consistent result.final_state.authentication /\
        (result.stopped == FlightReceived ==> flight_received result.final_state) /\
        (supported before ==> supported result.final_state /\ result.stopped <> UnsupportedControl)))
      (decreases fuel)
