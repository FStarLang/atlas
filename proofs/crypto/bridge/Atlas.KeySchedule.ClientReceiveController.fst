module Atlas.KeySchedule.ClientReceiveController

module Auth = Atlas.KeySchedule.ClientAuthenticationInput
module Local = Atlas.KeySchedule.ClientAuthenticationLocal
module Receive = Atlas.KeySchedule.ClientReceive
module Input = Atlas.KeySchedule.ClientInput
module Read = Atlas.KeySchedule.ReadReplay
module CS = TLS13.Spec.StateMachine
module M = TLS13.Messages
module B = TLS13.Bytes
module Certificate = Atlas.KeySchedule.ClientCertificate
module Signature = Atlas.KeySchedule.ClientSignature
module Finished = Atlas.KeySchedule.Finished
module CT = TLS13.Impl.Client.Types

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let round_consistent fuel hostname certificate signature more read decoders finished build traffic before =
  let local = Local.run hostname certificate signature before.public before.authentication in
  if local.Local.selected then
    Local.consistent hostname certificate signature before.public before.authentication
  else
    match position before.public.Receive.metadata.Input.control with
    | None -> ()
    | Some sequence ->
      let result = Receive.run fuel more read before.read_index (decoders sequence) finished
        before.public traffic before.received before.pending in
      Auth.consistent_advance (decoders sequence) finished build before.public before.authentication traffic
        result.receive.Input.input.Read.pending

private let local_supported (hostname:B.bytes) (certificate:Certificate.verifier)
  (signature:Signature.verifier) (public:Receive.state) (auth:Auth.state)
  : Lemma
      (requires supported_control public.metadata.control)
      (ensures supported_control (Local.run hostname certificate signature public auth).public.metadata.control)
  =
  if Local.certificate_ready public.metadata then ()
  else if Signature.ready public.metadata auth.signature_verified then ()

private let accepted_supported (public:Receive.state) (msg:M.handshake_msg) (wire:TLS.Types.bytes)
  : Lemma
      (requires supported_control public.metadata.control)
      (ensures supported_control (Receive.accepted public msg wire).metadata.control)
  =
  match msg with
  | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ | M.Finished _ -> ()
  | _ -> ()

private let advance_supported (decode:Receive.decoder) (finished:Finished.builder)
  (public:Receive.state) (traffic:TLS.Secrets.secret) (input:TLS.Types.bytes)
  : Lemma
      (requires supported_control public.metadata.control)
      (ensures supported_control (Receive.advance decode finished public traffic input).metadata.control)
  =
  match decode input traffic with
  | None -> ()
  | Some (_,_,msg,wire) -> accepted_supported public msg wire

let round_supported fuel hostname certificate signature more read decoders finished build traffic before =
  let local = Local.run hostname certificate signature before.public before.authentication in
  if local.Local.selected then
    local_supported hostname certificate signature before.public before.authentication
  else
    match position before.public.Receive.metadata.Input.control with
    | None -> false_elim ()
    | Some sequence ->
      let result = Receive.run fuel more read before.read_index (decoders sequence) finished
        before.public traffic before.received before.pending in
      advance_supported (decoders sequence) finished before.public traffic result.receive.Input.input.Read.pending

private let accepted_progress (public:Receive.state) (msg:M.handshake_msg) (wire:TLS.Types.bytes)
  : Lemma
      (requires not (CS.ControlFailed? public.metadata.control))
      (ensures not (CS.ControlFailed? (Receive.accepted public msg wire).metadata.control))
  =
  match msg with
  | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ | M.Finished _ -> ()
  | _ -> ()

private let advance_progress (decode:Receive.decoder) (finished:Finished.builder)
  (public:Receive.state) (traffic:TLS.Secrets.secret) (input:TLS.Types.bytes)
  : Lemma
      (requires not (CS.ControlFailed? public.metadata.control) /\
        fst (Input.dispatch (Receive.messages decode) finished public.metadata public.sequence
          public.transcript traffic input) == CT.StepOk)
      (ensures not (CS.ControlFailed? (Receive.advance decode finished public traffic input).metadata.control))
  =
  match decode input traffic with
  | None -> false_elim ()
  | Some (_,_,msg,wire) -> accepted_progress public msg wire

let round_progress fuel hostname certificate signature more read decoders finished build traffic before =
  let local = Local.run hostname certificate signature before.public before.authentication in
  if local.Local.selected then ()
  else
    match position before.public.Receive.metadata.Input.control with
    | None -> false_elim ()
    | Some sequence ->
      let result = Receive.run fuel more read before.read_index (decoders sequence) finished
        before.public traffic before.received before.pending in
      advance_progress (decoders sequence) finished before.public traffic result.receive.Input.input.Read.pending

let round_continued fuel hostname certificate signature more read decoders finished build traffic before = ()

private let advance_rejected (decode:Receive.decoder) (finished:Finished.builder)
  (public:Receive.state) (traffic:TLS.Secrets.secret) (input:TLS.Types.bytes)
  : Lemma
      (requires fst (Input.dispatch (Receive.messages decode) finished public.metadata public.sequence
          public.transcript traffic input) <> CT.StepOk)
      (ensures CS.ControlFailed? (Receive.advance decode finished public traffic input).metadata.control)
  = match decode input traffic with | None -> () | Some _ -> ()

let round_stopped fuel hostname certificate signature more read decoders finished build traffic before =
  round_supported fuel hostname certificate signature more read decoders finished build traffic before;
  let local = Local.run hostname certificate signature before.public before.authentication in
  if local.Local.selected then ()
  else
    match position before.public.Receive.metadata.Input.control with
    | None -> false_elim ()
    | Some sequence ->
      let result = Receive.run fuel more read before.read_index (decoders sequence) finished
        before.public traffic before.received before.pending in
      match result.receive.Input.response with
      | None -> ()
      | Some (CT.StepOk,_) -> false_elim ()
      | Some _ ->
        advance_rejected (decoders sequence) finished before.public traffic result.receive.Input.input.Read.pending

let rec invariant fuel hostname certificate signature more read decoders finished build traffic before =
  if flight_received before || failed before || fuel = 0 then ()
  else (
    round_consistent fuel hostname certificate signature more read decoders finished build traffic before;
    (if supported before then
      round_supported fuel hostname certificate signature more read decoders finished build traffic before);
    let result = round fuel hostname certificate signature more read decoders finished build traffic before in
    match result.outcome with
    | Proceed ->
      invariant (fuel-1) hostname certificate signature more read decoders finished build traffic result.next
    | _ -> ()
  )
