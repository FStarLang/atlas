module Atlas.KeySchedule.ClientAuthenticationInput

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module Client = TLS13.Impl.Client
module M = TLS13.Messages
module Sem = TLS13.Wire.Semantics
module X = TLS13.X509.Spec
module H = TLS13.Handshake.Spec
module Tr = TLS13.Transcript
module E = Atlas.KeySchedule.Encoding
module Receive = Atlas.KeySchedule.ClientReceive
module Input = Atlas.KeySchedule.ClientInput
module Finished = Atlas.KeySchedule.Finished
module Flight = Atlas.KeySchedule.ClientFlight
module L = FStar.List.Tot
module Read = Atlas.KeySchedule.ReadReplay
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module SZ = FStar.SizeT
module Signature = Atlas.KeySchedule.ClientSignature
module Certificate = Atlas.KeySchedule.ClientCertificate
module Bounds = TLS13.Impl.ConnectionState.Bounds
module HT = TLS13.Impl.Client.HandshakeTrace
module T = TLS13.Types

type builder = TLS.Types.bytes -> Tot TLS.Types.bytes

let realizes (limit:nat) (build:builder) : prop =
  forall (transcript:TLS.Types.bytes). L.length transcript <= limit ==>
    build transcript ==
      E.from_bytes (H.certificate_verify_input (Tr.hash (E.to_bytes transcript)))

val concrete (limit:nat) : GTot (build:builder{realizes limit build})

let bytes_option (value:option B.bytes) : option TLS.Types.bytes =
  match value with | None -> None | Some bytes -> Some (E.from_bytes bytes)

type state = {
  certificate: option TLS13.Wire.Generated.Certificate.certificate;
  leaf: option TLS.Types.bytes;
  peer: option X.peer_identity;
  signature: option TLS13.Wire.Generated.CertificateVerify.certificateVerify;
  verify_input: option TLS.Types.bytes;
  signature_verified: bool
}

let project (st:CS.connection_state) : state =
  let hs = st.cs_model.model_handshake in
  {certificate=hs.hs_certificate;
   leaf=bytes_option hs.hs_buffers.hb_certificate_leaf_der;
   peer=hs.hs_validated_peer;
   signature=hs.hs_certificate_verify;
   verify_input=bytes_option hs.hs_buffers.hb_certificate_verify_input;
   signature_verified=hs.hs_certificate_verify_verified}

let accepted (build:builder) (transcript:TLS.Types.bytes) (before:state)
  (msg:M.handshake_msg) : state =
  match msg with
  | M.Certificate cert ->
    {before with certificate=Some cert;
      leaf=(match Sem.certificate_entries cert with
        | [] -> None | leaf::_ -> Some (E.from_bytes leaf))}
  | M.CertificateVerify cv ->
    {before with signature=Some cv; verify_input=Some (build transcript)}
  | _ -> before

let advance (decode:Receive.decoder) (finished:Finished.builder) (build:builder)
  (public:Receive.state) (before:state) (traffic:TLS.Secrets.secret) (input:TLS.Types.bytes)
  : state =
  match decode input traffic with
  | None -> before
  | Some (count,fragment_len,msg,_) ->
    if count <= L.length input &&
      Input.ready finished public.metadata public.sequence public.transcript traffic msg fragment_len
    then accepted build public.transcript before msg
    else before

val correspondence (input_limit transcript_limit:nat) (alg:C.aead_alg) (sequence:nat)
  (decode:Receive.decoder{Receive.realizes input_limit alg sequence decode})
  (finished:Finished.builder{Finished.realizes transcript_limit finished})
  (build:builder{realizes transcript_limit build})
  (traffic:C.secret) (before after:CS.connection_state) (response:CT.client_buffer_response)
  (input:B.bytes)
  : Lemma
      (requires Input.reading before alg sequence traffic /\ B.length input <= input_limit /\
        B.length before.cs_model.model_handshake.hs_transcript <= transcript_limit /\
        not (TLS13.Wire.Spec.record_prefix_incomplete input) /\
        Flight.whole_input before input /\ Client.direct_execution before after response input)
      (ensures
        advance decode finished build (Receive.project before) (project before)
          (E.encode traffic) (E.from_bytes input) == project after)

let run (fuel:nat) (more:Read.classifier) (read:Read.reader) (index:nat)
  (decode:Receive.decoder) (finished:Finished.builder) (build:builder)
  (public:Receive.state) (before:state) (traffic:TLS.Secrets.secret)
  (received pending:TLS.Types.bytes) : state =
  let result = Receive.run fuel more read index decode finished public traffic received pending in
  if None? result.receive.Input.response then before
  else advance decode finished build public before traffic result.receive.Input.input.Read.pending

val actual (input_limit transcript_limit:nat) (alg:C.aead_alg) (sequence:nat)
  (more:Read.classifier{Read.realizes more}) (read:Read.reader) (index:nat)
  (decode:Receive.decoder{Receive.realizes input_limit alg sequence decode})
  (finished:Finished.builder{Finished.realizes transcript_limit finished})
  (build:builder{realizes transcript_limit build})
  (traffic:C.secret) (before after:CS.connection_state) (received pending:TLS.Types.bytes)
  (old_network network old_app app:B.bytes) (execution:BN.completed_drive)
  : Lemma
      (requires Input.reading before alg sequence traffic /\ CT.connection_control_not_failed before /\
        CS.protected_handshake_buffer_empty before.cs_model /\
        B.length before.cs_model.model_handshake.hs_transcript <= transcript_limit /\
        Input.scope before input_limit execution /\
        Read.policy read index received pending (Ghost.reveal execution.completed_drive_read_chunks) /\
        BN.completed_drive_correct before after old_network network old_app app execution /\
        BN.completed_drive_input (E.to_bytes pending) execution /\
        E.to_bytes received == B.append before.cs_wire_log.raw_received (E.to_bytes pending) /\
        Ghost.reveal execution.completed_drive_read_start == E.to_bytes received)
      (ensures
        run (SZ.v (Ghost.reveal execution.completed_drive_read_fuel))
          more read index decode finished build (Receive.project before) (project before)
          (E.encode traffic) received pending == project after)

let signature_scope (key_limit input_limit signature_limit:nat) (before:state) : prop =
  match before.peer, before.signature, before.verify_input with
  | Some peer, Some cv, Some input ->
    B.length peer.X.leaf_public_key <= key_limit /\ L.length input <= input_limit /\
    B.length (Sem.certificateVerify_signature_bytes cv) <= signature_limit /\
    Sem.certificateVerify_scheme cv == T.Ecdsa_secp256r1_sha256 /\
    C.credential_signature_scheme peer.X.leaf_public_key == T.Ecdsa_secp256r1_sha256
  | _ -> False

let signature_decision (verify:Signature.verifier) (before:state) : bool =
  match before.peer, before.signature, before.verify_input with
  | Some peer, Some cv, Some input ->
    verify (E.from_bytes peer.X.leaf_public_key) input
      (E.from_bytes (Sem.certificateVerify_signature_bytes cv))
  | _ -> false

let signature_advance (before:state) (accepted:bool) : state =
  if accepted then {before with signature_verified=true} else before

val selected (key_limit input_limit signature_limit:nat)
  (verify:Signature.verifier{Signature.realizes key_limit input_limit signature_limit verify})
  (step:HT.step)
  : Lemma
      (requires HT.valid step /\ signature_scope key_limit input_limit signature_limit (project step.before) /\
        (match step.action with
         | HT.Local result _ _ ->
           result.ready_local_action.next_local_kind == CT.LocalVerifyCertificateSignature
         | _ -> False))
      (ensures (
        let accepted = signature_decision verify (project step.before) in
        HT.continuing step.action == accepted /\
        Receive.project step.after == Signature.advance (Receive.project step.before) accepted /\
        project step.after == signature_advance (project step.before) accepted /\
        step.final_history == step.history /\
        HT.step_sent step.before.cs_wire_log.raw_sent step.action == step.before.cs_wire_log.raw_sent))

let certificate_scope (count_limit item_limit:nat) (before:state) : prop =
  match before.certificate, before.leaf with
  | Some cert, Some leaf ->
    (match Sem.certificate_entries cert with | first::_ -> first == E.to_bytes leaf | [] -> False) /\
    L.length (Sem.certificate_entries cert) <= count_limit /\
    L.for_all (fun item -> B.length item <= item_limit) (Sem.certificate_entries cert)
  | _ -> False

let certificate_decision (verify:Certificate.verifier) (before:state) : bool =
  match before.certificate with
  | Some cert -> verify (Certificate.encode_chain (Sem.certificate_entries cert))
  | None -> false

let certificate_advance (hostname:B.bytes) (before:state) (accepted:bool) : state =
  if accepted then
    (match before.leaf with
     | Some leaf -> {before with peer=Some (Certificate.peer hostname (E.to_bytes leaf))}
     | None -> before)
  else before

val selected_certificate (count_limit item_limit:nat) (hostname anchors:B.bytes)
  (time:nat) (capacity:nat{capacity <= Bounds.max_public_key_len})
  (verify:Certificate.verifier{
    Certificate.realizes count_limit item_limit hostname anchors time capacity verify})
  (step:HT.step)
  : Lemma
      (requires HT.valid step /\ HT.certificate_checks capacity [step] /\
        certificate_scope count_limit item_limit (project step.before) /\
        step.before.cs_model.model_config.config_server_name == hostname /\
        step.before.cs_model.model_config.config_trust_store.X.anchors == anchors /\
        step.before.cs_model.model_config.config_validation_time.X.seconds_since_epoch == time /\
        (match step.action with
         | HT.Local result _ _ ->
           result.ready_local_action.next_local_kind == CT.LocalValidateCertificate
         | _ -> False))
      (ensures (
        let accepted = certificate_decision verify (project step.before) in
        HT.continuing step.action == accepted /\
        Receive.project step.after == Certificate.advance (Receive.project step.before) accepted /\
        project step.after == certificate_advance hostname (project step.before) accepted /\
        step.final_history == step.history /\
        HT.step_sent step.before.cs_wire_log.raw_sent step.action == step.before.cs_wire_log.raw_sent))

let certificate_consistent (before:state) : prop =
  before.leaf ==
    (match before.certificate with
     | None -> None
     | Some cert ->
       match Sem.certificate_entries cert with
       | [] -> None
       | leaf::_ -> Some (E.from_bytes leaf))

val consistent_accepted (build:builder) (transcript:TLS.Types.bytes)
  (before:state) (msg:M.handshake_msg)
  : Lemma
      (requires certificate_consistent before)
      (ensures certificate_consistent (accepted build transcript before msg))

val consistent_advance (decode:Receive.decoder) (finished:Finished.builder) (build:builder)
  (public:Receive.state) (before:state) (traffic:TLS.Secrets.secret) (input:TLS.Types.bytes)
  : Lemma
      (requires certificate_consistent before)
      (ensures certificate_consistent (advance decode finished build public before traffic input))

val consistent_run (fuel:nat) (more:Read.classifier) (read:Read.reader) (index:nat)
  (decode:Receive.decoder) (finished:Finished.builder) (build:builder)
  (public:Receive.state) (before:state) (traffic:TLS.Secrets.secret)
  (received pending:TLS.Types.bytes)
  : Lemma
      (requires certificate_consistent before)
      (ensures certificate_consistent
        (run fuel more read index decode finished build public before traffic received pending))

val consistent_certificate (hostname:B.bytes) (before:state) (accepted:bool)
  : Lemma
      (requires certificate_consistent before)
      (ensures certificate_consistent (certificate_advance hostname before accepted))

val consistent_signature (before:state) (accepted:bool)
  : Lemma
      (requires certificate_consistent before)
      (ensures certificate_consistent (signature_advance before accepted))

val certificate_scope_from_consistent (before:state)
  : Lemma
      (requires certificate_consistent before /\ Some? before.certificate /\ Some? before.leaf)
      (ensures certificate_scope Certificate.wire_bound Certificate.wire_bound before)

val certificate_scope_selected (step:HT.step)
  : Lemma
      (requires HT.valid step /\ certificate_consistent (project step.before) /\
        (match step.action with
         | HT.Local result _ _ ->
           result.ready_local_action.next_local_kind == CT.LocalValidateCertificate
         | _ -> False))
      (ensures certificate_scope Certificate.wire_bound Certificate.wire_bound (project step.before))
