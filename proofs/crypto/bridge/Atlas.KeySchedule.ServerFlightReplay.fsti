module Atlas.KeySchedule.ServerFlightReplay

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module K = TLS13.Keys
module M = TLS13.Messages
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.ServerFlight
module S = Atlas.KeySchedule.Signing
module Send = TLS13.Impl.Server.Send
module Write = Atlas.KeySchedule.WriteReplay
module L = FStar.List.Tot
module LT = TLS13.Impl.Server.LocalTrace
module ST = TLS13.Impl.Server.Types
module RT = TLS13.Crypto.RandomTrace
module T = TLS13.Types
module Record = TLS13.Record.Spec
module Records = Atlas.KeySchedule.Records
module CS = TLS13.Spec.StateMachine
module W = TLS13.Wire.Spec
module Q = TLS13.Impl.ConnectionState.Queries
module Schedule = TLS13.Impl.Server.Schedule
module Bounds = TLS13.Impl.ConnectionState.Bounds
module Local = TLS13.Impl.Server.Driver.BufferedLocal

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let commands (chain:F.chain) (signer:S.functions) (capacity:nat)
  (sample:option S.nonce) (alg:C.aead_alg) (sequence:nat)
  (hello:B.bytes) (traffic:C.secret) : GTot (list Write.command) =
  let extensions = Write.packet_command alg sequence traffic (M.EncryptedExtensions []) in
  let certificate = Write.packet_command alg (sequence+1) traffic
    (M.Certificate (Send.mk_cert_witness chain)) in
  let rest =
    match F.signing_result chain signer capacity sample hello with
    | None -> [{Write.wire=[]; Write.successful=false}]
    | Some signature ->
      let before = B.append hello (F.suffix chain signature) in
      [{Write.wire=[]; Write.successful=true};
       Write.packet_command alg (sequence+2) traffic
         (M.CertificateVerify (F.certificate_verify signature));
       Write.packet_command alg (sequence+3) traffic
         (M.Finished (K.finished_verify_data traffic (C.sha256 before)))] in
  extensions :: certificate :: rest

val command_count (chain:F.chain) (signer:S.functions) (capacity:nat)
  (sample:option S.nonce) (alg:C.aead_alg) (sequence:nat)
  (hello:B.bytes) (traffic:C.secret)
  : Lemma (L.length (commands chain signer capacity sample alg sequence hello traffic) ==
      (match F.signing_result chain signer capacity sample hello with | None -> 3 | Some _ -> 5))

type builder = TLS.Types.bytes -> TLS.Secrets.secret ->
  Tot (cmds:list Write.command{L.length cmds <= 5})

let realizes (chain:F.chain) (signer:S.functions) (capacity:nat)
  (sample:option S.nonce) (alg:C.aead_alg) (sequence:nat) (f:builder) : prop =
  forall (hello:TLS.Types.bytes) (traffic:SSProve.Word.word 256).
    L.length hello <= 16762 ==>
      f hello traffic ==
        commands chain signer capacity sample alg sequence (E.to_bytes hello) (E.decode traffic)

val concrete (chain:F.chain) (signer:S.functions) (capacity:nat)
  (sample:option S.nonce) (alg:C.aead_alg) (sequence:nat)
  : GTot (f:builder{realizes chain signer capacity sample alg sequence f})

let run (f:builder) (write:Write.writer) (index:nat)
  (initial hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret) : Write.result =
  Write.run write index initial (f hello traffic)

let run_bounded (f:builder) (fuel:nat) (write:Write.writer) (index:nat)
  (initial hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret) : Write.result =
  Write.run_bounded fuel write index initial (f hello traffic)

val bounded (f:builder) (write:Write.writer) (index:nat)
  (initial hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
  : Lemma ((run f write index initial hello traffic).Write.attempted <= 5)

type phase = n:nat{n < 5}

let phase_kind (position:phase) : ST.local_event_kind =
  match position with
  | 0 -> ST.LocalSendEncryptedExtensions
  | 1 -> ST.LocalSendCertificate
  | 2 -> ST.LocalSignCertificateVerify
  | 3 -> ST.LocalSendCertificateVerify
  | _ -> ST.LocalSendServerFinished

let at_phase (position:phase) (state:CS.connection_state) : prop =
  let hs = state.cs_model.model_handshake in
  state.cs_model.model_config.config_role == CS.ServerEndpoint /\
  state.cs_model.model_control == CS.ControlHandshaking
    (if position = 0 then CS.HsServerHelloSent else CS.HsServerEncryptedFlightSent) /\
  Some? hs.hs_keys.ks_client_handshake_traffic /\ Some? hs.hs_keys.ks_server_handshake_traffic /\
  hs.hs_encrypted_extensions == (if position = 0 then None else Some []) /\
  (if position <= 1 then hs.hs_certificate == None else Some? hs.hs_certificate) /\
  (if position <= 2 then hs.hs_certificate_verify == None else Some? hs.hs_certificate_verify) /\
  hs.hs_certificate_verify_verified == (position = 4) /\
  (position <= 1 ==> hs.hs_buffers.hb_certificate_leaf_der == None) /\
  (position <= 2 ==> hs.hs_buffers.hb_certificate_verify_input == None)

let phase_gate (position:phase) (state:CS.connection_state) : prop =
  match position with
  | 0 -> Q.server_extensions_gate state
  | 1 -> Q.server_certificate_gate state
  | 2 -> Q.server_signing_gate state
  | 3 -> Q.server_verify_gate state
  | _ -> Q.server_finished_gate state

let public_ready (position:phase) (sequence transcript_length signature_length:nat) : bool =
  match position with
  | 0 -> sequence < 18446744073709551615 && transcript_length + 6 <= Bounds.max_transcript_len
  | 1 -> sequence < 18446744073709551615 &&
    transcript_length + 13 + Bounds.max_server_certificate_chain_len <= Bounds.max_transcript_len
  | 2 -> true
  | 3 -> sequence = 2 && transcript_length + 8 + signature_length <= Bounds.max_transcript_len
  | _ -> sequence < 18446744073709551615 && transcript_length + 36 <= Bounds.max_transcript_len

let readiness (chain:F.chain) (signer:S.functions) (sample:option S.nonce)
  (sequence:nat) (hello:B.bytes) (position:phase) : GTot bool =
  match position with
  | 0 -> public_ready 0 sequence (B.length hello) 0
  | 1 -> public_ready 1 (sequence+1)
    (B.length (B.append hello (W.serialize_handshake (M.EncryptedExtensions [])))) 0
  | 2 -> true
  | _ ->
    (match F.signing_result chain signer 4096 sample hello with
     | None -> false
     | Some signature ->
       if position = 3 then
         public_ready 3 (sequence+2) (B.length (B.append hello (F.unsigned chain))) (B.length signature)
       else
         public_ready 4 (sequence+3) (B.length (B.append hello (F.suffix chain signature))) (B.length signature))

type readiness_builder = TLS.Types.bytes -> phase -> bool

let realizes_readiness (chain:F.chain) (signer:S.functions) (sample:option S.nonce)
  (sequence:nat) (f:readiness_builder) : prop =
  forall (hello:TLS.Types.bytes) (position:phase).
    L.length hello <= 16762 ==>
      f hello position == readiness chain signer sample sequence (E.to_bytes hello) position

val concrete_readiness (chain:F.chain) (signer:S.functions) (sample:option S.nonce) (sequence:nat)
  : GTot (f:readiness_builder{realizes_readiness chain signer sample sequence f})

let ready_at (f:readiness_builder) (hello:TLS.Types.bytes) (base:nat) : Write.gate =
  fun index -> if base <= index && index < base+5 then f hello (index-base) else false

let run_checked (f:builder) (gates:readiness_builder) (fuel:nat) (write:Write.writer) (index:nat)
  (initial hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret) : Write.result =
  Write.run_checked fuel (ready_at gates hello index) write index initial (f hello traffic)

val public_gate (position:phase) (state:CS.connection_state) (signature_length:nat)
  : Lemma
      (requires at_phase position state /\
        (position == 3 ==>
          (match state.cs_model.model_handshake.hs_certificate_verify with
           | None -> False
           | Some cv -> signature_length == B.length (TLS13.Wire.Semantics.certificateVerify_signature_bytes cv))))
      (ensures phase_gate position state <==>
        public_ready position state.cs_model.model_record.record_write.Record.seq
          (B.length state.cs_model.model_handshake.hs_transcript) signature_length)

val scheduled (position:phase) (state:CS.connection_state) (action:ST.next_local_action)
  : Lemma
      (requires at_phase position state /\ ST.next_local_action_sound state action /\
        Schedule.flight_decision state action)
      (ensures
        (action.next_local_ready <==> phase_gate position state) /\
        (action.next_local_ready ==> action.next_local_kind == phase_kind position))

val next_kind (position:phase) (identity:B.bytes) (step:LT.step)
  : Lemma
      (requires LT.ready identity step /\ at_phase position step.before)
      (ensures step.kind == phase_kind position)

val recorded_gate (position:phase) (identity secret:B.bytes) (step:LT.step)
  : Lemma
      (requires LT.valid identity secret step /\ at_phase position step.before)
      (ensures phase_gate position step.before)

let retained (before after:CS.connection_state) : prop =
  after.cs_model.model_config == before.cs_model.model_config /\
  after.cs_model.model_handshake.hs_server_hello == before.cs_model.model_handshake.hs_server_hello /\
  after.cs_model.model_handshake.hs_client_finished == before.cs_model.model_handshake.hs_client_finished /\
  after.cs_model.model_record.record_read == before.cs_model.model_record.record_read /\
  after.cs_model.model_handshake.hs_keys == before.cs_model.model_handshake.hs_keys

let transferred (before after:CS.connection_state) (message:M.handshake_msg) : GTot prop =
  retained before after /\
  after.cs_model.model_record.record_write == Record.next_seq before.cs_model.model_record.record_write /\
  after.cs_model.model_handshake.hs_transcript ==
    B.append before.cs_model.model_handshake.hs_transcript (W.serialize_handshake message)

val signing_step (chain:F.chain) (identity secret:B.bytes)
  (signer:S.functions{S.realizes identity secret signer})
  (hello:B.bytes) (sample:option S.nonce) (step:LT.step)
  : Lemma
      (requires C.credential_signature_scheme identity == T.Ecdsa_secp256r1_sha256 /\
        LT.valid identity secret step /\ step.kind == ST.LocalSignCertificateVerify /\
        step.before.cs_model.model_handshake.hs_transcript == B.append hello (F.unsigned chain) /\
        step.entropy == [{RT.width=32; RT.value=sample}])
      (ensures Write.server_command
        {Write.wire=[]; Write.successful=Some? (F.signing_result chain signer 4096 sample hello)}
        step /\
        retained step.before step.after /\
        step.after.cs_wire_log.raw_received == step.before.cs_wire_log.raw_received /\
        step.after.cs_model.model_record.record_write == step.before.cs_model.model_record.record_write /\
        step.after.cs_model.model_handshake.hs_transcript == step.before.cs_model.model_handshake.hs_transcript /\
        (match F.signing_result chain signer 4096 sample hello with
         | None -> True
         | Some signature ->
           step.after.cs_model.model_handshake.hs_certificate_verify ==
             Some (F.certificate_verify signature) /\
           step.after.cs_model.model_control == step.before.cs_model.model_control))

val extensions_step (identity secret:B.bytes) (epoch:Record.epoch)
  (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (step:LT.step)
  : Lemma
      (requires LT.valid identity secret step /\
        step.kind == ST.LocalSendEncryptedExtensions /\
        step.before.cs_model.model_record.record_write ==
          Records.traffic_state epoch alg sequence traffic)
      (ensures Write.server_command
        (Write.packet_command alg sequence traffic (M.EncryptedExtensions [])) step /\
        transferred step.before step.after (M.EncryptedExtensions []) /\
        step.after.cs_wire_log.raw_received == step.before.cs_wire_log.raw_received /\
        step.after.cs_model.model_control == CS.ControlHandshaking CS.HsServerEncryptedFlightSent)

val certificate_step (chain:F.chain) (identity secret:B.bytes) (epoch:Record.epoch)
  (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (config:CS.server_config) (step:LT.step)
  : Lemma
      (requires LT.valid identity secret step /\
        step.kind == ST.LocalSendCertificate /\
        step.before.cs_model.model_config.config_server == Some config /\
        config.server_certificate_chain == chain /\
        step.before.cs_model.model_record.record_write ==
          Records.traffic_state epoch alg sequence traffic)
      (ensures Write.server_command
        (Write.packet_command alg sequence traffic (M.Certificate (Send.mk_cert_witness chain))) step /\
        transferred step.before step.after (M.Certificate (Send.mk_cert_witness chain)) /\
        step.after.cs_wire_log.raw_received == step.before.cs_wire_log.raw_received /\
        step.after.cs_model.model_control == CS.ControlHandshaking CS.HsServerEncryptedFlightSent)

val verify_step (signature:F.signature) (identity secret:B.bytes) (epoch:Record.epoch)
  (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (step:LT.step)
  : Lemma
      (requires LT.valid identity secret step /\
        step.kind == ST.LocalSendCertificateVerify /\
        step.before.cs_model.model_control == CS.ControlHandshaking CS.HsServerEncryptedFlightSent /\
        step.before.cs_model.model_handshake.hs_certificate_verify ==
          Some (F.certificate_verify signature) /\
        step.before.cs_model.model_record.record_write ==
          Records.traffic_state epoch alg sequence traffic)
      (ensures Write.server_command
        (Write.packet_command alg sequence traffic
          (M.CertificateVerify (F.certificate_verify signature))) step /\
        transferred step.before step.after (M.CertificateVerify (F.certificate_verify signature)) /\
        step.after.cs_wire_log.raw_received == step.before.cs_wire_log.raw_received /\
        step.after.cs_model.model_control == CS.ControlHandshaking CS.HsServerEncryptedFlightSent)

val finished_step (identity secret:B.bytes) (epoch:Record.epoch)
  (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (step:LT.step)
  : Lemma
      (requires LT.valid identity secret step /\
        step.kind == ST.LocalSendServerFinished /\
        step.before.cs_model.model_control == CS.ControlHandshaking CS.HsServerEncryptedFlightSent /\
        step.before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
          Some (CS.traffic_key_material_for_secret alg traffic) /\
        step.before.cs_model.model_record.record_write ==
          Records.traffic_state epoch alg sequence traffic)
      (ensures Write.server_command
        (Write.packet_command alg sequence traffic
          (M.Finished (K.finished_verify_data traffic
            (C.sha256 step.before.cs_model.model_handshake.hs_transcript)))) step /\
        transferred step.before step.after
          (M.Finished (K.finished_verify_data traffic
            (C.sha256 step.before.cs_model.model_handshake.hs_transcript))) /\
        step.after.cs_wire_log.raw_received == step.before.cs_wire_log.raw_received /\
        step.after.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent)

val advance_phase (position:phase) (identity secret:B.bytes) (step:LT.step)
  : Lemma
      (requires LT.valid identity secret step /\ at_phase position step.before /\
        step.response.ST.status == ST.StepOk)
      (ensures
        (if position < 4 then at_phase (position+1) step.after
         else step.after.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent))

val prefix_phase (position:phase) (identity secret:B.bytes)
  (before after:CS.connection_state) (steps:list LT.step)
  : Lemma
      (requires at_phase position before /\ LT.follows identity secret before after steps /\
        position + L.length steps < 5)
      (ensures LT.successful steps ==> at_phase (position + L.length steps) after)
      (decreases steps)

val signing_prefix (chain:F.chain) (identity secret:B.bytes)
  (signer:S.functions{S.realizes identity secret signer})
  (hello:B.bytes) (sample:option S.nonce) (epoch:Record.epoch)
  (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (config:CS.server_config)
  (extensions certificate signing:LT.step)
  : Lemma
      (requires C.credential_signature_scheme identity == T.Ecdsa_secp256r1_sha256 /\
        LT.valid identity secret extensions /\ LT.valid identity secret certificate /\
        LT.valid identity secret signing /\ LT.ordered [extensions;certificate;signing] /\
        at_phase 0 extensions.before /\
        certificate.before == extensions.after /\ signing.before == certificate.after /\
        extensions.before.cs_model.model_config.config_server == Some config /\
        config.server_certificate_chain == chain /\
        extensions.before.cs_model.model_record.record_write ==
          Records.traffic_state epoch alg sequence traffic /\
        extensions.before.cs_model.model_handshake.hs_transcript == hello /\
        signing.entropy == [{RT.width=32; RT.value=sample}])
      (ensures
        Write.server_command (Write.packet_command alg sequence traffic (M.EncryptedExtensions []))
          extensions /\
        Write.server_command
          (Write.packet_command alg (sequence+1) traffic (M.Certificate (Send.mk_cert_witness chain)))
          certificate /\
        Write.server_command
          {Write.wire=[]; Write.successful=Some? (F.signing_result chain signer 4096 sample hello)}
          signing /\
        retained extensions.before signing.after /\
        signing.after.cs_wire_log.raw_received == extensions.before.cs_wire_log.raw_received /\
        signing.after.cs_model.model_record.record_write ==
          Records.traffic_state epoch alg (sequence+2) traffic /\
        signing.after.cs_model.model_handshake.hs_transcript == B.append hello (F.unsigned chain) /\
        (match F.signing_result chain signer 4096 sample hello with
         | None -> True
         | Some signature ->
           signing.after.cs_model.model_handshake.hs_certificate_verify ==
             Some (F.certificate_verify signature) /\
           at_phase 3 signing.after /\
           signing.after.cs_model.model_control ==
             CS.ControlHandshaking CS.HsServerEncryptedFlightSent))

[@@"opaque_to_smt"]
let completed_state (chain:F.chain) (hello:B.bytes) (signature:F.signature)
  (epoch:Record.epoch) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret)
  (before after:CS.connection_state) : GTot prop =
  let signed = B.append hello (F.suffix chain signature) in
  retained before after /\
  after.cs_wire_log.raw_received == before.cs_wire_log.raw_received /\
  after.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent /\
  after.cs_model.model_record.record_write == Records.traffic_state epoch alg (sequence+4) traffic /\
  after.cs_model.model_handshake.hs_transcript ==
    B.append signed (W.serialize_handshake (M.Finished (K.finished_verify_data traffic (C.sha256 signed))))

val flight_packets (chain:F.chain) (identity secret:B.bytes)
  (signer:S.functions{S.realizes identity secret signer})
  (hello:B.bytes) (sample:option S.nonce) (epoch:Record.epoch)
  (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (config:CS.server_config)
  (extensions certificate signing:LT.step) (rest:list LT.step)
  : Lemma
      (requires C.credential_signature_scheme identity == T.Ecdsa_secp256r1_sha256 /\
        LT.valid identity secret extensions /\ LT.valid identity secret certificate /\
        LT.valid identity secret signing /\ LT.ordered [extensions;certificate;signing] /\
        at_phase 0 extensions.before /\
        certificate.before == extensions.after /\ signing.before == certificate.after /\
        extensions.before.cs_model.model_config.config_server == Some config /\
        config.server_certificate_chain == chain /\
        extensions.before.cs_model.model_record.record_write ==
          Records.traffic_state epoch alg sequence traffic /\
        extensions.before.cs_model.model_handshake.hs_transcript == hello /\
        extensions.before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
          Some (CS.traffic_key_material_for_secret alg traffic) /\
        signing.entropy == [{RT.width=32; RT.value=sample}] /\
        (match F.signing_result chain signer 4096 sample hello, rest with
         | None, [] -> True
         | Some _, [verify;finished] ->
           LT.valid identity secret verify /\ LT.valid identity secret finished /\
           verify.LT.before == signing.after /\ finished.LT.before == verify.LT.after
         | _, _ -> False))
      (ensures Write.server_packets (commands chain signer 4096 sample alg sequence hello traffic)
        (extensions::certificate::signing::rest) /\
        (match F.signing_result chain signer 4096 sample hello, rest with
         | Some signature, [_;finished] ->
           completed_state chain hello signature epoch alg sequence traffic extensions.before finished.LT.after
         | _, _ -> True))

let rec prefix_inputs (sample:option S.nonce) (steps:list LT.step) : Tot prop =
  match steps with
  | [] -> True
  | step::rest ->
    (step.kind == ST.LocalSignCertificateVerify ==>
      step.entropy == [{RT.width=32; RT.value=sample}]) /\
    prefix_inputs sample rest

val completed_journal (chain:F.chain) (identity secret:B.bytes)
  (signer:S.functions{S.realizes identity secret signer})
  (hello:B.bytes) (sample:option S.nonce) (epoch:Record.epoch)
  (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (config:CS.server_config)
  (before after:CS.connection_state) (steps:list LT.step)
  : Lemma
      (requires C.credential_signature_scheme identity == T.Ecdsa_secp256r1_sha256 /\
        LT.follows identity secret before after steps /\ LT.ordered steps /\ LT.successful steps /\
        prefix_inputs sample steps /\ at_phase 0 before /\
        before.cs_model.model_config.config_server == Some config /\ config.server_certificate_chain == chain /\
        before.cs_model.model_record.record_write == Records.traffic_state epoch alg sequence traffic /\
        before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
          Some (CS.traffic_key_material_for_secret alg traffic) /\
        before.cs_model.model_handshake.hs_transcript == hello /\
        L.length steps == L.length (commands chain signer 4096 sample alg sequence hello traffic))
      (ensures L.length steps == 5 /\
        (exists signature. F.signing_result chain signer 4096 sample hello == Some signature /\
          completed_state chain hello signature epoch alg sequence traffic before after))

val recorded_sample (position:phase) (identity secret:B.bytes)
  (before after:CS.connection_state)
  (steps:list LT.step{
        C.credential_signature_scheme identity == T.Ecdsa_secp256r1_sha256 /\
        at_phase position before /\ LT.follows identity secret before after steps /\
        LT.ordered steps /\ position + L.length steps <= 5})
  : GTot (sample:option S.nonce{prefix_inputs sample steps})
      (decreases steps)

val flight_prefix_packets (chain:F.chain) (identity secret:B.bytes)
  (signer:S.functions{S.realizes identity secret signer})
  (hello:B.bytes) (sample:option S.nonce) (epoch:Record.epoch)
  (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (config:CS.server_config)
  (before after:CS.connection_state) (steps:list LT.step)
  : Lemma
      (requires C.credential_signature_scheme identity == T.Ecdsa_secp256r1_sha256 /\
        LT.follows identity secret before after steps /\ LT.ordered steps /\
        L.length steps <= 5 /\ prefix_inputs sample steps /\ at_phase 0 before /\
        before.cs_model.model_config.config_server == Some config /\
        config.server_certificate_chain == chain /\
        before.cs_model.model_record.record_write ==
          Records.traffic_state epoch alg sequence traffic /\
        before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
          Some (CS.traffic_key_material_for_secret alg traffic) /\
        before.cs_model.model_handshake.hs_transcript == hello)
      (ensures Write.server_packets
        (Write.prefix (L.length steps) (commands chain signer 4096 sample alg sequence hello traffic))
        steps)

val flight_prefix_readiness (chain:F.chain) (identity secret:B.bytes)
  (signer:S.functions{S.realizes identity secret signer})
  (hello:B.bytes{B.length hello <= 16762}) (sample:option S.nonce) (epoch:Record.epoch)
  (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (config:CS.server_config)
  (before after:CS.connection_state) (steps:list LT.step)
  (gates:readiness_builder{realizes_readiness chain signer sample sequence gates}) (base:nat)
  : Lemma
      (requires C.credential_signature_scheme identity == T.Ecdsa_secp256r1_sha256 /\
        LT.follows identity secret before after steps /\ LT.ordered steps /\
        L.length steps <= 5 /\ prefix_inputs sample steps /\ at_phase 0 before /\
        before.cs_model.model_config.config_server == Some config /\
        config.server_certificate_chain == chain /\
        before.cs_model.model_record.record_write ==
          Records.traffic_state epoch alg sequence traffic /\
        before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
          Some (CS.traffic_key_material_for_secret alg traffic) /\
        before.cs_model.model_handshake.hs_transcript == hello)
      (ensures Write.server_gates (ready_at gates (E.from_bytes hello) base) base steps /\
        LT.draws steps == (if L.length steps <= 2 then [] else [{RT.width=32; RT.value=sample}]) /\
        (LT.successful steps /\ L.length steps < 5 ==>
          (Schedule.flight_available after <==>
            ready_at gates (E.from_bytes hello) base (base + L.length steps)) /\
          not (Local.certificate_guard_failed after) /\ not (Local.unsupported after)))

val prefix_available (chain:F.chain) (identity secret:B.bytes)
  (signer:S.functions{S.realizes identity secret signer})
  (hello:B.bytes{B.length hello <= 16762}) (epoch:Record.epoch)
  (alg:C.aead_alg) (traffic:C.secret) (config:CS.server_config)
  (before after:CS.connection_state) (steps:list LT.step)
  : Lemma
      (requires C.credential_signature_scheme identity == T.Ecdsa_secp256r1_sha256 /\
        LT.follows identity secret before after steps /\ LT.ordered steps /\
        L.length steps < 5 /\ LT.successful steps /\ at_phase 0 before /\
        before.cs_model.model_config.config_server == Some config /\
        config.server_certificate_chain == chain /\
        before.cs_model.model_record.record_write == Records.traffic_state epoch alg 0 traffic /\
        before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
          Some (CS.traffic_key_material_for_secret alg traffic) /\
        before.cs_model.model_handshake.hs_transcript == hello)
      (ensures at_phase (L.length steps) after /\ Schedule.flight_available after /\
        not (Local.certificate_guard_failed after) /\ not (Local.unsupported after))

val prefix_journal (chain:F.chain) (identity secret:B.bytes)
  (signer:S.functions{S.realizes identity secret signer})
  (hello:B.bytes{B.length hello <= 16762}) (sample:option S.nonce) (epoch:Record.epoch)
  (alg:C.aead_alg) (sequence:nat) (traffic:C.secret{B.length traffic == 32})
  (config:CS.server_config) (before after:CS.connection_state) (steps:list LT.step)
  (f:builder{realizes chain signer 4096 sample alg sequence f})
  (fuel:nat{fuel <= 5}) (write:Write.writer) (index:nat) (initial:TLS.Types.bytes)
  : Lemma
      (requires C.credential_signature_scheme identity == T.Ecdsa_secp256r1_sha256 /\
        LT.follows identity secret before after steps /\ LT.ordered steps /\
        L.length steps <= fuel /\ prefix_inputs sample steps /\ at_phase 0 before /\
        before.cs_model.model_config.config_server == Some config /\
        config.server_certificate_chain == chain /\
        before.cs_model.model_record.record_write ==
          Records.traffic_state epoch alg sequence traffic /\
        before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
          Some (CS.traffic_key_material_for_secret alg traffic) /\
        before.cs_model.model_handshake.hs_transcript == hello /\
        Write.server_policy write index initial steps /\
        (L.length steps == fuel \/
         L.length steps == L.length (commands chain signer 4096 sample alg sequence hello traffic) \/
         not (LT.successful steps)))
      (ensures
        (let result = run_bounded f fuel write index initial (E.from_bytes hello) (E.encode traffic) in
        E.to_bytes result.Write.sent == LT.sent (E.to_bytes initial) steps /\
        result.Write.attempted == L.length steps /\
        (result.Write.status == Write.TransportFailed <==> not (LT.complete steps)) /\
        (result.Write.status == Write.ProtocolFailed <==>
          LT.complete steps /\ not (LT.successful steps)) /\
        (result.Write.status == Write.Finished <==>
          LT.successful steps /\
          L.length (commands chain signer 4096 sample alg sequence hello traffic) <= fuel) /\
        (result.Write.status == Write.FuelExhausted <==>
          LT.successful steps /\
          fuel < L.length (commands chain signer 4096 sample alg sequence hello traffic))))

val stopped (position:phase) (identity secret:B.bytes)
  (before after:CS.connection_state) (fuel:nat) (steps:list LT.step) (signature_length:nat)
  : Lemma
      (requires Local.execution before after identity secret fuel Local.LocalNotReady steps /\
        at_phase position after /\
        (position == 3 ==>
          (match after.cs_model.model_handshake.hs_certificate_verify with
           | None -> False
           | Some cv -> signature_length == B.length (TLS13.Wire.Semantics.certificateVerify_signature_bytes cv))))
      (ensures LT.successful steps /\
        (L.length steps == fuel \/
          not (public_ready position after.cs_model.model_record.record_write.Record.seq
            (B.length after.cs_model.model_handshake.hs_transcript) signature_length)))

let prefix_status (fuel count:nat) (steps:list LT.step) : GTot Write.status =
  if not (LT.complete steps) then Write.TransportFailed
  else if not (LT.successful steps) then Write.ProtocolFailed
  else if L.length steps = count then Write.Finished
  else if L.length steps = fuel then Write.FuelExhausted
  else Write.NotReady

val checked_prefix_journal (chain:F.chain) (identity secret:B.bytes)
  (signer:S.functions{S.realizes identity secret signer})
  (hello:B.bytes{B.length hello <= 16762}) (sample:option S.nonce) (epoch:Record.epoch)
  (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (config:CS.server_config)
  (before after:CS.connection_state) (steps:list LT.step)
  (f:builder{realizes chain signer 4096 sample alg sequence f})
  (gates:readiness_builder{realizes_readiness chain signer sample sequence gates})
  (fuel:nat{fuel <= 5}) (last:Local.local_status)
  (write:Write.writer) (index:nat) (initial:TLS.Types.bytes)
  : Lemma
      (requires C.credential_signature_scheme identity == T.Ecdsa_secp256r1_sha256 /\
        Local.execution before after identity secret fuel last steps /\
        prefix_inputs sample steps /\ at_phase 0 before /\
        before.cs_model.model_config.config_server == Some config /\
        config.server_certificate_chain == chain /\
        before.cs_model.model_record.record_write ==
          Records.traffic_state epoch alg sequence traffic /\
        before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
          Some (CS.traffic_key_material_for_secret alg traffic) /\
        before.cs_model.model_handshake.hs_transcript == hello /\
        Write.server_policy write index initial steps)
      (ensures
        (let result = run_checked f gates fuel write index initial (E.from_bytes hello) (E.encode traffic) in
        E.to_bytes result.Write.sent == LT.sent (E.to_bytes initial) steps /\
        result.Write.attempted == L.length steps /\
        LT.draws steps == (if result.Write.attempted <= 2 then [] else [{RT.width=32; RT.value=sample}]) /\
        result.Write.status == prefix_status fuel
          (L.length (commands chain signer 4096 sample alg sequence hello traffic)) steps /\
        (result.Write.status == Write.TransportFailed <==> not (LT.complete steps)) /\
        (result.Write.status == Write.ProtocolFailed <==>
          LT.complete steps /\ not (LT.successful steps))))
