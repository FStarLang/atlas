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

val bounded (f:builder) (write:Write.writer) (index:nat)
  (initial hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
  : Lemma ((run f write index initial hello traffic).Write.attempted <= 5)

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
        (match F.signing_result chain signer 4096 sample hello with
         | None -> True
         | Some signature ->
           step.after.cs_model.model_handshake.hs_certificate_verify ==
             Some (F.certificate_verify signature)))

val extensions_step (identity secret:B.bytes) (epoch:Record.epoch)
  (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (step:LT.step)
  : Lemma
      (requires LT.valid identity secret step /\
        step.kind == ST.LocalSendEncryptedExtensions /\ step.response.ST.status == ST.StepOk /\
        step.before.cs_model.model_record.record_write ==
          Records.traffic_state epoch alg sequence traffic)
      (ensures Write.server_command
        (Write.packet_command alg sequence traffic (M.EncryptedExtensions [])) step)

val certificate_step (chain:F.chain) (identity secret:B.bytes) (epoch:Record.epoch)
  (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (config:CS.server_config) (step:LT.step)
  : Lemma
      (requires LT.valid identity secret step /\
        step.kind == ST.LocalSendCertificate /\ step.response.ST.status == ST.StepOk /\
        step.before.cs_model.model_config.config_server == Some config /\
        config.server_certificate_chain == chain /\
        step.before.cs_model.model_record.record_write ==
          Records.traffic_state epoch alg sequence traffic)
      (ensures Write.server_command
        (Write.packet_command alg sequence traffic (M.Certificate (Send.mk_cert_witness chain))) step)

val verify_step (signature:F.signature) (identity secret:B.bytes) (epoch:Record.epoch)
  (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (step:LT.step)
  : Lemma
      (requires LT.valid identity secret step /\
        step.kind == ST.LocalSendCertificateVerify /\ step.response.ST.status == ST.StepOk /\
        step.before.cs_model.model_control == CS.ControlHandshaking CS.HsServerEncryptedFlightSent /\
        step.before.cs_model.model_handshake.hs_certificate_verify ==
          Some (F.certificate_verify signature) /\
        step.before.cs_model.model_record.record_write ==
          Records.traffic_state epoch alg sequence traffic)
      (ensures Write.server_command
        (Write.packet_command alg sequence traffic
          (M.CertificateVerify (F.certificate_verify signature))) step)

val finished_step (identity secret:B.bytes) (epoch:Record.epoch)
  (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (step:LT.step)
  : Lemma
      (requires LT.valid identity secret step /\
        step.kind == ST.LocalSendServerFinished /\ step.response.ST.status == ST.StepOk /\
        step.before.cs_model.model_control == CS.ControlHandshaking CS.HsServerEncryptedFlightSent /\
        step.before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
          Some (CS.traffic_key_material_for_secret alg traffic) /\
        step.before.cs_model.model_record.record_write ==
          Records.traffic_state epoch alg sequence traffic)
      (ensures Write.server_command
        (Write.packet_command alg sequence traffic
          (M.Finished (K.finished_verify_data traffic
            (C.sha256 step.before.cs_model.model_handshake.hs_transcript)))) step)
