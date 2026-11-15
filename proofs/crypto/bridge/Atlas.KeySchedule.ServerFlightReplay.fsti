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
