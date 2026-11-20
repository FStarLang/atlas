module Atlas.KeySchedule.ActiveScenarios

module N = Atlas.KeySchedule.ActiveHandshake
module F = Atlas.KeySchedule.ActiveFinishedOnline
module O = SSProve.Oracle
module D = SSProve.Distribution
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module C = TLS13.Crypto.Spec
module H = TLS13.Handshake.Spec
module K = TLS13.Keys
module M = TLS13.Messages
module X = TLS13.X509.Spec
module Sem = TLS13.Wire.Semantics

let no_chain (m:CS.connection_model) (peer:X.peer_identity)
  : Lemma (requires m.model_control == CS.ControlHandshaking CS.HsCertificateReceived /\
      (match m.model_handshake.hs_certificate with
       | Some cert -> X.validate_chain m.model_config.config_server_name m.model_config.config_validation_time
           m.model_config.config_trust_store (Sem.certificate_entries cert) == None
       | None -> True))
    (ensures ~(CS.legal_local_event m (CS.LocalValidateCertificate peer))) = ()

let changed_cv (m:CS.connection_model) (cv:TLS13.Wire.Generated.CertificateVerify.certificateVerify)
  : Lemma (requires m.model_control == CS.ControlHandshaking CS.HsCertificateVerifyReceived /\
      (match m.model_handshake.hs_validated_peer, m.model_handshake.hs_buffers.hb_certificate_verify_input with
       | Some peer, Some input -> not (C.verify_signature (Sem.certificateVerify_scheme cv) peer.X.leaf_public_key
           input (Sem.certificateVerify_signature_bytes cv))
       | _,_ -> True))
    (ensures ~(CS.legal_local_event m (CS.LocalVerifyCertificateSignature cv))) = ()

let changed_finished (m:CS.connection_model) (fin:TLS13.Wire.Generated.Finished.finished)
  : Lemma (requires m.model_control == CS.ControlHandshaking CS.HsCertificateVerifyVerified /\
      (match m.model_handshake.hs_keys.ks_server_handshake_traffic with
       | Some hs -> fin <> K.finished_verify_data hs.CS.traffic_secret (C.sha256 m.model_handshake.hs_transcript)
       | None -> True))
    (ensures ~(CS.legal_handshake_message m CL.Received (M.Finished fin))) =
  match m.model_handshake.hs_keys.ks_server_handshake_traffic with
  | Some hs ->
    if H.verify_finished hs.CS.traffic_secret (C.sha256 m.model_handshake.hs_transcript) fin then
      FStar.Seq.lemma_eq_elim fin (K.finished_verify_data hs.CS.traffic_secret (C.sha256 m.model_handshake.hs_transcript))
  | None -> ()

let chronology (b:N.limits) (good:N.agreement) (spliced:N.agreement{good <> spliced})
  : Lemma (
    let w = N.initial #unit b in
    let sent = N.record w 0 (Some (N.ProducedServerFinished good)) in
    let withheld = N.record sent 1 (Some (N.VerifiedServerFinished good)) in
    let wrong = N.record sent 2 (Some (N.VerifiedServerFinished spliced)) in
    let late = N.record wrong 3 (Some (N.ProducedServerFinished spliced)) in
    not withheld.bad /\ withheld.server_accepts == [] /\ N.accepted 1 withheld.events == Some good.app /\
    wrong.bad /\ late.bad /\ N.accepted 2 late.events == Some spliced.app) = ()

let repeat (m:C.digest32) : F.attacker =
  O.Call (F.Produce m) (fun v -> O.Call (F.Verify m v) (fun _ -> O.Ret ()))

let replay_is_not_forgery (m:C.digest32) (tag:C.digest32 -> C.digest32)
  : Lemma (F.run (repeat m) tag [] == D.Return false) = ()

// Transport-only fixture, NOT a TLS parser. Each drive consumes and emits at
// most one octet. The test deliberately injects bytes before either side sent.
let byte_kernel : N.kernel unit = {
  N.init=(fun _ -> ());
  drive=(fun r _ input cap _ ->
    let n = min 1 (min (B.length input) cap) in
    D.Return ({N.local'=(); consumed=n; emitted=B.take n input;
               outcome=N.Running; event=None} <: N.quantum unit r (B.length input) cap))
}

let injection (w:N.world unit) (b:N.limits) (i j:N.sid) (c:N.cell unit) (bytes:B.bytes)
  : Lemma (requires w.at i == Some c /\ c.live /\ i <> j /\ B.length bytes <= w.input_left)
    (ensures D.supported (N.step b byte_kernel w (N.Feed i bytes)) (fun next ->
      next.at j == w.at j /\ next.at i == Some {c with pending=B.append c.pending bytes} /\
      next.public_log == (N.Feed i bytes,N.Ok)::w.public_log)) = ()

let partial (w:N.world unit) (b:N.limits) (i:N.sid) (c:N.cell unit)
  : Lemma (requires w.at i == Some c /\ c.live /\ B.length c.pending == 2 /\
      w.output_left > 0 /\ w.work_left > 0)
    (ensures D.supported (N.step b byte_kernel w (N.Drive i 1 1)) (fun next ->
      next.at i == Some {c with pending=B.drop 1 c.pending} /\
      next.public_log == (N.Drive i 1 1,N.Output (B.take 1 c.pending) N.Running)::w.public_log)) =
  let first = B.take 1 c.pending in
  FStar.Seq.lemma_eq_intro (B.take 1 first) first
