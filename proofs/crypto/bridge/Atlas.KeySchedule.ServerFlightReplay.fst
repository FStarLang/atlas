module Atlas.KeySchedule.ServerFlightReplay

module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.ServerFlight
module Finite = Atlas.KeySchedule.Finite
module Write = Atlas.KeySchedule.WriteReplay
module L = FStar.List.Tot
module B = TLS13.Bytes
module S = Atlas.KeySchedule.Signing
module LT = TLS13.Impl.Server.LocalTrace
module RT = TLS13.Crypto.RandomTrace
module ST = TLS13.Impl.Server.Types
module Server = TLS13.Impl.Server
module Auth = TLS13.Impl.Server.Auth
module O = TLS13.Impl.ServerCredentials
module P = TLS13.Crypto.P256Signing
module SZ = FStar.SizeT
module ID = FStar.IndefiniteDescription
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module LP = FStar.List.Tot.Properties
module Send = TLS13.Impl.Server.Send
module C = TLS13.Crypto.Spec
module K = TLS13.Keys
module H = TLS13.Handshake.Spec
module Sem = TLS13.Wire.Semantics
module Seq = FStar.Seq
module W = TLS13.Wire.Spec
module Local = TLS13.Impl.Server.Driver.BufferedLocal

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

#push-options "--fuel 6"
let command_count chain signer capacity sample alg sequence hello traffic =
  match F.signing_result chain signer capacity sample hello with
  | None -> ()
  | Some _ -> ()
#pop-options

let concrete chain signer capacity sample alg sequence =
  let body (hello key:TLS.Types.bytes)
    : GTot (cmds:list Write.command{L.length cmds <= 5}) =
    if L.length key = 32 then (
      let result = commands chain signer capacity sample alg sequence
        (E.to_bytes hello) (E.to_bytes key) in
      command_count chain signer capacity sample alg sequence
        (E.to_bytes hello) (E.to_bytes key);
      result
    ) else [] in
  let table = Finite.tabulate2 16762 32 body [] in
  let f (hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
    : cmds:list Write.command{L.length cmds <= 5} =
    table hello (E.unbits traffic) in
  let law (hello:TLS.Types.bytes) (traffic:SSProve.Word.word 256)
    : Lemma (L.length hello <= 16762 ==>
        f hello traffic ==
          commands chain signer capacity sample alg sequence (E.to_bytes hello) (E.decode traffic)) =
    () in
  FStar.Classical.forall_intro (fun hello -> FStar.Classical.forall_intro (law hello));
  f

let bounded f write index initial hello traffic =
  Write.bounded write index initial (f hello traffic)

let concrete_readiness chain signer sample sequence =
  let flags (hello:TLS.Types.bytes) : GTot (phase -> Tot bool) =
    let bytes = E.to_bytes hello in
    let r0 = readiness chain signer sample sequence bytes 0 in
    let r1 = readiness chain signer sample sequence bytes 1 in
    let r2 = readiness chain signer sample sequence bytes 2 in
    let r3 = readiness chain signer sample sequence bytes 3 in
    let r4 = readiness chain signer sample sequence bytes 4 in
    fun position ->
      match position with
      | 0 -> r0
      | 1 -> r1
      | 2 -> r2
      | 3 -> r3
      | _ -> r4 in
  let f = Finite.tabulate #(phase -> Tot bool) 16762 flags (fun _ -> false) in
  let law (hello:TLS.Types.bytes) (position:phase)
    : Lemma (L.length hello <= 16762 ==>
        f hello position == readiness chain signer sample sequence (E.to_bytes hello) position) =
    match position with
    | 0 -> ()
    | 1 -> ()
    | 2 -> ()
    | 3 -> ()
    | _ -> () in
  FStar.Classical.forall_intro (fun hello -> FStar.Classical.forall_intro (law hello));
  f

let public_gate position state signature_length =
  match position with
  | 0 -> ()
  | 1 -> ()
  | 2 -> ()
  | 3 -> ()
  | _ -> ()

let scheduled position state action =
  match position with
  | 0 -> ()
  | 1 -> ()
  | 2 -> ()
  | 3 -> ()
  | _ -> ()

let next_kind position identity step =
  let chain = ID.indefinite_description_ghost B.bytes
    (fun chain -> ST.server_local_event_input_ready_with_credentials
      step.LT.before step.LT.kind B.empty chain identity) in
  if step.LT.kind = ST.LocalSendCertificateVerify then (
    let cv = Some?.v step.LT.before.CS.cs_model.CS.model_handshake.CS.hs_certificate_verify in
    assert (CS.legal_handshake_message step.LT.before.CS.cs_model CL.Sent (M.CertificateVerify cv))
  );
  match position with
  | 0 -> ()
  | 1 -> ()
  | 2 -> ()
  | 3 -> ()
  | _ -> ()

let recorded_gate position identity secret step =
  next_kind position identity step;
  match position with
  | 0 -> ()
  | 1 -> ()
  | 2 -> ()
  | 3 -> ()
  | _ -> ()

let signing_step chain identity secret signer hello sample step =
  let input = F.signing_input chain hello in
  assert (Auth.signing_input step.LT.before == input);
  assert (Server.local_transition_draws step.LT.before step.LT.after identity secret
    step.LT.kind step.LT.response step.LT.entropy);
  let result = ID.indefinite_description_ghost (option SZ.t)
    (fun result -> exists (output:B.bytes).
      O.signing_execution identity secret input 4096 output result step.LT.entropy /\
      Auth.signing_state step.LT.before step.LT.after identity output result /\
      step.LT.response.ST.status == (if Some? result then ST.StepOk else ST.IllegalTransition) /\
      SZ.v step.LT.response.ST.network_out_len == 0) in
  let output = ID.indefinite_description_ghost B.bytes
    (fun output -> O.signing_execution identity secret input 4096 output result step.LT.entropy /\
      Auth.signing_state step.LT.before step.LT.after identity output result) in
  S.execution_refines identity secret signer input 4096
    (O.observed_signature output result) step.LT.entropy;
  (match sample with
   | None -> ()
   | Some nonce ->
     (match signer.S.sign input nonce with
      | None -> ()
      | Some bytes -> P.successful identity secret input nonce bytes));
  Seq.append_empty_r step.LT.before.cs_wire_log.raw_received;
  Write.empty_matches step

private let local_response
  (step:LT.step{step.response.ST.status == ST.StepOk /\
    ST.server_local_event_end_to_end_correct step.before step.after step.response step.kind
      B.empty step.network step.application})
  : GTot (witness:(CS.conn_event & B.bytes & B.bytes){
      let (ev,sent,received) = witness in
      ST.legal_local_response step.before step.after step.response step.kind B.empty
        ev sent received step.network step.application}) =
  let ev = ID.indefinite_description_ghost CS.conn_event
    (fun ev -> exists (sent received:B.bytes).
      ST.legal_local_response step.LT.before step.LT.after step.LT.response step.LT.kind
        B.empty ev sent received step.LT.network step.LT.application) in
  let sent = ID.indefinite_description_ghost B.bytes
    (fun sent -> exists (received:B.bytes).
      ST.legal_local_response step.LT.before step.LT.after step.LT.response step.LT.kind
        B.empty ev sent received step.LT.network step.LT.application) in
  let received = ID.indefinite_description_ghost B.bytes
    (fun received ->
      ST.legal_local_response step.LT.before step.LT.after step.LT.response step.LT.kind
        B.empty ev sent received step.LT.network step.LT.application) in
  (ev,sent,received)

private let response_for_event
  (step:LT.step{step.response.ST.status == ST.StepOk /\
    ST.server_local_event_end_to_end_correct step.before step.after step.response step.kind
      B.empty step.network step.application})
  (expected:CS.conn_event{
    step.after.CS.cs_event_log == L.append step.before.CS.cs_event_log [expected]})
  : GTot (bytes:(B.bytes & B.bytes){
      ST.legal_local_response step.before step.after step.response step.kind B.empty
        expected (fst bytes) (snd bytes) step.network step.application}) =
  let (ev,sent,received) = local_response step in
  assert (step.LT.after.CS.cs_event_log == L.append step.LT.before.CS.cs_event_log [ev]);
  LP.append_inv_head step.LT.before.CS.cs_event_log [ev] [expected];
  (sent,received)

let sent_input_frame (before after:CS.connection_state) (message:M.tls_message)
  (sent received:B.bytes)
  : Lemma
      (requires CS.legal_connection_delta before
        {CS.delta_event=CS.ConnNetworkEvent {CL.message_direction=CL.Sent; CL.message_value=message};
         CS.delta_raw_sent=sent; CS.delta_raw_received=received} after)
      (ensures after.cs_wire_log.raw_received == before.cs_wire_log.raw_received)
  =
  assert (after.cs_wire_log.raw_received == B.append before.cs_wire_log.raw_received received);
  Seq.lemma_eq_elim received B.empty;
  Seq.lemma_eq_elim B.empty Seq.empty;
  Seq.append_empty_r before.cs_wire_log.raw_received;
  ()

let extensions_step identity secret epoch alg sequence traffic step =
  LT.flight_sent identity secret step;
  assert (Server.encrypted_extensions_produced step.LT.before step.LT.after
    step.LT.kind step.LT.response);
  let wire = ID.indefinite_description_ghost B.bytes
    (fun wire -> step.LT.after == CM.sent_encrypted_extensions_state step.LT.before [] wire) in
  let expected = CS.ConnNetworkEvent {
    CL.message_direction=CL.Sent; CL.message_value=M.TlsHandshake (M.EncryptedExtensions [])} in
  let (sent,received) = response_for_event step expected in
  sent_input_frame step.before step.after (M.TlsHandshake (M.EncryptedExtensions [])) sent received;
  Write.packet_matches epoch alg sequence traffic step (M.EncryptedExtensions []) sent received

let certificate_step chain identity secret epoch alg sequence traffic config step =
  LT.flight_sent identity secret step;
  assert (Server.certificate_produced step.LT.before step.LT.after step.LT.kind step.LT.response);
  let cert = Send.mk_cert_witness chain in
  let wire = ID.indefinite_description_ghost B.bytes
    (fun wire -> step.LT.after == CM.sent_certificate_state step.LT.before cert wire) in
  let expected = CS.ConnNetworkEvent {
    CL.message_direction=CL.Sent; CL.message_value=M.TlsHandshake (M.Certificate cert)} in
  let (sent,received) = response_for_event step expected in
  sent_input_frame step.before step.after (M.TlsHandshake (M.Certificate cert)) sent received;
  Write.packet_matches epoch alg sequence traffic step (M.Certificate cert) sent received

private let protected_continuity (before after:CS.connection_state) (message:M.handshake_msg)
  : Lemma
      (requires (M.CertificateVerify? message \/ M.Finished? message) /\
        before.cs_model.model_control == CS.ControlHandshaking CS.HsServerEncryptedFlightSent /\
        CS.step_handshake_message before.cs_model CL.Sent message == Some after.cs_model)
      (ensures transferred before after message /\
        after.cs_model.model_control ==
          CS.ControlHandshaking
            (if M.Finished? message then CS.HsServerFinishedSent else CS.HsServerEncryptedFlightSent))
=
  assert (transferred before after message /\
    after.cs_model.model_control ==
      CS.ControlHandshaking
        (if M.Finished? message then CS.HsServerFinishedSent else CS.HsServerEncryptedFlightSent))
  by (FStar.Tactics.norm [delta_only [
        `%transferred; `%retained; `%CS.step_handshake_message; `%CS.with_handshake_stage;
        `%CS.append_handshake_to_transcript; `%TLS13.Transcript.append]; iota; zeta];
      FStar.Tactics.smt ())

let verify_step signature identity secret epoch alg sequence traffic step =
  LT.flight_sent identity secret step;
  let (ev,sent,received) = local_response step in
  match ev with
  | CS.ConnNetworkEvent network ->
    (match network.CL.message_value with
     | M.TlsHandshake (M.CertificateVerify actual) ->
       assert (CS.legal_handshake_message step.LT.before.CS.cs_model CL.Sent
         (M.CertificateVerify actual));
       assert (actual == F.certificate_verify signature);
       protected_continuity step.LT.before step.LT.after (M.CertificateVerify actual);
       sent_input_frame step.before step.after (M.TlsHandshake (M.CertificateVerify actual)) sent received;
       Write.packet_matches epoch alg sequence traffic step (M.CertificateVerify actual) sent received
     | _ -> ())
  | _ -> ()

let finished_step identity secret epoch alg sequence traffic step =
  LT.flight_sent identity secret step;
  let (ev,sent,received) = local_response step in
  match ev with
  | CS.ConnNetworkEvent network ->
    (match network.CL.message_value with
     | M.TlsHandshake (M.Finished actual) ->
       assert (CS.legal_handshake_message step.LT.before.CS.cs_model CL.Sent (M.Finished actual));
       let digest = C.sha256 step.LT.before.CS.cs_model.CS.model_handshake.CS.hs_transcript in
       assert (H.verify_finished traffic digest actual);
       Seq.lemma_eq_elim (Sem.finished_verify_data actual) (K.finished_verify_data traffic digest);
       protected_continuity step.LT.before step.LT.after (M.Finished actual);
       sent_input_frame step.before step.after (M.TlsHandshake (M.Finished actual)) sent received;
       Write.packet_matches epoch alg sequence traffic step (M.Finished actual) sent received
     | _ -> ())
  | _ -> ()

let certificate_verify_phase (before after:CS.connection_state)
  (cv:TLS13.Wire.Generated.CertificateVerify.certificateVerify)
  : Lemma
      (requires at_phase 3 before /\
        CS.step_model before.cs_model
          (CS.ConnNetworkEvent { CL.message_direction=CL.Sent; CL.message_value=M.TlsHandshake (M.CertificateVerify cv) }) ==
            Some after.cs_model)
      (ensures at_phase 4 after)
  =
  assert (at_phase 4 after)
  by (FStar.Tactics.norm [delta_only [
        `%at_phase; `%CS.step_handshake_message; `%CS.with_handshake_stage;
        `%CS.append_handshake_to_transcript; `%TLS13.Transcript.append]; iota; zeta];
      FStar.Tactics.smt ())

let advance_phase position identity secret step =
  next_kind position identity step;
  match position with
  | 0 ->
    let wire = ID.indefinite_description_ghost B.bytes
      (fun wire -> step.LT.after == CM.sent_encrypted_extensions_state step.LT.before [] wire) in
    ()
  | 1 ->
    assert (Some? step.LT.before.CS.cs_model.CS.model_config.CS.config_server);
    let config = Some?.v step.LT.before.CS.cs_model.CS.model_config.CS.config_server in
    let wire = ID.indefinite_description_ghost B.bytes
      (fun wire -> step.LT.after == CM.sent_certificate_state step.LT.before
        (Send.mk_cert_witness config.CS.server_certificate_chain) wire) in
    ()
  | 2 ->
    let len = ID.indefinite_description_ghost SZ.t
      (fun len -> exists (output:B.bytes).
        Auth.signing_state step.LT.before step.LT.after identity output (Some len)) in
    let output = ID.indefinite_description_ghost B.bytes
      (fun output -> Auth.signing_state step.LT.before step.LT.after identity output (Some len)) in
    ()
  | _ ->
    let (ev,sent,received) = local_response step in
    match ev with
    | CS.ConnNetworkEvent network ->
      (match network.CL.message_value with
       | M.TlsHandshake (M.CertificateVerify cv) ->
         assert (position == 3);
         certificate_verify_phase step.LT.before step.LT.after cv
       | M.TlsHandshake (M.Finished finished) ->
         assert (position == 4);
         protected_continuity step.LT.before step.LT.after (M.Finished finished)
       | _ -> ())
    | _ -> ()

let rec prefix_phase position identity secret before after steps =
  match steps with
  | [] -> ()
  | step::rest ->
    if step.LT.response.ST.status = ST.StepOk then (
      advance_phase position identity secret step;
      prefix_phase (position+1) identity secret step.LT.after after rest
    )

let signing_prefix chain identity secret signer hello sample epoch alg sequence traffic config
    extensions certificate signing =
  assert (LT.ordered [certificate;signing]);
  next_kind 0 identity extensions;
  extensions_step identity secret epoch alg sequence traffic extensions;
  advance_phase 0 identity secret extensions;
  next_kind 1 identity certificate;
  certificate_step chain identity secret epoch alg (sequence+1) traffic config certificate;
  advance_phase 1 identity secret certificate;
  next_kind 2 identity signing;
  Seq.append_assoc hello (W.serialize_handshake (M.EncryptedExtensions []))
    (W.serialize_handshake (M.Certificate (Send.mk_cert_witness chain)));
  signing_step chain identity secret signer hello sample signing;
  if Some? (F.signing_result chain signer 4096 sample hello) then
    advance_phase 2 identity secret signing

let flight_packets chain identity secret signer hello sample epoch alg sequence traffic config
    extensions certificate signing rest =
  assert (Write.server_packets [] [])
  by (FStar.Tactics.norm [delta_only [`%Write.server_packets]; iota; zeta];
      FStar.Tactics.smt ());
  signing_prefix chain identity secret signer hello sample epoch alg sequence traffic config
    extensions certificate signing;
  let ee = Write.packet_command alg sequence traffic (M.EncryptedExtensions []) in
  let cert = Write.packet_command alg (sequence+1) traffic (M.Certificate (Send.mk_cert_witness chain)) in
  match F.signing_result chain signer 4096 sample hello, rest with
  | None, [] ->
    let sign = {Write.wire=[]; Write.successful=false} in
    Write.packets_cons sign signing [] [];
    Write.packets_cons cert certificate [sign] [signing];
    Write.packets_cons ee extensions [cert;sign] [certificate;signing]
  | Some signature, [verify;finished] ->
    reveal_opaque (`%completed_state) completed_state;
    next_kind 3 identity verify;
    verify_step signature identity secret epoch alg (sequence+2) traffic verify;
    advance_phase 3 identity secret verify;
    next_kind 4 identity finished;
    Seq.append_assoc hello (F.unsigned chain)
      (W.serialize_handshake (M.CertificateVerify (F.certificate_verify signature)));
    assert (finished.LT.before.CS.cs_model.CS.model_handshake.CS.hs_transcript ==
      B.append hello (F.suffix chain signature));
    finished_step identity secret epoch alg (sequence+3) traffic finished;
    let sign = {Write.wire=[]; Write.successful=true} in
    let cv = Write.packet_command alg (sequence+2) traffic
      (M.CertificateVerify (F.certificate_verify signature)) in
    let fin = Write.packet_command alg (sequence+3) traffic
      (M.Finished (K.finished_verify_data traffic (C.sha256 (B.append hello (F.suffix chain signature))))) in
    Write.packets_cons fin finished [] [];
    Write.packets_cons cv verify [fin] [finished];
    Write.packets_cons sign signing [cv;fin] [verify;finished];
    Write.packets_cons cert certificate [sign;cv;fin] [signing;verify;finished];
    Write.packets_cons ee extensions [cert;sign;cv;fin] [certificate;signing;verify;finished]
  | _, _ -> ()

let signing_source (identity secret:B.bytes) (sample:option S.nonce)
  (extensions certificate signing:LT.step) (rest:list LT.step) (after:CS.connection_state)
  : Lemma
      (requires LT.follows identity secret extensions.before after (extensions::certificate::signing::rest) /\
        LT.successful (extensions::certificate::signing::rest) /\
        prefix_inputs sample (extensions::certificate::signing::rest) /\ at_phase 0 extensions.before)
      (ensures LT.valid identity secret extensions /\ LT.valid identity secret certificate /\
        LT.valid identity secret signing /\ LT.ordered [extensions;certificate;signing] /\
        certificate.before == extensions.after /\ signing.before == certificate.after /\
        signing.response.ST.status == ST.StepOk /\
        signing.entropy == [{RT.width=32; RT.value=sample}] /\
        LT.follows identity secret signing.after after rest)
  =
    assert (LT.follows identity secret certificate.LT.before after (certificate::signing::rest));
    assert (LT.follows identity secret signing.LT.before after (signing::rest));
    assert (LT.successful (certificate::signing::rest));
    assert (LT.successful (signing::rest));
    assert (prefix_inputs sample (certificate::signing::rest));
    assert (prefix_inputs sample (signing::rest));
    assert (LT.ordered [signing]);
    assert (LT.ordered [certificate;signing]);
    assert (LT.ordered [extensions;certificate;signing]);
    advance_phase 0 identity secret extensions;
    advance_phase 1 identity secret certificate;
    next_kind 2 identity signing

let length_three (first second third:LT.step) (rest:list LT.step)
  : Lemma (L.length (first::second::third::rest) == 3 + L.length rest)
  =
  assert (L.length (third::rest) == 1 + L.length rest);
  assert (L.length (second::third::rest) == 2 + L.length rest)

let completed_shape (steps:list LT.step)
  : Lemma
      (requires L.length steps == 3 \/ L.length steps == 5)
      (ensures (match steps with | [_;_;_] | [_;_;_;_;_] -> True | _ -> False))
  =
  assert (L.length ([] <: list LT.step) == 0);
  match steps with
  | [] -> ()
  | [_] -> ()
  | [_;_] -> ()
  | first::second::third::rest ->
    length_three first second third rest;
    (match rest with
     | [] -> ()
     | [_] -> ()
     | [_;_] -> ()
     | fourth::fifth::sixth::tail ->
       length_three fourth fifth sixth tail)

let completed_journal chain identity secret signer hello sample epoch alg sequence traffic config before after steps =
  command_count chain signer 4096 sample alg sequence hello traffic;
  completed_shape steps;
  match steps with
  | [extensions;certificate;signing] ->
    length_three extensions certificate signing [];
    assert (F.signing_result chain signer 4096 sample hello == None);
    signing_source identity secret sample extensions certificate signing [] after;
    signing_prefix chain identity secret signer hello sample epoch alg sequence traffic config
      extensions certificate signing
  | [extensions;certificate;signing;verify;finished] ->
    length_three extensions certificate signing [verify;finished];
    assert (L.length steps == 5);
    signing_source identity secret sample extensions certificate signing [verify;finished] after;
    assert (LT.follows identity secret verify.LT.before after [verify;finished]);
    assert (LT.follows identity secret finished.LT.before after [finished]);
    flight_packets chain identity secret signer hello sample epoch alg sequence traffic config
      extensions certificate signing [verify;finished]
  | _ -> ()

private let last_step (head:LT.step) (tail:list LT.step)
  : Lemma (requires L.length (head::tail) <= 1) (ensures tail == []) =
  match tail with
  | [] -> ()
  | _::_ -> ()

private let signed_tail_packets (signature:F.signature) (identity secret:B.bytes)
  (epoch:TLS13.Record.Spec.epoch) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret)
  (prefix:B.bytes) (before after:CS.connection_state) (steps:list LT.step)
  : Lemma
      (requires LT.follows identity secret before after steps /\ L.length steps <= 2 /\
        at_phase 3 before /\
        before.cs_model.model_record.record_write ==
          Atlas.KeySchedule.Records.traffic_state epoch alg sequence traffic /\
        before.cs_model.model_handshake.hs_certificate_verify == Some (F.certificate_verify signature) /\
        before.cs_model.model_handshake.hs_transcript == prefix /\
        before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
          Some (CS.traffic_key_material_for_secret alg traffic))
      (ensures Write.server_packets
        (Write.prefix (L.length steps)
          [Write.packet_command alg sequence traffic (M.CertificateVerify (F.certificate_verify signature));
           Write.packet_command alg (sequence+1) traffic
             (M.Finished (K.finished_verify_data traffic
               (C.sha256 (B.append prefix
                 (W.serialize_handshake (M.CertificateVerify (F.certificate_verify signature)))))))])
        steps)
=
  let cv = Write.packet_command alg sequence traffic (M.CertificateVerify (F.certificate_verify signature)) in
  let fin = Write.packet_command alg (sequence+1) traffic
    (M.Finished (K.finished_verify_data traffic
      (C.sha256 (B.append prefix
        (W.serialize_handshake (M.CertificateVerify (F.certificate_verify signature))))))) in
  match steps with
  | [] -> Write.prefix_packets_nil [cv;fin]
  | verify::tail ->
    assert (L.length tail <= 1);
    next_kind 3 identity verify;
    verify_step signature identity secret epoch alg sequence traffic verify;
    (match tail with
     | [] -> Write.prefix_packets_nil [fin]
     | finished::rest ->
       last_step finished rest;
       advance_phase 3 identity secret verify;
       next_kind 4 identity finished;
       finished_step identity secret epoch alg (sequence+1) traffic finished;
       Write.prefix_packets_nil [];
       Write.prefix_packets_cons fin finished [] []);
    Write.prefix_packets_cons cv verify [fin] tail

private let signing_nonce (identity secret:B.bytes)
  (step:LT.step{C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
    LT.valid identity secret step /\ step.kind == ST.LocalSignCertificateVerify})
  : GTot (sample:option S.nonce{
      step.entropy == [{TLS13.Crypto.RandomTrace.width=32; TLS13.Crypto.RandomTrace.value=sample}]})
=
  let result = ID.indefinite_description_ghost (option SZ.t)
    (fun result -> exists (output:B.bytes).
      O.signing_execution identity secret (Auth.signing_input step.LT.before)
        4096 output result step.LT.entropy) in
  let output = ID.indefinite_description_ghost B.bytes
    (fun output -> O.signing_execution identity secret (Auth.signing_input step.LT.before)
      4096 output result step.LT.entropy) in
  assert (P.execution identity secret (Auth.signing_input step.LT.before) 4096
    (O.observed_signature output result) step.LT.entropy);
  match step.LT.entropy with
  | [event] -> event.TLS13.Crypto.RandomTrace.value
  | _ -> None

private let rec after_signing_inputs (position:phase{3 <= position}) (identity secret:B.bytes)
  (before after:CS.connection_state) (steps:list LT.step) (sample:option S.nonce)
  : Lemma
      (requires at_phase position before /\ LT.follows identity secret before after steps /\
        LT.ordered steps /\ position + L.length steps <= 5)
      (ensures prefix_inputs sample steps)
      (decreases steps)
=
  match steps with
  | [] -> ()
  | step::rest ->
    next_kind position identity step;
    match rest with
    | [] -> ()
    | _::_ ->
      advance_phase position identity secret step;
      after_signing_inputs (position+1) identity secret step.LT.after after rest sample

let rec recorded_sample position identity secret before after steps =
  match steps with
  | [] -> None
  | step::rest ->
    next_kind position identity step;
    if position = 2 then (
      let sample = signing_nonce identity secret step in
      (match rest with
       | [] -> ()
       | _::_ ->
         advance_phase position identity secret step;
         after_signing_inputs 3 identity secret step.LT.after after rest sample);
      sample
    ) else (
      match rest with
      | [] -> None
      | _::_ ->
        advance_phase position identity secret step;
        recorded_sample (position+1) identity secret step.LT.after after rest
    )

let flight_prefix_packets chain identity secret signer hello sample epoch alg sequence traffic config
    before after steps =
  assert (Write.server_packets [] [])
  by (FStar.Tactics.norm [delta_only [`%Write.server_packets]; iota; zeta];
      FStar.Tactics.smt ());
  let cmds = commands chain signer 4096 sample alg sequence hello traffic in
  let ee = Write.packet_command alg sequence traffic (M.EncryptedExtensions []) in
  let cert = Write.packet_command alg (sequence+1) traffic (M.Certificate (Send.mk_cert_witness chain)) in
  let signed_commands = L.tl (L.tl cmds) in
  assert (cmds == ee::cert::signed_commands);
  (match steps with
  | [] -> Write.prefix_packets_nil cmds
  | extensions::certificate_tail ->
    assert (L.length certificate_tail <= 4);
    assert (LT.follows identity secret extensions.LT.after after certificate_tail);
    assert (LT.ordered certificate_tail /\ prefix_inputs sample certificate_tail);
    next_kind 0 identity extensions;
    extensions_step identity secret epoch alg sequence traffic extensions;
    advance_phase 0 identity secret extensions;
    (match certificate_tail with
     | [] -> Write.prefix_packets_nil (cert::signed_commands)
     | certificate::signing_tail ->
       assert (L.length signing_tail <= 3);
       assert (LT.follows identity secret certificate.LT.after after signing_tail);
       assert (LT.ordered signing_tail /\ prefix_inputs sample signing_tail);
       next_kind 1 identity certificate;
       certificate_step chain identity secret epoch alg (sequence+1) traffic config certificate;
       advance_phase 1 identity secret certificate;
       (match signing_tail with
        | [] -> Write.prefix_packets_nil signed_commands
        | signing::verify_tail ->
          assert (L.length verify_tail <= 2);
          assert (LT.follows identity secret signing.LT.after after verify_tail);
          assert (LT.ordered verify_tail /\ prefix_inputs sample verify_tail);
          next_kind 2 identity signing;
          Seq.append_assoc hello (W.serialize_handshake (M.EncryptedExtensions []))
            (W.serialize_handshake (M.Certificate (Send.mk_cert_witness chain)));
          signing_step chain identity secret signer hello sample signing;
          (match F.signing_result chain signer 4096 sample hello with
           | None ->
             assert (verify_tail == []);
             Write.prefix_packets_cons {Write.wire=[]; Write.successful=false} signing [] []
           | Some signature ->
             advance_phase 2 identity secret signing;
             let sign = {Write.wire=[]; Write.successful=true} in
             let cv = Write.packet_command alg (sequence+2) traffic
               (M.CertificateVerify (F.certificate_verify signature)) in
             let fin = Write.packet_command alg (sequence+3) traffic
               (M.Finished (K.finished_verify_data traffic
                 (C.sha256 (B.append hello (F.suffix chain signature))))) in
             signed_tail_packets signature identity secret epoch alg (sequence+2) traffic
               (B.append hello (F.unsigned chain)) signing.LT.after after verify_tail;
             Seq.append_assoc hello (F.unsigned chain)
               (W.serialize_handshake (M.CertificateVerify (F.certificate_verify signature)));
             Write.prefix_packets_cons sign signing [cv;fin] verify_tail));
       Write.prefix_packets_cons cert certificate signed_commands signing_tail);
    Write.prefix_packets_cons ee extensions (cert::signed_commands) certificate_tail)

private let phase_state (chain:F.chain) (signer:S.functions) (sample:option S.nonce)
  (epoch:TLS13.Record.Spec.epoch) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret)
  (hello:B.bytes) (config:CS.server_config) (position:phase) (state:CS.connection_state)
  : GTot prop =
  at_phase position state /\
  state.cs_model.model_config.config_server == Some config /\
  config.server_certificate_chain == chain /\
  state.cs_model.model_record.record_write ==
    Atlas.KeySchedule.Records.traffic_state epoch alg
      (sequence + (if position <= 2 then position else position-1)) traffic /\
  state.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
    Some (CS.traffic_key_material_for_secret alg traffic) /\
  (match position with
   | 0 -> state.cs_model.model_handshake.hs_transcript == hello
   | 1 -> state.cs_model.model_handshake.hs_transcript ==
       B.append hello (W.serialize_handshake (M.EncryptedExtensions []))
   | 2 -> state.cs_model.model_handshake.hs_transcript == B.append hello (F.unsigned chain)
   | _ ->
     match F.signing_result chain signer 4096 sample hello with
     | None -> False
     | Some signature ->
       (position == 3 ==>
         state.cs_model.model_handshake.hs_certificate_verify == Some (F.certificate_verify signature)) /\
       state.cs_model.model_handshake.hs_transcript ==
         B.append hello (if position = 3 then F.unsigned chain else F.suffix chain signature))

private let phase_readiness chain signer sample epoch alg sequence traffic hello config position state
  : Lemma
      (requires phase_state chain signer sample epoch alg sequence traffic hello config position state)
      (ensures
        (phase_gate position state <==> readiness chain signer sample sequence hello position) /\
        (TLS13.Impl.Server.Schedule.flight_available state <==>
          readiness chain signer sample sequence hello position))
=
  match position with
  | 0 -> public_gate 0 state 0
  | 1 -> public_gate 1 state 0
  | 2 -> public_gate 2 state 0
  | _ ->
    match F.signing_result chain signer 4096 sample hello with
    | None -> ()
    | Some signature -> public_gate position state (B.length signature)

private let phase_progress (chain:F.chain) (identity secret:B.bytes)
  (signer:S.functions{S.realizes identity secret signer}) (sample:option S.nonce)
  (epoch:TLS13.Record.Spec.epoch) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret)
  (hello:B.bytes) (config:CS.server_config) (position:phase{position < 4}) (step:LT.step)
  : Lemma
      (requires C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        phase_state chain signer sample epoch alg sequence traffic hello config position step.before /\
        LT.valid identity secret step /\ prefix_inputs sample [step] /\ step.response.ST.status == ST.StepOk)
      (ensures phase_state chain signer sample epoch alg sequence traffic hello config (position+1) step.after)
=
  next_kind position identity step;
  advance_phase position identity secret step;
  match position with
  | 0 -> extensions_step identity secret epoch alg sequence traffic step
  | 1 ->
    certificate_step chain identity secret epoch alg (sequence+1) traffic config step;
    Seq.append_assoc hello (W.serialize_handshake (M.EncryptedExtensions []))
      (W.serialize_handshake (M.Certificate (Send.mk_cert_witness chain)))
  | 2 -> signing_step chain identity secret signer hello sample step
  | _ ->
    match F.signing_result chain signer 4096 sample hello with
    | None -> ()
    | Some signature ->
      verify_step signature identity secret epoch alg (sequence+2) traffic step;
      Seq.append_assoc hello (F.unsigned chain)
        (W.serialize_handshake (M.CertificateVerify (F.certificate_verify signature)))

private let rec prefix_gates (chain:F.chain) (identity secret:B.bytes)
  (signer:S.functions{S.realizes identity secret signer}) (sample:option S.nonce)
  (epoch:TLS13.Record.Spec.epoch) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret)
  (hello:B.bytes{B.length hello <= 16762}) (config:CS.server_config)
  (position:phase) (before after:CS.connection_state) (steps:list LT.step)
  (gates:readiness_builder{realizes_readiness chain signer sample sequence gates}) (base:nat)
  : Lemma
      (requires C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        phase_state chain signer sample epoch alg sequence traffic hello config position before /\
        LT.follows identity secret before after steps /\ LT.ordered steps /\
        prefix_inputs sample steps /\ position + L.length steps <= 5)
      (ensures Write.server_gates (ready_at gates (E.from_bytes hello) base) (base+position) steps /\
        LT.draws steps ==
          (if position <= 2 && 2 < position + L.length steps then
             [{TLS13.Crypto.RandomTrace.width=32; TLS13.Crypto.RandomTrace.value=sample}]
           else []) /\
        (LT.successful steps /\ position + L.length steps < 5 ==>
          phase_state chain signer sample epoch alg sequence traffic hello config
            (position + L.length steps) after))
      (decreases steps)
=
  E.bytes_inverse hello;
  match steps with
  | [] -> ()
  | step::rest ->
    next_kind position identity step;
    assert (Server.local_event_draws step.LT.kind step.LT.response step.LT.entropy);
    recorded_gate position identity secret step;
    phase_readiness chain signer sample epoch alg sequence traffic hello config position before;
    assert (ready_at gates (E.from_bytes hello) base (base+position));
    if step.LT.response.ST.status = ST.StepOk && position < 4 then (
      phase_progress chain identity secret signer sample epoch alg sequence traffic hello config position step;
      prefix_gates chain identity secret signer sample epoch alg sequence traffic hello config
        (position+1) step.LT.after after rest gates base
    ) else (
      if position = 4 then last_step step rest;
      assert (rest == [])
    )

private let phase_supported (position:phase) (state:CS.connection_state)
  : Lemma (requires at_phase position state) (ensures not (Local.unsupported state))
=
  if Local.unsupported state then (
    let action = ID.indefinite_description_ghost ST.next_local_action
      (fun action -> ST.next_local_action_sound state action /\
        TLS13.Impl.Server.Schedule.flight_decision state action /\
        action.ST.next_local_ready /\ not (Local.supported_kind action.ST.next_local_kind)) in
    scheduled position state action;
    match position with
    | 0 -> ()
    | 1 -> ()
    | 2 -> ()
    | 3 -> ()
    | _ -> ()
  )

let flight_prefix_readiness chain identity secret signer hello sample epoch alg sequence traffic config
    before after steps gates base =
  prefix_gates chain identity secret signer sample epoch alg sequence traffic hello config
    0 before after steps gates base;
  if LT.successful steps && L.length steps < 5 then (
    phase_readiness chain signer sample epoch alg sequence traffic hello config (L.length steps) after;
    phase_supported (L.length steps) after
  );
  E.bytes_inverse hello

private let bounded_readiness (chain:F.chain) (signer:S.functions) (sample:option S.nonce)
  (hello:B.bytes{B.length hello <= 16762}) (position:phase)
  : Lemma
      (requires position >= 3 ==> Some? (F.signing_result chain signer 4096 sample hello))
      (ensures readiness chain signer sample 0 hello position)
=
  F.unsigned_length chain;
  match position with
  | 0 -> ()
  | 1 -> ()
  | 2 -> ()
  | _ ->
    match F.signing_result chain signer 4096 sample hello with
    | None -> ()
    | Some signature -> F.length chain signature

let prefix_available chain identity secret signer hello epoch alg traffic config before after steps =
  let sample = recorded_sample 0 identity secret before after steps in
  let gates = concrete_readiness chain signer sample 0 in
  prefix_gates chain identity secret signer sample epoch alg 0 traffic hello config
    0 before after steps gates 0;
  bounded_readiness chain signer sample hello (L.length steps);
  phase_readiness chain signer sample epoch alg 0 traffic hello config (L.length steps) after;
  phase_supported (L.length steps) after

let prefix_journal chain identity secret signer hello sample epoch alg sequence traffic
    config before after steps f fuel write index initial =
  flight_prefix_packets chain identity secret signer hello sample epoch alg sequence traffic
    config before after steps;
  let cmds = commands chain signer 4096 sample alg sequence hello traffic in
  Write.couple_prefix fuel write index initial cmds steps;
  Write.server_bounded_journal fuel write index initial cmds steps;
  E.bytes_inverse hello;
  E.decode_encode traffic

let stopped position identity secret before after fuel steps signature_length =
  public_gate position after signature_length;
  match position with
  | 0 -> ()
  | 1 -> ()
  | 2 -> ()
  | 3 -> ()
  | _ -> ()

let checked_prefix_journal chain identity secret signer hello sample epoch alg sequence traffic
    config before after steps f gates fuel last write index initial =
  flight_prefix_packets chain identity secret signer hello sample epoch alg sequence traffic
    config before after steps;
  flight_prefix_readiness chain identity secret signer hello sample epoch alg sequence traffic
    config before after steps gates index;
  let cmds = commands chain signer 4096 sample alg sequence hello traffic in
  let ready = ready_at gates (E.from_bytes hello) index in
  let terminal = prefix_status fuel (L.length cmds) steps in
  Write.packets_length (Write.prefix (L.length steps) cmds) steps;
  Write.prefix_length (L.length steps) cmds;
  command_count chain signer 4096 sample alg sequence hello traffic;
  assert (L.length steps <= L.length cmds);
  assert (Write.checked_stop fuel ready index cmds steps terminal);
  Write.couple_checked fuel ready write index initial cmds steps terminal;
  Write.server_checked_journal fuel ready write index initial cmds steps terminal;
  E.bytes_inverse hello;
  E.decode_encode traffic
