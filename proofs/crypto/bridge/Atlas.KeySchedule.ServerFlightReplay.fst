module Atlas.KeySchedule.ServerFlightReplay

module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.ServerFlight
module Finite = Atlas.KeySchedule.Finite
module Write = Atlas.KeySchedule.WriteReplay
module L = FStar.List.Tot
module B = TLS13.Bytes
module S = Atlas.KeySchedule.Signing
module LT = TLS13.Impl.Server.LocalTrace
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

let extensions_step identity secret epoch alg sequence traffic step =
  assert (Server.encrypted_extensions_produced step.LT.before step.LT.after
    step.LT.kind step.LT.response);
  let wire = ID.indefinite_description_ghost B.bytes
    (fun wire -> step.LT.after == CM.sent_encrypted_extensions_state step.LT.before [] wire) in
  let expected = CS.ConnNetworkEvent {
    CL.message_direction=CL.Sent; CL.message_value=M.TlsHandshake (M.EncryptedExtensions [])} in
  let (sent,received) = response_for_event step expected in
  Write.packet_matches epoch alg sequence traffic step (M.EncryptedExtensions []) sent received

let certificate_step chain identity secret epoch alg sequence traffic config step =
  assert (Server.certificate_produced step.LT.before step.LT.after step.LT.kind step.LT.response);
  let cert = Send.mk_cert_witness chain in
  let wire = ID.indefinite_description_ghost B.bytes
    (fun wire -> step.LT.after == CM.sent_certificate_state step.LT.before cert wire) in
  let expected = CS.ConnNetworkEvent {
    CL.message_direction=CL.Sent; CL.message_value=M.TlsHandshake (M.Certificate cert)} in
  let (sent,received) = response_for_event step expected in
  Write.packet_matches epoch alg sequence traffic step (M.Certificate cert) sent received

let verify_step signature identity secret epoch alg sequence traffic step =
  let (ev,sent,received) = local_response step in
  match ev with
  | CS.ConnNetworkEvent network ->
    (match network.CL.message_value with
     | M.TlsHandshake (M.CertificateVerify actual) ->
       assert (CS.legal_handshake_message step.LT.before.CS.cs_model CL.Sent
         (M.CertificateVerify actual));
       assert (actual == F.certificate_verify signature);
       Write.packet_matches epoch alg sequence traffic step (M.CertificateVerify actual) sent received
     | _ -> ())
  | _ -> ()

let finished_step identity secret epoch alg sequence traffic step =
  let (ev,sent,received) = local_response step in
  match ev with
  | CS.ConnNetworkEvent network ->
    (match network.CL.message_value with
     | M.TlsHandshake (M.Finished actual) ->
       assert (CS.legal_handshake_message step.LT.before.CS.cs_model CL.Sent (M.Finished actual));
       let digest = C.sha256 step.LT.before.CS.cs_model.CS.model_handshake.CS.hs_transcript in
       assert (H.verify_finished traffic digest actual);
       Seq.lemma_eq_elim (Sem.finished_verify_data actual) (K.finished_verify_data traffic digest);
       Write.packet_matches epoch alg sequence traffic step (M.Finished actual) sent received
     | _ -> ())
  | _ -> ()
