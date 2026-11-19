module Atlas.KeySchedule.ClientAuthenticationLocal

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module Client = TLS13.Impl.Client
module HT = TLS13.Impl.Client.HandshakeTrace
module Receive = Atlas.KeySchedule.ClientReceive
module Input = Atlas.KeySchedule.ClientInput
module Auth = Atlas.KeySchedule.ClientAuthenticationInput
module Certificate = Atlas.KeySchedule.ClientCertificate
module Signature = Atlas.KeySchedule.ClientSignature
module Flight = Atlas.KeySchedule.ClientFinished
module SZ = FStar.SizeT
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

private let certificate_guard (before:CS.connection_state) (network_len:nat)
  : Lemma
      (Client.local_action_enabled before network_len 0 CT.LocalValidateCertificate <==>
        certificate_ready (Input.structural before))
  = ()

private let selection (step:HT.step)
  : Lemma
      (requires HT.valid step /\ HT.Local? step.action /\ receiving step.before)
      (ensures
        (match step.action with
         | HT.Local local _ _ ->
           select (Receive.project step.before) (Auth.project step.before) ==
             (if local.ready_local_action.next_local_ready
              then Some local.ready_local_action.next_local_kind else None)
         | _ -> False))
  =
  Flight.receiving_local step;
  Signature.guard step.before;
  match step.action with
  | HT.Local local network _ ->
    certificate_guard step.before (B.length network);
    if certificate_ready (Input.structural step.before) then ()
    else if Signature.ready (Input.structural step.before)
      step.before.cs_model.model_handshake.hs_certificate_verify_verified then ()
    else if local.ready_local_action.next_local_ready then (
      match local.ready_local_action.next_local_kind with
      | CT.LocalValidateCertificate -> false_elim ()
      | CT.LocalVerifyCertificateSignature -> false_elim ()
      | _ ->
        assert (local.ready_local_processed);
        false_elim ()
    )
  | _ -> false_elim ()

private let zero_write (written requested:SZ.t)
  : Lemma
      (requires requested == 0sz /\ SZ.v written <= SZ.v requested)
      (ensures written == 0sz)
  = assert_norm (SZ.v 0sz == 0)

let complete step =
  Flight.receiving_local step;
  match step.action with
  | HT.Local local _ _ ->
    if local.ready_local_processed then (
      assert (local.ready_local_resp.network_out_len == 0sz);
      zero_write local.ready_local_written local.ready_local_resp.network_out_len;
      Seq.append_empty_r step.before.cs_wire_log.raw_sent;
      Seq.lemma_eq_elim (B.append step.before.cs_wire_log.raw_sent B.empty) step.before.cs_wire_log.raw_sent
    )
  | _ -> false_elim ()

let idle hostname certificate signature step =
  selection step;
  complete step;
  match step.HT.action with
  | HT.Local local _ _ -> assert (not local.ready_local_processed)
  | _ -> false_elim ()

let actual hostname anchors time capacity certificate key_limit input_limit signature_limit signature step =
  selection step;
  complete step;
  match step.HT.action with
  | HT.Local local _ _ ->
    if certificate_ready (Input.structural step.before) then (
      Auth.certificate_scope_selected step;
      Auth.selected_certificate Certificate.wire_bound Certificate.wire_bound
        hostname anchors time capacity certificate step
    ) else if Signature.ready (Input.structural step.before)
      step.before.cs_model.model_handshake.hs_certificate_verify_verified then
      Auth.selected key_limit input_limit signature_limit signature step
    else (
      assert (not local.ready_local_action.next_local_ready);
      assert (not local.ready_local_processed)
    )
  | _ -> false_elim ()

let consistent hostname certificate signature public auth =
  if certificate_ready public.Receive.metadata then
    Auth.consistent_certificate hostname auth (Auth.certificate_decision certificate auth)
  else if Signature.ready public.Receive.metadata auth.Auth.signature_verified then
    Auth.consistent_signature auth (Auth.signature_decision signature auth)
