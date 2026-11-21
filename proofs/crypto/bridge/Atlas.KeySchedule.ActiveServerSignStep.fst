module Atlas.KeySchedule.ActiveServerSignStep

open FStar.Real

module N = Atlas.KeySchedule.ActiveHandshake
module A = Atlas.KeySchedule.ActivePrefix
module P = Atlas.KeySchedule.ActiveCredentialProjection
module Instr = Atlas.KeySchedule.ActiveCredentialProgram
module Call = Atlas.KeySchedule.ActiveSigningCall
module J = Atlas.KeySchedule.ActiveServerJournal
module S = Atlas.KeySchedule.Signing
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module ST = TLS13.Impl.Server.Types
module LT = TLS13.Impl.Server.LocalTrace
module SA = TLS13.Impl.Server.Auth
module O = TLS13.Impl.ServerCredentials
module CV = TLS13.Wire.Generated.CertificateVerify
module RT = TLS13.Crypto.RandomTrace
module SZ = FStar.SizeT
module D = SSProve.Distribution
module Q = SSProve.QueryBound
module Code = SSProve.Oracle
module U = Atlas.KeySchedule.ActiveCredentialUnion
module V = Atlas.KeySchedule.ClientSignature

type update = {
  status:ST.server_status;
  cv:option CV.certificateVerify;
  attempted:N.signing_attempt;
  draws:N.rng_history
}

let resume (t:B.bytes) (reply:Call.reply) : option update =
  let ok,signature = reply in
  let attempted = {N.transcript=t;result=signature} in
  let draws = [(32,ok)] in
  match signature with
  | None -> Some {status=ST.IllegalTransition;cv=None;attempted;draws}
  | Some bytes ->
    if not ok || B.length bytes > 4096 then None else
    Some {status=ST.StepOk;cv=Some {CV.algorithm=TLS13.Types.Ecdsa_secp256r1_sha256;signature=bytes};attempted;draws}

let state (before:CS.connection_state) (e:update) : GTot CS.connection_state =
  match e.cv with | None -> CM.local_fail_state before CM.tls_unexpected_message_error
  | Some cv -> CM.signed_certificate_verify_state before cv

let instruction (#n:nat) (#count:pos) (i:P.index count) (t:A.transcript n) (failure:D.weight)
  (next:option update -> Instr.program n count) : Instr.program n count =
  Code.Call (Instr.Attempt i t failure) (fun reply -> next (resume t reply))

let bounded (#n:nat) (#count:pos) (i:P.index count) (t:A.transcript n) (failure:D.weight)
  (next:option update -> Instr.program n count) (q:nat)
  : Lemma (requires forall x. Q.bounded (next x) q)
    (ensures Q.bounded (instruction i t failure next) (q+1)) = ()

let online (#n:nat) (#count:pos) (creds:U.provisioning count) (i:P.index count) (t:A.transcript n)
  (input:A.cv_input n) (verify:V.verifier) (w:D.weight) (st:U.state n count) (next:option update -> Instr.program n count)
  (test:U.state n count -> Tot real)
  : Lemma (let p = instruction i t w next in
    D.expect (U.run (U.oracle creds) (U.key creds) input (U.public creds) verify (Instr.compile p) st) test ==
    D.expect (Instr.play creds input verify p st) test) =
  Instr.exact creds input verify (instruction i t w next) st test

let native (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (s:LT.step{LT.valid c.identity c.scalar s /\ s.kind == ST.LocalSignCertificateVerify})
  : Lemma (let t = s.before.cs_model.model_handshake.hs_transcript in
    match s.entropy with
    | [event] -> event.width == 32 /\
      (if event.width = 32 then
        let reply = Call.observed f (A.input_spec t) event.value in
        match resume t reply with
        | None -> False
        | Some e -> state s.before e == s.after /\ e.status == s.response.status /\
          RT.public_history s.entropy == e.draws /\ s.written == 0sz /\
          J.receipt_of c f s == Some (J.Attempt t e.attempted.result s.entropy)
       else False)
    | _ -> False) =
  let t = s.before.cs_model.model_handshake.hs_transcript in
  assert (SA.signing_input s.before == A.input_spec t);
  eliminate exists (len:option SZ.t) (output:B.bytes).
    O.signing_execution c.identity c.scalar (SA.signing_input s.before) 4096 output len s.entropy /\
    SA.signing_state s.before s.after c.identity output len /\ B.length output == 4096 /\
    (forall k. len == Some k ==> SZ.v k <= 4096) /\
    s.response.status == (if Some? len then ST.StepOk else ST.IllegalTransition) /\
    SZ.v s.response.network_out_len == 0 /\ SZ.v s.response.app_out_len == 0
  with (
    let sigopt = O.observed_signature output len in
    S.execution_refines c.identity c.scalar f (A.input_spec t) 4096 sigopt s.entropy;
    match s.entropy,J.receipt_of c f s with
    | [ev],Some (J.Attempt _ sig2 _) ->
      assert (ev.RT.width == 32);
      (match ev.RT.value with | None | Some _ -> assert (sigopt == sig2));
      (match len with | None -> () | Some k ->
        eliminate exists (cv:CV.certificateVerify).
          cv.algorithm == TLS13.Crypto.Spec.credential_signature_scheme c.identity /\
          cv.signature == TLS13.ConnectionLog.raw_slice output 0 (SZ.v k) /\
          s.after == CM.signed_certificate_verify_state s.before cv
        with (assert (cv.algorithm == TLS13.Types.Ecdsa_secp256r1_sha256)))
    | _,_ -> false_elim ())
