module Atlas.KeySchedule.ActiveSignGeneration

module N = Atlas.KeySchedule.ActiveHandshake
module P = Atlas.KeySchedule.ActivePrefix
module S = Atlas.KeySchedule.Signing
module Call = Atlas.KeySchedule.ActiveSigningCall
module Sig = Atlas.KeySchedule.ActiveServerSignStep
module J = Atlas.KeySchedule.ActiveServerJournal
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module PS = TLS13.Crypto.P256Signing
module C = TLS13.Crypto.Spec
module RT = TLS13.Crypto.RandomTrace
module ST = TLS13.Impl.Server.Types
module SA = TLS13.Impl.Server.Auth
module Server = TLS13.Impl.Server
module O = TLS13.Impl.ServerCredentials
module SZ = FStar.SizeT
module LT = TLS13.Impl.Server.LocalTrace
module CM = TLS13.Impl.ConnectionState.Model
module CSL = TLS13.ConnectionState.Lemmas
module H = TLS13.Impl.Server.HandshakeTrace
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module SQ = Atlas.KeySchedule.ActiveServerSignQuantum
module K = Atlas.KeySchedule.ActiveServerClock
module Flight = Atlas.KeySchedule.ServerFlightReplay
module Mil = Atlas.KeySchedule.ActiveServerMilestone

let draws (v:option S.nonce) : RT.trace = [{RT.width=32;value=v}]
let response (u:Sig.update) : ST.server_response =
  {status=u.status;network_out_len=0sz;app_out_len=0sz}

private let padded (bytes:B.bytes{B.length bytes <= 4096})
  : b:B.bytes{B.length b == 4096 /\ TLS13.ConnectionLog.raw_slice b 0 (B.length bytes) == bytes} =
  let tail = B.zeros (4096-B.length bytes) in
  FStar.Seq.Properties.append_slices bytes tail;
  FStar.Seq.lemma_eq_elim (B.take (B.length bytes) (B.append bytes tail)) bytes;
  B.append bytes tail

// Construct the signing buffer witness from the oracle reply, rather than
// assuming a valid local trace or giving the interpreter the nonce.
let generates (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (before:CS.connection_state) (nonce:option S.nonce)
  : Lemma (let t = before.cs_model.model_handshake.hs_transcript in
    match Sig.resume t (Call.observed f (P.input_spec t) nonce) with
    | None -> False
    | Some u -> Server.local_transition_draws before (Sig.state before u) c.identity c.scalar
      ST.LocalSignCertificateVerify (response u) (draws nonce) /\
      u.draws == RT.public_history (draws nonce) /\ u.attempted.transcript == t) =
  let t = before.cs_model.model_handshake.hs_transcript in
  let msg = P.input_spec t in
  assert (SA.signing_input before == msg);
  let reply = Call.observed f msg nonce in
  let sigopt = snd reply in
  (match nonce with
   | None -> ()
   | Some x ->
     eliminate forall m r. f.sign m r == PS.sign c.identity c.scalar m r with msg x;
     (match sigopt with | None -> () | Some bytes -> PS.successful c.identity c.scalar msg x bytes));
  let output,result = (match sigopt with
    | None -> B.zeros 4096,None
    | Some bytes -> padded bytes,Some (SZ.uint_to_t (B.length bytes))) <: (B.bytes & option SZ.t) in
  let Some u = Sig.resume t reply in
  let after = Sig.state before u in
  (match sigopt,nonce with | None,None | None,Some _ | Some _,Some _ -> () | _ -> false_elim ());
  assert (O.signing_execution c.identity c.scalar msg 4096 output result (draws nonce));
  (match u.cv,result with
   | None,None -> ()
   | Some cv,Some len ->
     introduce exists (x:TLS13.Wire.Generated.CertificateVerify.certificateVerify).
       x.algorithm == C.credential_signature_scheme c.identity /\
       x.signature == TLS13.ConnectionLog.raw_slice output 0 (SZ.v len) /\
       after == TLS13.Impl.ConnectionState.Model.signed_certificate_verify_state before x with cv and ()
   | _,_ -> false_elim ());
  assert (SA.signing_state before after c.identity output result);
  introduce exists (r:option SZ.t). O.signing_draws r (draws nonce) /\
    Some? r == ((response u).status = ST.StepOk) with result and ();
  introduce exists (r:option SZ.t) (out:B.bytes).
    O.signing_execution c.identity c.scalar (SA.signing_input before) 4096 out r (draws nonce) /\
    SA.signing_state before after c.identity out r /\ B.length out == 4096 /\
    (forall len. r == Some len ==> SZ.v len <= 4096) /\
    (response u).status == (if Some? r then ST.StepOk else ST.IllegalTransition) /\
    SZ.v (response u).network_out_len == 0 /\ SZ.v (response u).app_out_len == 0
    with result output and ()

let local (before:CS.connection_state) (u:Sig.update) (ds:RT.trace) : GTot LT.step =
  {before;after=Sig.state before u;kind=ST.LocalSignCertificateVerify;response=response u;
    entropy=ds;network=B.empty;application=B.empty;written=0sz}

let invariant (before after:CS.connection_state) (e:CS.local_event)
  : Lemma (requires ST.server_end_to_end_invariant before /\
      before.cs_model.model_config == after.cs_model.model_config /\
      TLS13.Spec.StateMachine.Reachability.connection_state_consistent after /\
      CS.legal_connection_delta before {CS.delta_event=CS.ConnLocalEvent e;delta_raw_sent=B.empty;delta_raw_received=B.empty} after)
    (ensures ST.server_end_to_end_invariant after) =
  let d = {CS.delta_event=CS.ConnLocalEvent e;delta_raw_sent=B.empty;delta_raw_received=B.empty} in
  CSL.lemma_legal_connection_delta_full_log_consistent_for_role CS.ServerEndpoint before d after;
  CSL.lemma_legal_connection_delta_raw_event_replay_consistent before d after;
  CSL.lemma_connection_state_protected_raw_segmented_replay after;
  CSL.lemma_legal_connection_delta_sent_seal_replay_consistent before d after;
  CSL.lemma_legal_connection_delta_received_decode_replay_consistent before d after

let valid_local (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (before:CS.connection_state{ST.server_end_to_end_invariant before /\
    TLS13.Impl.Server.Schedule.flight_gate before ST.LocalSignCertificateVerify})
  (chain:B.bytes{ST.server_local_event_input_ready_with_credentials before ST.LocalSignCertificateVerify B.empty chain c.identity})
  (nonce:option S.nonce) : Lemma (
    let t = before.cs_model.model_handshake.hs_transcript in
    match Sig.resume t (Call.observed f (P.input_spec t) nonce) with
    | None -> False
    | Some u -> LT.valid c.identity c.scalar (local before u (draws nonce))) =
  generates c f before nonce;
  let t = before.cs_model.model_handshake.hs_transcript in
  let msg = P.input_spec t in
  let reply = Call.observed f msg nonce in
  let Some u = Sig.resume t reply in
  let s = local before u (draws nonce) in
  introduce exists (ch:B.bytes). ST.server_local_event_input_ready_with_credentials before s.kind B.empty ch c.identity
    with chain and ();
  FStar.Seq.lemma_eq_elim (FStar.Seq.slice B.empty 0 0) B.empty;
  match u.cv with
  | None ->
    CM.lemma_local_fail_state_evolves before CM.tls_unexpected_message_error;
    invariant before s.after (CS.LocalFail CM.tls_unexpected_message_error);
    assert (ST.unexpected_message_response before s.after s.response B.empty B.empty)
  | Some cv ->
    let Some x = nonce in
    eliminate forall m r. f.sign m r == PS.sign c.identity c.scalar m r with msg x;
    PS.successful c.identity c.scalar msg x cv.signature;
    TLS13.Wire.Spec.lemma_certificateVerify_representable cv;
    assert (CM.can_sign_certificate_verify before cv);
    CM.lemma_signed_certificate_verify_state_evolves before cv;
    let e = CS.LocalSignCertificateVerify cv in
    invariant before s.after e;
    assert (ST.legal_local_response before s.after s.response s.kind B.empty (CS.ConnLocalEvent e)
      B.empty B.empty B.empty B.empty);
    introduce exists ev tx rx. ST.legal_local_response before s.after s.response s.kind B.empty ev tx rx B.empty B.empty
      with (CS.ConnLocalEvent e) B.empty B.empty and ()

let step (before:CS.connection_state) (u:Sig.update) (ds:RT.trace) : GTot H.step =
  let l = local before u ds in
  {before;after=l.after;action=H.Local (BL.write_status l.response l.written) [l]}

let produces (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (before:CS.connection_state{ST.server_end_to_end_invariant before /\ SQ.enabled before})
  (chain:B.bytes{ST.server_local_event_input_ready_with_credentials before ST.LocalSignCertificateVerify B.empty chain c.identity})
  (nonce:option S.nonce) (fuel:pos) (available cap:nat) : Lemma (
    let t = before.cs_model.model_handshake.hs_transcript in
    let reply = Call.observed f (P.input_spec t) nonce in
    match Sig.resume t reply,SQ.quantum before fuel available cap reply with
    | Some u,Some (pc,q) ->
      let s = step before u (draws nonce) in
      H.valid c.identity c.scalar s /\ K.advance (K.Tick fuel) s == Some pc /\
      s.after == q.N.local' /\ ST.server_end_to_end_invariant s.after /\
      H.step_draws s.action == draws nonce /\ q.N.draws == RT.public_history (draws nonce) /\
      q.N.attempts == J.signing_attempts (J.quantum c f s) /\ q.N.milestones == Mil.milestones c f s /\
      q.N.consumed == 0 /\ q.N.emitted == B.empty /\ q.N.outcome == K.public_status pc
    | _,_ -> False) =
  Flight.public_gate 2 before 0;
  valid_local c f before chain nonce;
  generates c f before nonce;
  let t = before.cs_model.model_handshake.hs_transcript in
  let reply = Call.observed f (P.input_spec t) nonce in
  let Some u = Sig.resume t reply in
  let l = local before u (draws nonce) in
  let s = step before u (draws nonce) in
  (match u.cv with | None | Some _ -> ());
  assert (LT.follows c.identity c.scalar before l.after [l]);
  assert (LT.draws [l] == draws nonce);
  assert (BL.execution before l.after c.identity c.scalar 1 (BL.write_status l.response l.written) [l]);
  assert (H.valid c.identity c.scalar s);
  SQ.native c f s fuel available cap
