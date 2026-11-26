module Atlas.KeySchedule.ActiveSigningLaw

open FStar.Real
module A = Atlas.KeySchedule.ActivePrefix
module Q = Atlas.KeySchedule.ActiveServerSignQuantum
module Call = Atlas.KeySchedule.ActiveSigningCall
module Step = Atlas.KeySchedule.ActiveServerSignStep
module Sign = Atlas.KeySchedule.Signing
module BS = Atlas.KeySchedule.ActiveBufferedSigner
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActiveCredentialProgram
module Clock = Atlas.KeySchedule.ActiveServerClock
module Stop = TLS13.Impl.Server.Driver.BufferedWorkflow
module ST = TLS13.Impl.Server.Types
module S = TLS13.Spec.StateMachine
module M = TLS13.Impl.ConnectionState.Model
module B = TLS13.Bytes
module CL = TLS13.ConnectionLog
module D = SSProve.Distribution

type input (n:nat) = f:A.cv_input n{forall t. f t == A.input_spec t}

let commit (#n:nat) (f:input n) (st:S.connection_state{B.length st.cs_model.model_handshake.hs_transcript <= n})
  (u:Step.update) : after:S.connection_state{after == Step.state st u} =
  match u.cv with
  | None -> M.local_fail_state st M.tls_unexpected_message_error
  | Some cv -> let m = st.cs_model in let h = m.model_handshake in
    let hs = {h with S.hs_certificate_verify=Some cv;
      hs_buffers={h.hs_buffers with S.hb_certificate_verify_input=Some (f h.hs_transcript)}} in
    {S.cs_model=S.with_handshake_stage m hs S.HsServerEncryptedFlightSent;
     cs_wire_log={CL.raw_sent=B.append st.cs_wire_log.raw_sent B.empty;raw_received=B.append st.cs_wire_log.raw_received B.empty};
     cs_event_log=st.cs_event_log @ [S.ConnLocalEvent (S.LocalSignCertificateVerify cv)]}

let replay (#n:nat) (f:input n) (st:S.connection_state{B.length st.cs_model.model_handshake.hs_transcript <= n})
  (fuel:pos) (av cap:nat) (reply:Call.reply) : out:Q.result av cap{out == Q.quantum st fuel av cap reply} =
  match Step.resume st.cs_model.model_handshake.hs_transcript reply with
  | None -> None
  | Some u -> let after = commit f st u in
    let pc = if u.status = ST.StepOk then Clock.boundary (fuel-1) after else Clock.Stop Stop.HandshakeStepFailed in
    Some (pc,{N.local'=after;consumed=0;emitted=B.empty;attempts=[u.attempted];draws=u.draws;milestones=[];outcome=Clock.public_status pc})

let sample (#n:nat) (f:input n) (src:Auth.source) (ep:BS.endpoint{B.length ep.conn.cs_model.model_handshake.hs_transcript <= n})
  (fuel:pos) (av cap:nat) (nonce:option Sign.nonce) :
  q:BS.result av cap{FStar.List.Tot.length q.attempts == 1 /\
    BS.resume ep (replay f ep.conn fuel av cap) (Call.observed src.signer (f ep.conn.cs_model.model_handshake.hs_transcript) nonce) == Some q} =
  let t = ep.conn.cs_model.model_handshake.hs_transcript in let msg = f t in let reply = Call.observed src.signer msg nonce in
  (match nonce,snd reply with
   | Some v,Some bytes ->
     assert (src.signer.sign msg v == TLS13.Crypto.P256Signing.sign src.cred.identity src.cred.scalar msg v);
     TLS13.Crypto.P256Signing.successful src.cred.identity src.cred.scalar msg v bytes
   | _,_ -> ());
  let Some p = replay f ep.conn fuel av cap reply in E.retain_server ep p

let run (#n:nat) (f:input n) (src:Auth.source) (ep:BS.endpoint{B.length ep.conn.cs_model.model_handshake.hs_transcript <= n})
  (fuel:pos) (av cap:nat) (v:option Sign.nonce) : BS.result av cap = sample f src ep fuel av cap v

let law (#n:nat) (f:input n) (src:Auth.source) (ep:BS.endpoint{B.length ep.conn.cs_model.model_handshake.hs_transcript <= n})
  (fuel:pos) (av cap:nat) (fail:D.weight) :
  d:N.law (BS.result av cap){D.supported d (fun q -> FStar.List.Tot.length q.attempts == 1) /\
    d == D.map (run f src ep fuel av cap) (I.signing_draw A.signing_nonces fail)} =
  let draws = I.signing_draw A.signing_nonces fail in
  let action = run f src ep fuel av cap in
  A.signing_nonces_normalized ();
  D.expect_map_as #Sign.nonce #(option Sign.nonce) A.signing_nonces (fun x -> Some x) (fun _ -> 1.0R) (fun _ -> 1.0R);
  assert (D.mass draws == 1.0R);
  D.expect_map_as draws action (fun _ -> 1.0R) (fun _ -> 1.0R);
  let ok (q:BS.result av cap) = FStar.List.Tot.length q.attempts == 1 in
  D.supported_all draws (fun v -> ok (action v)); D.supported_map draws action ok;
  D.bind_ext draws (fun v -> D.Return (action v)) (fun v -> D.Return (run f src ep fuel av cap v));
  D.map action draws

let native (#n:nat) (f:input n) (src:Auth.source) (ep:BS.endpoint{B.length ep.conn.cs_model.model_handshake.hs_transcript <= n})
  (fuel:pos) (chain:B.bytes{BS.ready ep fuel src chain}) (av cap:nat) (fail:D.weight) :
  Lemma (let r = replay f ep.conn fuel av cap in D.equivalent (law f src ep fuel av cap fail)
    (BS.native ep fuel src chain av cap r f fail)) =
  let r = replay f ep.conn fuel av cap in let draws = I.signing_draw A.signing_nonces fail in
  let action = run f src ep fuel av cap in
  let equal (test:BS.result av cap -> Tot real) :
    Lemma (D.expect (law f src ep fuel av cap fail) test == D.expect (BS.native ep fuel src chain av cap r f fail) test) =
    let value (v:option Sign.nonce) = test (action v) in
    let one (v:option Sign.nonce) : Lemma (let t = ep.conn.cs_model.model_handshake.hs_transcript in
      match BS.resume ep r (Call.observed src.signer (f t) v) with | None -> False | Some q -> test q == value v) =
      let q = sample f src ep fuel av cap v in assert (q == action v) in
    FStar.Classical.forall_intro one;
    BS.native_expect ep fuel src chain av cap r f fail test value;
    D.bind_ext draws (fun v -> D.Return (action v)) (fun v -> D.Return (run f src ep fuel av cap v));
    assert (law f src ep fuel av cap fail == D.map action draws);
    D.expect_map_as draws action test value in
  FStar.Classical.forall_intro equal

module Cert = Atlas.KeySchedule.ActiveCertificateLaw
module RNG = Atlas.KeySchedule.RandomTrace
module L = FStar.List.Tot
module C = TLS13.Crypto.Spec

let selected_leaf (n:nat) (leaf:B.bytes) (ep:E.local) =
  let m = ep.conn.cs_model in let h = m.model_handshake in
  (match ep.pc with | E.Server (Clock.Tick fuel) -> fuel > 0 | _ -> false) &&
  m.model_config.config_role = S.ServerEndpoint && m.model_control = S.ControlHandshaking S.HsServerEncryptedFlightSent &&
  B.length h.hs_transcript <= n && Some? h.hs_certificate && None? h.hs_certificate_verify &&
  None? h.hs_buffers.hb_certificate_verify_input &&
  (match m.model_config.config_server,h.hs_server_selection with
   | Some cfg,Some sel -> B.length cfg.S.server_certificate_chain > 0 &&
     cfg.S.server_credential_identity = leaf && sel.S.server_selected_credential = leaf &&
     sel.S.server_selected_signature_scheme = TLS13.Types.Ecdsa_secp256r1_sha256 &&
     L.mem TLS13.Types.Ecdsa_secp256r1_sha256 m.model_config.config_signature_schemes
   | _,_ -> false)

let selected (n:nat) (src:Auth.source) (ep:E.local) = selected_leaf n src.cred.identity ep

let issue (#n:nat) (f:input n) (src:Auth.source) (ep:E.local{selected n src ep}) (av cap:nat) (work:pos) (fail:D.weight) :
  d:N.law (BS.result av cap){D.supported d (fun q -> L.length q.attempts <= work) /\
    (match ep.pc with | E.Server (Clock.Tick fuel) -> d == law f src ep fuel av cap fail | _ -> False)} =
  let E.Server (Clock.Tick fuel) = ep.pc in let d = law f src ep fuel av cap fail in
  D.supported_mono #(BS.result av cap) d (fun q -> L.length q.attempts == 1) (fun q -> L.length q.attempts <= work); d

private let rec support (#av #cap:nat) (d:D.dist (BS.result av cap)) (work:nat) :
  Lemma (requires D.supported #(BS.result av cap) d (fun q -> L.length q.attempts <= work))
    (ensures D.supported #(N.quantum E.local N.Server av cap) d (fun q -> L.length q.attempts <= work)) (decreases d) =
  match d with | D.Return _ | D.Abort -> () | D.Choice l r | D.Weighted _ l r -> support l work; support r work

let kernel (#n:nat) (f:input n) (src:Auth.source) (policy:RNG.failure_policy) (tail:N.kernel E.local) =
  let drive (role:N.role) (ep:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (d:N.law (N.quantum E.local role (B.length input) cap){D.supported d (fun q -> L.length q.attempts <= work)}) =
    match role as r returns (d:N.law (N.quantum E.local r (B.length input) cap){
      D.supported d (fun q -> L.length q.attempts <= work)}) with
    | N.Client -> tail.drive N.Client ep hist input cap work
    | N.Server -> if work > 0 && selected n src ep then (
        let d = issue f src ep (B.length input) cap work (policy hist 32) in
        support d work;
        d)
      else tail.drive N.Server ep hist input cap work in
  {tail with N.drive=drive}

let scheduled (#n:nat) (f:input n) (src:Auth.source) (policy:RNG.failure_policy) (tail:N.kernel E.local)
  (b:N.limits) (w:N.world E.local) (i:N.sid)
  (c:N.cell E.local{w.at i == Some c /\ c.live /\ c.side == N.Server /\ selected n src c.local})
  (offered cap:nat{cap <= w.output_left /\ w.work_left > 0}) :
  Lemma (let av = min offered (B.length c.pending) in let work = min b.per_drive w.work_left in
    let act = N.Drive i offered cap in N.step b (kernel f src policy tail) w act ==
      D.bind (issue f src c.local av cap work (policy w.rng 32)) (N.drive_answer w i c av cap work act)) =
  N.scheduled_drive b (kernel f src policy tail) w i c offered cap

let rec offered (xs:list TLS13.Types.signature_scheme) (s:TLS13.Types.signature_scheme) :
  Lemma (S.signature_scheme_offered xs s ==> L.mem s xs) (decreases xs) =
  match xs with | [] -> () | _::tl -> offered tl s

let after_certificate (n:nat) (cf:Cert.functions) (src:Auth.source)
  (ep:E.local{Cert.selected ep /\ E.synchronized ep /\ ep.conn.cs_model.model_config == src.cfg /\
    ST.server_end_to_end_invariant ep.conn /\ Cert.signing_selection src ep /\
    (Some?.v src.cfg.config_server).S.server_credential_identity == src.cred.identity}) (av cap:nat) :
  Lemma (let q = Cert.issue cf ep av cap in q.outcome == N.Running /\
    B.length q.local'.conn.cs_model.model_handshake.hs_transcript <= n ==> selected n src q.local') =
  Cert.after_certificate cf src ep av cap;
  let q = Cert.issue cf ep av cap in let E.Server (Clock.Tick fuel) = ep.pc in
  let w = ep.conn.cs_model.model_record.record_write in let Some k = w.key in let Some iv = w.static_iv in
  let Some cfg = src.cfg.config_server in let cert,body,raw = cf w.alg k iv cfg.S.server_certificate_chain in
  assert (q.local'.conn == Cert.sent ep.conn cfg.server_certificate_chain cert body raw);
  offered src.cfg.config_signature_schemes TLS13.Types.Ecdsa_secp256r1_sha256
