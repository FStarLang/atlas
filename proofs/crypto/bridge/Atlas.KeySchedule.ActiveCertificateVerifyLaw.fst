module Atlas.KeySchedule.ActiveCertificateVerifyLaw

module EE = Atlas.KeySchedule.ActiveExtensionsLaw
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Clock = Atlas.KeySchedule.ActiveServerClock
module Step = Atlas.KeySchedule.ActiveServerFlightStep
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Packet = Atlas.KeySchedule.ActiveFlightPacket
module F = Atlas.KeySchedule.Finite
module X = Atlas.KeySchedule.Encoding
module S = TLS13.Spec.StateMachine
module M = TLS13.Impl.ConnectionState.Model
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module W = TLS13.Wire.Spec
module R = TLS13.Record.Spec
module Msg = TLS13.Messages
module CL = TLS13.ConnectionLog
module CV = TLS13.Wire.Generated.CertificateVerify
module ST = TLS13.Impl.Server.Types
module Bounds = TLS13.Impl.ConnectionState.Bounds
module Stop = TLS13.Impl.Server.Driver.BufferedWorkflow

let cv (sigbytes:B.bytes{B.length sigbytes <= 4096}) : CV.certificateVerify =
  {CV.algorithm=TLS13.Types.Ecdsa_secp256r1_sha256;signature=sigbytes}
let writer (a:C.aead_alg) (k iv:B.bytes) = {(EE.writer a k iv) with R.seq=2}
let encoded (a:C.aead_alg) (k iv:B.bytes) (sigbytes:B.bytes{B.length sigbytes <= 4096}) =
  let msg = Msg.CertificateVerify (cv sigbytes) in W.serialize_handshake msg,Packet.encode (writer a k iv) msg
type codec (a:C.aead_alg) = k:C.aead_key a -> iv:C.aead_nonce -> s:B.bytes{B.length s <= 4096} ->
  Tot (p:(B.bytes & B.bytes){p == encoded a k iv s})
type functions = a:C.aead_alg -> Tot (codec a)
private let table (a:C.aead_alg) : GTot (codec a) =
  let tab = F.tabulate3 32 12 4096 (fun k v s -> let sigbytes = X.to_bytes s in
    if B.length sigbytes <= 4096 then encoded a (X.to_bytes k) (X.to_bytes v) sigbytes else B.empty,B.empty) (B.empty,B.empty) in
  fun k v s -> X.bytes_inverse k; X.bytes_inverse v; X.bytes_inverse s; tab (X.from_bytes k) (X.from_bytes v) (X.from_bytes s)
let concrete () : GTot functions =
  let ch = table C.AEAD_CHACHA20_POLY1305 in let aes = table C.AEAD_AES128_GCM in
  fun a -> match a with | C.AEAD_CHACHA20_POLY1305 -> ch | C.AEAD_AES128_GCM -> aes

let selected (ep:E.local) =
  let m = ep.conn.cs_model in let h = m.model_handshake in let w = m.model_record.record_write in
  (match ep.pc with | E.Server (Clock.Tick n) -> n > 0 | _ -> false) &&
  m.model_config.config_role = S.ServerEndpoint && m.model_control = S.ControlHandshaking S.HsServerEncryptedFlightSent &&
  Some? h.hs_keys.ks_client_handshake_traffic && Some? h.hs_keys.ks_server_handshake_traffic &&
  h.hs_encrypted_extensions = Some [] && Some? h.hs_certificate && not h.hs_certificate_verify_verified &&
  (match h.hs_certificate_verify with | None -> false | Some s -> s.CV.algorithm = TLS13.Types.Ecdsa_secp256r1_sha256 &&
    B.length s.signature <= 4096 && B.length h.hs_transcript + 8 + B.length s.signature <= Bounds.max_transcript_len) &&
  (match m.model_config.config_server with | None -> false | Some cfg ->
    0 < B.length cfg.S.server_certificate_chain && B.length cfg.server_certificate_chain <= Bounds.max_server_certificate_chain_len) &&
  w.epoch = R.Handshake && w.seq = 2 && (match w.key,w.static_iv with | Some k,Some v ->
    B.length k = C.aead_key_len w.alg && B.length v = 12 | _ -> false)

let sent (st:S.connection_state) (s:CV.certificateVerify) (body:B.bytes{body == W.serialize_handshake (Msg.CertificateVerify s)}) (wire:B.bytes) :
  v:S.connection_state{v == M.sent_certificate_verify_state st s wire} =
  let m = st.cs_model in let h = m.model_handshake in let r = m.model_record in
  let hs = {h with S.hs_certificate_verify=Some s;hs_certificate_verify_verified=true;hs_transcript=B.append h.hs_transcript body} in
  {S.cs_model=S.with_handshake_stage {m with S.model_record={r with S.record_write=R.next_seq r.record_write}} hs S.HsServerEncryptedFlightSent;
   cs_event_log=st.cs_event_log @ [Step.event (Msg.CertificateVerify s)];
   cs_wire_log={CL.raw_sent=B.append st.cs_wire_log.raw_sent wire;raw_received=B.append st.cs_wire_log.raw_received B.empty}}

let issue (f:functions) (ep:E.local{selected ep}) (av cap:nat) : N.quantum E.local N.Server av cap =
  let E.Server (Clock.Tick n) = ep.pc in let w = ep.conn.cs_model.model_record.record_write in
  let Some k = w.key in let Some iv = w.static_iv in let Some s = ep.conn.cs_model.model_handshake.hs_certificate_verify in
  let body,wire = f w.alg k iv s.CV.signature in let after = sent ep.conn s body wire in
  let sz = B.length wire in let pc = if cap >= sz then Clock.boundary (n-1) after else Clock.Stop Stop.HandshakeTransportFailed in
  E.retain_server ep #av #cap (pc,{N.local'=after;consumed=0;emitted=B.take (min cap sz) wire;
    attempts=[];draws=[];milestones=[];outcome=Clock.public_status pc})

let native (f:functions) (src:Auth.source) (ep:E.local{selected ep /\ E.synchronized ep /\
  ST.server_end_to_end_invariant ep.conn /\ ep.conn.cs_model.model_config == src.cfg}) (av cap:nat) :
  Lemma (Step.enabled 3 ep.conn /\ issue f ep av cap == E.server_flight_write src 3 ep av cap) =
  let w = ep.conn.cs_model.model_record.record_write in let Some k = w.key in let Some iv = w.static_iv in
  assert (w == writer w.alg k iv); assert (Step.enabled 3 ep.conn);
  let Some s = ep.conn.cs_model.model_handshake.hs_certificate_verify in
  let body,wire = f w.alg k iv s.CV.signature in let raw = Step.wire 3 ep.conn in assert (wire == raw);
  let E.Server (Clock.Tick n) = ep.pc in let q = E.server_flight_write src 3 ep av cap in
  assert (q.local'.conn == sent ep.conn s body raw);
  assert (q.local'.pc == (issue f ep av cap).local'.pc)

let kernel (f:functions) (tail:N.kernel E.local) = EE.dispatch selected (fun ep av cap -> issue f ep av cap) tail
let scheduled (f:functions) (tail:N.kernel E.local) (src:Auth.source) (b:N.limits) (w:N.world E.local)
  (i:N.sid) (c:N.cell E.local{w.at i == Some c /\ c.side == N.Server /\ c.live /\ selected c.local /\
    ST.server_end_to_end_invariant c.local.conn /\ E.synchronized c.local /\ c.local.conn.cs_model.model_config == src.cfg})
  (o cap:nat{cap <= w.output_left /\ w.work_left > 0}) :
  Lemma (let av = min o (B.length c.pending) in let work = min b.per_drive w.work_left in let act = N.Drive i o cap in
    Step.enabled 3 c.local.conn /\ N.step b (kernel f tail) w act ==
      N.drive_answer w i c av cap work act (E.server_flight_write src 3 c.local av cap)) =
  native f src c.local (min o (B.length c.pending)) cap; N.scheduled_drive b (kernel f tail) w i c o cap

module SF = Atlas.KeySchedule.ActiveServerFinishedWrite
module Ledger = Atlas.KeySchedule.ActiveFinishedLedger
module Sig = Atlas.KeySchedule.ActiveSigningLaw
module Sign = Atlas.KeySchedule.Signing
module Call = Atlas.KeySchedule.ActiveSigningCall
module BS = Atlas.KeySchedule.ActiveBufferedSigner
module Update = Atlas.KeySchedule.ActiveServerSignStep

let after_signing (#bound:nat) (input:Sig.input bound) (src:Auth.source)
  (ep:BS.endpoint{Sig.selected bound src ep /\
    (let h = ep.conn.cs_model.model_handshake in Some? h.hs_keys.ks_client_handshake_traffic /\
      Some? h.hs_keys.ks_server_handshake_traffic /\ h.hs_encrypted_extensions == Some [] /\ not h.hs_certificate_verify_verified) /\
    (let w = ep.conn.cs_model.model_record.record_write in w.seq == 2 /\ w.epoch == R.Handshake /\
      (match w.key,w.static_iv with | Some k,Some v -> B.length k == C.aead_key_len w.alg /\ B.length v == 12 | _ -> False)) /\
    B.length (Some?.v ep.conn.cs_model.model_config.config_server).S.server_certificate_chain <= Bounds.max_server_certificate_chain_len})
  (fuel:pos{ep.pc == E.Server (Clock.Tick fuel)}) (av cap:nat) (v:option Sign.nonce) :
  Lemma (let q = Sig.sample input src ep fuel av cap v in let h = q.local'.conn.cs_model.model_handshake in
    q.outcome == N.Running ==> (match h.hs_certificate_verify with | None -> False | Some s ->
      B.length h.hs_transcript + 8 + B.length s.CV.signature <= Bounds.max_transcript_len ==> selected q.local')) =
  let t = ep.conn.cs_model.model_handshake.hs_transcript in let reply = Call.observed src.signer (input t) v in
  let q = Sig.sample input src ep fuel av cap v in let r = Sig.replay input ep.conn fuel av cap in
  assert (BS.resume ep r reply == Some q);
  let Some u = Update.resume t reply in let after = Sig.commit input ep.conn u in
  assert (q.local'.conn == after);
  match u.cv with | None -> assert (q.outcome == N.Failure)
  | Some s -> assert (s.CV.algorithm == TLS13.Types.Ecdsa_secp256r1_sha256 /\ B.length s.signature <= 4096);
    let pc = Clock.boundary (fuel-1) after in assert (q.local'.pc == E.Server pc);
    Atlas.KeySchedule.ActiveCertificateLaw.boundary fuel after

let next_finished (f:functions) (src:Auth.source) (ep:E.local{selected ep /\ E.synchronized ep /\
  ep.conn.cs_model.model_config == src.cfg /\ ST.server_end_to_end_invariant ep.conn}) (av cap:nat) :
  Lemma (let q = issue f ep av cap in let x = q.local' in q.outcome == N.Running /\
    B.length x.conn.cs_model.model_handshake.hs_transcript + 36 <= Bounds.max_transcript_len ==>
    SF.enabled x.conn /\ E.synchronized x /\ x.conn.cs_model.model_config == src.cfg /\
    (match x.pc with | E.Server (Clock.Tick n) -> n > 0 | _ -> False)) =
  native f src ep av cap;
  let E.Server (Clock.Tick n) = ep.pc in let w = ep.conn.cs_model.model_record.record_write in
  let Some k = w.key in let Some iv = w.static_iv in let Some s = ep.conn.cs_model.model_handshake.hs_certificate_verify in
  let body,wire = f w.alg k iv s.CV.signature in let after = sent ep.conn s body wire in
  let q = issue f ep av cap in assert (q.local'.conn == after /\ after.cs_model.model_record.record_write.seq == 3);
  let pc = if cap >= B.length wire then Clock.boundary (n-1) after else Clock.Stop Stop.HandshakeTransportFailed in
  assert (q.local'.pc == E.Server pc /\ q.outcome == Clock.public_status pc);
  assert (ST.server_end_to_end_invariant q.local'.conn);
  assert_norm (FStar.UInt64.fits 4);
  assert (after.cs_model.model_handshake.hs_certificate_verify_verified);
  assert (Some? after.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic);
  assert (after.cs_model.model_control == S.ControlHandshaking S.HsServerEncryptedFlightSent);
  if n = 1 then () else assert (Clock.boundary (n-1) after == Clock.Tick (n-1))

let produce (f:functions) (src:Auth.source) (ep:E.local{selected ep /\ E.synchronized ep /\
  ep.conn.cs_model.model_config == src.cfg /\ ST.server_end_to_end_invariant ep.conn})
  (av cap:nat{let q = issue f ep av cap in q.outcome == N.Running /\
    B.length q.local'.conn.cs_model.model_handshake.hs_transcript + 36 <= Bounds.max_transcript_len})
  (available quota:nat) :
  GTot (q:N.quantum E.local N.Server available quota{let x = (issue f ep av cap).local' in SF.enabled x.conn /\
    E.synchronized x /\ x.conn.cs_model.model_config == src.cfg /\ (match x.pc with | E.Server (Clock.Tick n) -> n > 0 | _ -> False) /\
    q == E.server_finished_write src x available quota /\
    q.milestones == Ledger.events [SF.entry src.cred.verification_point x.conn] /\
    q.emitted == B.take (min quota 58) (SF.wire x.conn)}) =
  next_finished f src ep av cap;
  E.server_finished_write src (issue f ep av cap).local' available quota
