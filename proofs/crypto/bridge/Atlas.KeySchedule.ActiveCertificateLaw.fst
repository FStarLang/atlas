module Atlas.KeySchedule.ActiveCertificateLaw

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
module Send = TLS13.Impl.Server.Send
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module W = TLS13.Wire.Spec
module R = TLS13.Record.Spec
module Msg = TLS13.Messages
module CL = TLS13.ConnectionLog
module Cert = TLS13.Wire.Generated.Certificate
module Sem = TLS13.Wire.Semantics
module ST = TLS13.Impl.Server.Types
module Bounds = TLS13.Impl.ConnectionState.Bounds
module Stop = TLS13.Impl.Server.Driver.BufferedWorkflow
module D = SSProve.Distribution
module L = FStar.List.Tot

type chain = b:B.bytes{0 < B.length b /\ B.length b <= Bounds.max_server_certificate_chain_len}
type encoding = Cert.certificate & B.bytes & B.bytes
let writer (a:C.aead_alg) (k iv:B.bytes) : Packet.writer = {(EE.writer a k iv) with R.seq=1}
let encoded (a:C.aead_alg) (k iv:B.bytes) (c:chain) : GTot encoding =
  let cert = Send.mk_cert_witness c in let m = Msg.Certificate cert in
  cert,W.serialize_handshake m,Packet.encode (writer a k iv) m
type codec (a:C.aead_alg) = k:C.aead_key a -> iv:C.aead_nonce -> c:chain -> Tot (v:encoding{v == encoded a k iv c})
type functions = a:C.aead_alg -> Tot (codec a)

private let table (a:C.aead_alg) : GTot (codec a) =
  let base = encoded a B.empty B.empty (B.zeros 1) in
  let tab = F.tabulate3 32 12 Bounds.max_server_certificate_chain_len (fun k v c ->
    let ch = X.to_bytes c in if 0 < B.length ch && B.length ch <= Bounds.max_server_certificate_chain_len
    then encoded a (X.to_bytes k) (X.to_bytes v) ch else base) base in
  fun k v c -> X.bytes_inverse k; X.bytes_inverse v; X.bytes_inverse c;
    tab (X.from_bytes k) (X.from_bytes v) (X.from_bytes c)
let concrete () : GTot functions =
  let ch = table C.AEAD_CHACHA20_POLY1305 in let aes = table C.AEAD_AES128_GCM in
  fun a -> match a with | C.AEAD_CHACHA20_POLY1305 -> ch | C.AEAD_AES128_GCM -> aes

let selected (ep:E.local) =
  let m = ep.conn.cs_model in let h = m.model_handshake in let w = m.model_record.record_write in
  (match ep.pc with | E.Server (Clock.Tick n) -> n > 0 | _ -> false) &&
  m.model_config.config_role = S.ServerEndpoint && m.model_control = S.ControlHandshaking S.HsServerEncryptedFlightSent &&
  Some? h.hs_keys.ks_client_handshake_traffic && Some? h.hs_keys.ks_server_handshake_traffic &&
  h.hs_encrypted_extensions = Some [] && None? h.hs_certificate && None? h.hs_certificate_verify &&
  not h.hs_certificate_verify_verified && None? h.hs_buffers.hb_certificate_leaf_der && None? h.hs_buffers.hb_certificate_verify_input &&
  B.length h.hs_transcript + 13 + Bounds.max_server_certificate_chain_len <= Bounds.max_transcript_len &&
  (match m.model_config.config_server with | None -> false | Some cfg ->
    0 < B.length cfg.S.server_certificate_chain && B.length cfg.server_certificate_chain <= Bounds.max_server_certificate_chain_len) &&
  w.epoch = R.Handshake && w.seq = 1 && (match w.key,w.static_iv with | Some k,Some v ->
    B.length k = C.aead_key_len w.alg && B.length v = 12 | _ -> false)

let sent (st:S.connection_state) (c:chain) (cert:Cert.certificate{cert == Send.mk_cert_witness c})
  (body:B.bytes{body == W.serialize_handshake (Msg.Certificate cert)}) (wire:B.bytes) :
  v:S.connection_state{v == M.sent_certificate_state st cert wire} =
  let m = st.cs_model in let h = m.model_handshake in let r = m.model_record in
  let hs = {h with S.hs_certificate=Some cert;hs_buffers={h.hs_buffers with S.hb_certificate_leaf_der=Some c};
    hs_transcript=B.append h.hs_transcript body} in
  {S.cs_model=S.with_handshake_stage {m with S.model_record={r with S.record_write=R.next_seq r.record_write}} hs S.HsServerEncryptedFlightSent;
   cs_event_log=st.cs_event_log @ [Step.event (Msg.Certificate cert)];
   cs_wire_log={CL.raw_sent=B.append st.cs_wire_log.raw_sent wire;raw_received=B.append st.cs_wire_log.raw_received B.empty}}

let issue (f:functions) (ep:E.local{selected ep}) (av cap:nat) : N.quantum E.local N.Server av cap =
  let E.Server (Clock.Tick n) = ep.pc in let w = ep.conn.cs_model.model_record.record_write in
  let Some k = w.key in let Some iv = w.static_iv in let Some cfg = ep.conn.cs_model.model_config.config_server in
  let c = cfg.S.server_certificate_chain in let cert,body,wire = f w.alg k iv c in
  let after = sent ep.conn c cert body wire in let sz = B.length wire in
  let pc = if cap >= sz then Clock.boundary (n-1) after else Clock.Stop Stop.HandshakeTransportFailed in
  E.retain_server ep #av #cap (pc,{N.local'=after;consumed=0;emitted=B.take (min cap sz) wire;
    attempts=[];draws=[];milestones=[];outcome=Clock.public_status pc})

let native (f:functions) (src:Auth.source) (ep:E.local{selected ep /\ E.synchronized ep /\
  ST.server_end_to_end_invariant ep.conn /\ ep.conn.cs_model.model_config == src.cfg}) (av cap:nat) :
  Lemma (Step.enabled 1 ep.conn /\ issue f ep av cap == E.server_flight_write src 1 ep av cap) =
  let w = ep.conn.cs_model.model_record.record_write in let Some k = w.key in let Some iv = w.static_iv in
  assert (w == writer w.alg k iv); assert (Step.enabled 1 ep.conn);
  let c = Step.chain #1 ep.conn in let cert,body,wire = f w.alg k iv c in
  let raw = Step.wire 1 ep.conn in assert (wire == raw);
  let E.Server (Clock.Tick n) = ep.pc in let q = E.server_flight_write src 1 ep av cap in
  assert (q.local'.conn == sent ep.conn c cert body raw);
  assert (q.local'.pc == (issue f ep av cap).local'.pc)

let kernel (f:functions) (ee:EE.functions) (tail:N.kernel E.local) =
  EE.dispatch selected (fun ep av cap -> issue f ep av cap) (EE.kernel ee tail)

let scheduled (f:functions) (ee:EE.functions) (tail:N.kernel E.local) (src:Auth.source) (b:N.limits) (w:N.world E.local)
  (i:N.sid) (c:N.cell E.local{w.at i == Some c /\ c.side == N.Server /\ c.live /\ selected c.local /\
    ST.server_end_to_end_invariant c.local.conn /\ E.synchronized c.local /\ c.local.conn.cs_model.model_config == src.cfg})
  (o cap:nat{cap <= w.output_left /\ w.work_left > 0}) :
  Lemma (let av = min o (B.length c.pending) in let work = min b.per_drive w.work_left in let act = N.Drive i o cap in
    Step.enabled 1 c.local.conn /\ N.step b (kernel f ee tail) w act ==
      N.drive_answer w i c av cap work act (E.server_flight_write src 1 c.local av cap)) =
  native f src c.local (min o (B.length c.pending)) cap; N.scheduled_drive b (kernel f ee tail) w i c o cap

let after_extensions (f:EE.functions) (ep:E.local{EE.selected ep}) (av cap:nat) :
  Lemma (let q = EE.issue f ep av cap in let h = q.local'.conn.cs_model.model_handshake in
    q.outcome == N.Running /\ B.length h.hs_transcript + 13 + Bounds.max_server_certificate_chain_len <= Bounds.max_transcript_len ==>
    selected q.local') =
  let E.Server (Clock.Tick n) = ep.pc in let w = ep.conn.cs_model.model_record.record_write in
  let Some k = w.key in let Some iv = w.static_iv in let wire = f.packet w.alg k iv in
  let after = EE.sent f ep.conn wire in
  assert (after.cs_model.model_control == S.ControlHandshaking S.HsServerEncryptedFlightSent);
  let pc = if cap >= B.length wire then Clock.boundary (n-1) after else Clock.Stop Stop.HandshakeTransportFailed in
  if cap >= B.length wire then (
    if n = 1 then assert (Clock.boundary (n-1) after == Clock.Stop Stop.HandshakeExhausted)
    else assert (Clock.boundary (n-1) after == Clock.Tick (n-1)));
  let q = EE.issue f ep av cap in
  assert (q.local'.pc == E.Server pc /\ q.local'.conn == after)

module Sign = Atlas.KeySchedule.ActiveBufferedSigner
module Flight = Atlas.KeySchedule.ServerFlightReplay

let boundary (n:pos) (st:S.connection_state{st.cs_model.model_control == S.ControlHandshaking S.HsServerEncryptedFlightSent}) :
  Lemma (Clock.boundary (n-1) st == (if n = 1 then Clock.Stop Stop.HandshakeExhausted else Clock.Tick (n-1))) =
  if n = 1 then () else ()

private let signing_phase (ep:E.local{selected ep}) (c:chain) (cert:Cert.certificate{cert == Send.mk_cert_witness c})
  (body:B.bytes{body == W.serialize_handshake (Msg.Certificate cert)}) (raw:B.bytes) :
  Lemma (Atlas.KeySchedule.ActiveServerSignQuantum.enabled (sent ep.conn c cert body raw)) =
  let after = sent ep.conn c cert body raw in
  assert (Flight.at_phase 2 after)

let signing_selection (src:Auth.source) (ep:E.local) =
  match ep.conn.cs_model.model_handshake.hs_server_selection with
  | None -> False
  | Some s -> let scheme = C.credential_signature_scheme src.cred.identity in
    s.server_selected_signature_scheme == scheme /\ s.server_selected_credential == src.cred.identity /\
    S.signature_scheme_offered src.cfg.config_signature_schemes scheme

let after_certificate (f:functions) (src:Auth.source) (ep:E.local{selected ep /\ E.synchronized ep /\
  ep.conn.cs_model.model_config == src.cfg /\ ST.server_end_to_end_invariant ep.conn /\ signing_selection src ep})
  (av cap:nat) :
  Lemma (let q = issue f ep av cap in q.outcome == N.Running ==>
    (match q.local'.pc with
     | E.Server (Clock.Tick n) -> n > 0 /\ Sign.ready q.local' n src (Some?.v src.cfg.config_server).server_certificate_chain
     | _ -> False)) =
  native f src ep av cap;
  let E.Server (Clock.Tick n) = ep.pc in let q = issue f ep av cap in
  let w = ep.conn.cs_model.model_record.record_write in let Some k = w.key in let Some iv = w.static_iv in
  let Some cfg = ep.conn.cs_model.model_config.config_server in let c = cfg.S.server_certificate_chain in
  let cert,body,raw = f w.alg k iv c in let after = sent ep.conn c cert body raw in
  assert (q.local'.conn == after);
  assert (after.cs_model.model_control == S.ControlHandshaking S.HsServerEncryptedFlightSent);
  boundary n after;
  signing_phase ep c cert body raw;
  let pc = if cap >= B.length raw then Clock.boundary (n-1) after else Clock.Stop Stop.HandshakeTransportFailed in
  assert (q.local'.pc == E.Server pc /\ q.outcome == Clock.public_status pc)
