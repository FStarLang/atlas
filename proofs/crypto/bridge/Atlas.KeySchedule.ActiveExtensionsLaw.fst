module Atlas.KeySchedule.ActiveExtensionsLaw

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Clock = Atlas.KeySchedule.ActiveServerClock
module Packet = Atlas.KeySchedule.ActiveFlightPacket
module Step = Atlas.KeySchedule.ActiveServerFlightStep
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module F = Atlas.KeySchedule.Finite
module X = Atlas.KeySchedule.Encoding
module S = TLS13.Spec.StateMachine
module M = TLS13.Impl.ConnectionState.Model
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module R = TLS13.Record.Spec
module W = TLS13.Wire.Spec
module Msg = TLS13.Messages
module CL = TLS13.ConnectionLog
module Bounds = TLS13.Impl.ConnectionState.Bounds
module Stop = TLS13.Impl.Server.Driver.BufferedWorkflow
module ST = TLS13.Impl.Server.Types
module D = SSProve.Distribution
module L = FStar.List.Tot

let message = Msg.EncryptedExtensions []
let writer (a:C.aead_alg) (key iv:B.bytes) : Packet.writer =
  {R.epoch=R.Handshake;alg=a;key=Some key;static_iv=Some iv;seq=0}
type encode (a:C.aead_alg) = k:C.aead_key a -> iv:C.aead_nonce ->
  Tot (v:B.bytes{v == Packet.encode (writer a k iv) message})
noeq type functions = {
  body:b:B.bytes{b == W.serialize_handshake message};
  packet:(a:C.aead_alg -> Tot (encode a))
}
private let codec (a:C.aead_alg) : GTot (encode a) =
  let tab = F.tabulate2 32 12 (fun k v -> Packet.encode (writer a (X.to_bytes k) (X.to_bytes v)) message) B.empty in
  fun k v -> X.bytes_inverse k; X.bytes_inverse v; tab (X.from_bytes k) (X.from_bytes v)
let concrete () : GTot functions =
  let ch = codec C.AEAD_CHACHA20_POLY1305 in let aes = codec C.AEAD_AES128_GCM in
  {body=W.serialize_handshake message; packet=(fun a -> match a with
    | C.AEAD_CHACHA20_POLY1305 -> ch | C.AEAD_AES128_GCM -> aes)}

let selected (ep:E.local) =
  let m = ep.conn.cs_model in let h = m.model_handshake in let w = m.model_record.record_write in
  (match ep.pc with | E.Server (Clock.Tick n) -> n > 0 | _ -> false) &&
  m.model_config.config_role = S.ServerEndpoint && m.model_control = S.ControlHandshaking S.HsServerHelloSent &&
  Some? h.hs_keys.ks_client_handshake_traffic && Some? h.hs_keys.ks_server_handshake_traffic &&
  None? h.hs_encrypted_extensions && None? h.hs_certificate && None? h.hs_certificate_verify &&
  not h.hs_certificate_verify_verified && None? h.hs_buffers.hb_certificate_leaf_der && None? h.hs_buffers.hb_certificate_verify_input &&
  B.length h.hs_transcript + 6 <= Bounds.max_transcript_len &&
  (match m.model_config.config_server with | None -> false | Some cfg ->
    0 < B.length cfg.S.server_certificate_chain && B.length cfg.server_certificate_chain <= Bounds.max_server_certificate_chain_len) &&
  w.epoch = R.Handshake && w.seq = 0 && (match w.key,w.static_iv with | Some k,Some v ->
    B.length k = C.aead_key_len w.alg && B.length v = 12 | _ -> false)

let sent (f:functions) (st:S.connection_state) (wire:B.bytes) :
  v:S.connection_state{v == M.sent_encrypted_extensions_state st [] wire} =
  let m = st.cs_model in let h = m.model_handshake in let r = m.model_record in
  let after = {h with S.hs_encrypted_extensions=Some [];hs_transcript=B.append h.hs_transcript f.body} in
  {S.cs_model=S.with_handshake_stage {m with S.model_record={r with S.record_write=R.next_seq r.record_write}} after S.HsServerEncryptedFlightSent;
   cs_event_log=st.cs_event_log @ [Step.event message];
   cs_wire_log={CL.raw_sent=B.append st.cs_wire_log.raw_sent wire;raw_received=B.append st.cs_wire_log.raw_received B.empty}}

let issue (f:functions) (ep:E.local{selected ep}) (av cap:nat) : N.quantum E.local N.Server av cap =
  let E.Server (Clock.Tick n) = ep.pc in let w = ep.conn.cs_model.model_record.record_write in
  let Some k = w.key in let Some iv = w.static_iv in let wire = f.packet w.alg k iv in
  let after = sent f ep.conn wire in let sz = B.length wire in
  let pc = if cap >= sz then Clock.boundary (n-1) after else Clock.Stop Stop.HandshakeTransportFailed in
  E.retain_server ep #av #cap (pc,{N.local'=after;consumed=0;emitted=B.take (min cap sz) wire;
    attempts=[];draws=[];milestones=[];outcome=Clock.public_status pc})

let native (f:functions) (src:Auth.source) (ep:E.local{selected ep /\ E.synchronized ep /\
  ST.server_end_to_end_invariant ep.conn /\ ep.conn.cs_model.model_config == src.cfg}) (av cap:nat) :
  Lemma (let q = issue f ep av cap in Step.enabled 0 ep.conn /\
    q == E.server_flight_write src 0 ep av cap) =
  let w = ep.conn.cs_model.model_record.record_write in let Some k = w.key in let Some iv = w.static_iv in
  assert (w == writer w.alg k iv);
  assert (Step.enabled 0 ep.conn);
  let raw = Step.wire 0 ep.conn in
  assert (f.packet w.alg k iv == raw);
  let q = E.server_flight_write src 0 ep av cap in
  let E.Server (Clock.Tick n) = ep.pc in
  assert (q.local'.conn == sent f ep.conn raw);
  assert (q.local'.pc == (issue f ep av cap).local'.pc)

let dispatch (ready:E.local -> Tot bool)
  (emit:(ep:E.local{ready ep} -> av:nat -> cap:nat -> Tot (q:N.quantum E.local N.Server av cap{q.attempts == []})))
  (tail:N.kernel E.local) : N.kernel E.local =
  let drive (role:N.role) (ep:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (d:N.law (N.quantum E.local role (B.length input) cap){D.supported d (fun q -> L.length q.attempts <= work)}) =
    match role as r returns (d:N.law (N.quantum E.local r (B.length input) cap){
      D.supported d (fun q -> L.length q.attempts <= work)}) with
    | N.Server -> if work > 0 && ready ep then D.Return (emit ep (B.length input) cap)
      else tail.drive N.Server ep hist input cap work
    | N.Client -> tail.drive N.Client ep hist input cap work in
  {tail with N.drive=drive}

let kernel (f:functions) (tail:N.kernel E.local) = dispatch selected (fun ep av cap -> issue f ep av cap) tail

let scheduled (f:functions) (tail:N.kernel E.local) (src:Auth.source) (b:N.limits) (w:N.world E.local)
  (i:N.sid) (c:N.cell E.local{w.at i == Some c /\ c.side == N.Server /\ c.live /\ selected c.local /\
    ST.server_end_to_end_invariant c.local.conn /\ E.synchronized c.local /\ c.local.conn.cs_model.model_config == src.cfg})
  (o cap:nat{cap <= w.output_left /\ w.work_left > 0}) :
  Lemma (let av = min o (B.length c.pending) in let work = min b.per_drive w.work_left in let act = N.Drive i o cap in
    Step.enabled 0 c.local.conn /\ N.step b (kernel f tail) w act ==
      N.drive_answer w i c av cap work act (E.server_flight_write src 0 c.local av cap)) =
  native f src c.local (min o (B.length c.pending)) cap; N.scheduled_drive b (kernel f tail) w i c o cap

module Install = Atlas.KeySchedule.ActiveInstallLaw
module I = Atlas.KeySchedule.ActiveServerInstall
module Sch = TLS13.Impl.Server.Schedule

let after_reader (#bound:nat) (tab:Install.tables bound) (ep:E.local{Install.selected bound ep /\
  Sch.installation_kind ep.conn == Some ST.LocalInstallClientHandshakeTrafficKeys /\
  ep.conn.cs_model.model_config.config_role == S.ServerEndpoint /\
  (let h = ep.conn.cs_model.model_handshake in None? h.hs_encrypted_extensions /\ None? h.hs_certificate /\
    None? h.hs_certificate_verify /\ not h.hs_certificate_verify_verified /\
    None? h.hs_buffers.hb_certificate_leaf_der /\ None? h.hs_buffers.hb_certificate_verify_input /\
    B.length h.hs_transcript + 6 <= Bounds.max_transcript_len) /\
  (let w = ep.conn.cs_model.model_record.record_write in w.epoch == R.Handshake /\ w.seq == 0 /\
    (match w.key,w.static_iv with | Some k,Some v -> B.length k == C.aead_key_len w.alg /\ B.length v == 12 | _ -> False)) /\
  (match ep.conn.cs_model.model_config.config_server with | Some cfg -> 0 < B.length cfg.S.server_certificate_chain /\
    B.length cfg.server_certificate_chain <= Bounds.max_server_certificate_chain_len | _ -> False)})
  (n:pos{n > 1 /\ ep.pc == E.Server (Clock.Tick n)}) (av cap:nat) :
  Lemma (selected (Install.issue tab ep av cap).local') =
  let st = ep.conn in let h = st.cs_model.model_handshake in
  (match st.cs_model.model_control with
  | S.ControlHandshaking S.HsServerHelloSent ->
    (match h.hs_keys.ks_handshake_secret,h.hs_keys.ks_server_handshake_traffic,h.hs_keys.ks_client_handshake_traffic with
    | Some _,Some _,None -> () | _ -> false_elim ())
  | _ -> false_elim ());
  let Some ev = I.event st in let after = M.installed_traffic_keys_for_role_state st ev in
  assert (ev.install_payload.install_direction == S.TrafficRead /\ ev.install_payload.install_epoch == S.TrafficHandshake);
  let out = Install.raw tab ep av cap in
  assert ((snd out).local' == after /\ fst out == Clock.boundary (n-1) after);
  assert (after.cs_model.model_record.record_write == st.cs_model.model_record.record_write);
  assert (Some? after.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic)
