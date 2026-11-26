module Atlas.KeySchedule.ActiveProductionLaw

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module EE = Atlas.KeySchedule.ActiveExtensionsLaw
module I = Atlas.KeySchedule.ActiveInstallLaw
module CV = Atlas.KeySchedule.ActiveCertificateVerifyLaw
module F = Atlas.KeySchedule.Finite
module X = Atlas.KeySchedule.Encoding
module Packet = Atlas.KeySchedule.ActiveFlightPacket
module SF = Atlas.KeySchedule.ActiveServerFinishedWrite
module Mil = Atlas.KeySchedule.ActiveServerMilestone
module Ledger = Atlas.KeySchedule.ActiveFinishedLedger
module Clock = Atlas.KeySchedule.ActiveServerClock
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Stop = TLS13.Impl.Server.Driver.BufferedWorkflow
module S = TLS13.Spec.StateMachine
module CP = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module M = TLS13.Impl.ConnectionState.Model
module ST = TLS13.Impl.Server.Types
module Bounds = TLS13.Impl.ConnectionState.Bounds
module R = TLS13.Record.Spec
module C = TLS13.Crypto.Spec
module K = TLS13.Keys
module B = TLS13.Bytes
module W = TLS13.Wire.Spec
module Msg = TLS13.Messages
module CL = TLS13.ConnectionLog
module Tr = Atlas.KeySchedule.Transcript
module Sem = TLS13.Wire.Semantics
module T = TLS13.Types

let hello (h:S.handshake_state) = B.append h.hs_buffers.hb_client_hello_bytes h.hs_buffers.hb_server_hello_bytes
let coherent (h:S.handshake_state) =
  match h.hs_client_hello,h.hs_server_hello with
  | Some ch,Some sh -> CP.transcript_checkpoint_bytes Id.TH_SH h == Some (hello h)
  | _ -> True

let checkpoint (s:S.connection_state{ST.server_end_to_end_invariant s}) : Lemma (coherent s.cs_model.model_handshake) =
  Atlas.KeySchedule.ActiveHelloBuffers.reachable s;
  let h = s.cs_model.model_handshake in
  match h.hs_client_hello,h.hs_server_hello with | Some _,Some _ | _ -> ()

let bounded (n:nat) (h:S.handshake_state) =
  B.length (hello h) <= n && B.length h.hs_transcript + 36 <= n &&
  (match h.hs_keys.ks_handshake_secret with | None -> true | Some k -> B.length k = 32) &&
  (match h.hs_keys.ks_master_secret with | None -> true | Some k -> B.length k = 32)

let observation (#n:nat) (tab:I.tables n) (p:N.point) (h:S.handshake_state{bounded n h})
  (through:B.bytes{B.length through <= n}) : option N.agreement =
  match h.hs_client_hello,h.hs_server_hello,h.hs_certificate_verify,h.hs_keys.ks_handshake_secret,h.hs_keys.ks_master_secret with
  | Some ch,Some sh,Some cv,Some hs,Some master ->
    (match S.client_hello_kex ch C.KexX25519,S.server_hello_kex sh,Sem.serverHello_cipher_suite sh with
     | Some client,Some (| g,server |),Some suite ->
       if g = C.KexX25519 && Sem.certificateVerify_scheme cv = T.Ecdsa_secp256r1_sha256 && Tr.server_mode sh = Some (TLS.Check.WithoutPSK TLS.Types.SHA256)
       then let a = S.negotiated_aead_alg h in let t = hello h in
         Some {N.leaf_point=p;suite;client_share=client;server_share=server;through_finished=through;
           client_hs=(tab S.TrafficHandshake S.TrafficRead a hs t).S.traffic_secret;
           server_hs=(tab S.TrafficHandshake S.TrafficWrite a hs t).S.traffic_secret;
           app={N.client_app=(tab S.TrafficApplication S.TrafficRead a master through).S.traffic_secret;
             server_app=(tab S.TrafficApplication S.TrafficWrite a master through).S.traffic_secret}}
       else None
     | _ -> None)
  | _ -> None

let exact (#n:nat) (tab:I.tables n) (p:N.point) (h:S.handshake_state{bounded n h /\ coherent h}) (fin:C.digest32)
  (through:B.bytes{B.length through <= n /\ through == B.append h.hs_transcript (W.serialize_handshake (Msg.Finished fin))}) :
  Lemma (observation tab p h through == Mil.observation p h fin) =
  match h.hs_client_hello,h.hs_server_hello,h.hs_certificate_verify,h.hs_keys.ks_handshake_secret,h.hs_keys.ks_master_secret with
  | Some ch,Some sh,Some cv,Some hs,Some master ->
    (match S.client_hello_kex ch C.KexX25519,S.server_hello_kex sh,Sem.serverHello_cipher_suite sh with
     | Some client,Some (| g,server |),Some suite ->
       let a = S.negotiated_aead_alg h in let t = hello h in
       let _ = tab S.TrafficHandshake S.TrafficRead a hs t in let _ = tab S.TrafficHandshake S.TrafficWrite a hs t in
       let _ = tab S.TrafficApplication S.TrafficRead a master through in let _ = tab S.TrafficApplication S.TrafficWrite a master through in ()
     | _ -> ())
  | _ -> ()

module Records = Atlas.KeySchedule.Records
module Write = Atlas.KeySchedule.ActiveFinishedWrite
module Step = Atlas.KeySchedule.ActiveServerFlightStep

type payload = C.digest32 & B.bytes_of_len 36 & B.bytes
let payload_for (a:C.aead_alg) (traffic t:B.bytes) : GTot payload =
  let fin = K.finished_verify_data traffic (C.sha256 t) in
  TLS13.Impl.Server.Send.lemma_serialize_handshake_finished_len fin;
  let body = W.serialize_handshake (Msg.Finished fin) in fin,body,Records.packet a 3 traffic body

type codec (n:nat) (a:C.aead_alg) = k:B.bytes_of_len 32 -> t:B.bytes{B.length t <= n} ->
  Tot (v:payload{v == payload_for a k t})
type functions (n:nat) = a:C.aead_alg -> Tot (codec n a)
private let table (n:nat) (a:C.aead_alg) : GTot (codec n a) =
  let tab = F.tabulate2 32 n (fun k t -> payload_for a (X.to_bytes k) (X.to_bytes t)) (payload_for a B.empty B.empty) in
  fun k t -> X.bytes_inverse k; X.bytes_inverse t; tab (X.from_bytes k) (X.from_bytes t)
let concrete (n:nat) : GTot (functions n) =
  let aes = table n C.AEAD_AES128_GCM in let cha = table n C.AEAD_CHACHA20_POLY1305 in
  fun a -> match a with | C.AEAD_AES128_GCM -> aes | C.AEAD_CHACHA20_POLY1305 -> cha

let selected (n:nat) (ep:E.local) =
  let m = ep.conn.cs_model in let h = m.model_handshake in
  (match ep.pc with | E.Server (Clock.Tick fuel) -> fuel > 0 | _ -> false) &&
  m.model_config.config_role = S.ServerEndpoint && m.model_control = S.ControlHandshaking S.HsServerEncryptedFlightSent &&
  h.hs_certificate_verify_verified && m.model_record.record_write.seq = 3 &&
  (match h.hs_keys.ks_server_handshake_traffic with | Some k -> B.length k.traffic_secret = 32 | None -> false) &&
  bounded n h && B.length h.hs_transcript + 36 <= Bounds.max_transcript_len

let sent (st:S.connection_state) (fin:C.digest32) (body:B.bytes{body == W.serialize_handshake (Msg.Finished fin)}) (wire:B.bytes) :
  out:S.connection_state{out == M.sent_server_finished_state st fin wire} =
  let m = st.cs_model in let h = m.model_handshake in let r = m.model_record in
  let hs = {h with S.hs_server_finished=Some fin;hs_transcript=B.append h.hs_transcript body} in
  {S.cs_model=S.with_handshake_stage {m with S.model_record={r with S.record_write=R.next_seq r.record_write}} hs S.HsServerFinishedSent;
   cs_event_log=st.cs_event_log @ [Step.event (Msg.Finished fin)];
   cs_wire_log={CL.raw_sent=B.append st.cs_wire_log.raw_sent wire;raw_received=B.append st.cs_wire_log.raw_received B.empty}}

let events (x:option N.agreement) : list (N.milestone N.Server) =
  match x with | Some obs -> [N.ProducedServerFinished obs] | None -> []

private let singleton (e:Ledger.entry) : Lemma (Ledger.events [e] == events e.observation) =
  match e.observation with | None | Some _ -> ()

let issue (#n:nat) (tab:I.tables n) (f:functions n) (p:N.point) (ep:E.local{selected n ep}) (av cap:nat) :
  q:N.quantum E.local N.Server av cap{let m = ep.conn.cs_model in let h = m.model_handshake in
    let _,body,_ = f m.model_record.record_write.alg (Some?.v h.hs_keys.ks_server_handshake_traffic).traffic_secret h.hs_transcript in
    q.milestones == events (observation tab p h (B.append h.hs_transcript body)) /\ q.attempts == []} =
  let E.Server (Clock.Tick fuel) = ep.pc in let m = ep.conn.cs_model in let h = m.model_handshake in
  let Some traffic = h.hs_keys.ks_server_handshake_traffic in
  let fin,body,wire = f m.model_record.record_write.alg traffic.traffic_secret h.hs_transcript in
  let after = sent ep.conn fin body wire in let sz = B.length wire in
  let events = events (observation tab p h (B.append h.hs_transcript body)) in
  let pc = if cap >= sz then Clock.boundary (fuel-1) after else Clock.Stop Stop.HandshakeTransportFailed in
  E.retain_server ep #av #cap (pc,{N.local'=after;consumed=0;emitted=B.take (min cap sz) wire;
    attempts=[];draws=[];milestones=events;outcome=Clock.public_status pc})

let native (#n:nat) (tab:I.tables n) (f:functions n) (src:Auth.source)
  (ep:E.local{selected n ep /\ E.synchronized ep /\ ST.server_end_to_end_invariant ep.conn /\
    ep.conn.cs_model.model_config == src.cfg}) (av cap:nat) :
  Lemma (SF.enabled ep.conn /\ issue tab f src.cred.verification_point ep av cap == E.server_finished_write src ep av cap) =
  let h = ep.conn.cs_model.model_handshake in let w = ep.conn.cs_model.model_record.record_write in
  assert_norm (FStar.UInt64.fits 4); assert (SF.enabled ep.conn); SF.handshake_writer ep.conn;
  let Some traffic = h.hs_keys.ks_server_handshake_traffic in let p = src.cred.verification_point in
  let fin,body,wire = f w.alg traffic.traffic_secret h.hs_transcript in
  assert (fin == SF.tag ep.conn /\ wire == SF.wire ep.conn);
  checkpoint ep.conn; exact tab p h fin (B.append h.hs_transcript body);
  let E.Server (Clock.Tick fuel) = ep.pc in let q = E.server_finished_write src ep av cap in
  let z = issue tab f p ep av cap in
  assert (q.local'.conn == sent ep.conn fin body wire /\ q.local'.pc == z.local'.pc);
  let e = SF.entry p ep.conn in singleton e;
  assert (e.observation == Mil.observation p h fin);
  assert (q.milestones == Ledger.events [e])

let kernel (#n:nat) (tab:I.tables n) (f:functions n) (p:N.point) (tail:N.kernel E.local) =
  EE.dispatch (selected n) (fun ep av cap -> issue tab f p ep av cap) tail

let scheduled (#n:nat) (tab:I.tables n) (f:functions n) (tail:N.kernel E.local) (src:Auth.source)
  (b:N.limits) (w:N.world E.local) (i:N.sid) (c:N.cell E.local{w.at i == Some c /\ c.side == N.Server /\ c.live /\
    selected n c.local /\ E.synchronized c.local /\
    ST.server_end_to_end_invariant c.local.conn /\ c.local.conn.cs_model.model_config == src.cfg})
  (o cap:nat{cap <= w.output_left /\ w.work_left > 0}) :
  Lemma (let av = min o (B.length c.pending) in let work = min b.per_drive w.work_left in let act = N.Drive i o cap in
    SF.enabled c.local.conn /\ N.step b (kernel tab f src.cred.verification_point tail) w act ==
      N.drive_answer w i c av cap work act (E.server_finished_write src c.local av cap)) =
  native tab f src c.local (min o (B.length c.pending)) cap;
  N.scheduled_drive b (kernel tab f src.cred.verification_point tail) w i c o cap

let after_verify (n:nat) (cv:CV.functions) (src:Auth.source)
  (ep:E.local{CV.selected ep /\ E.synchronized ep /\ ST.server_end_to_end_invariant ep.conn /\ ep.conn.cs_model.model_config == src.cfg})
  (av cap:nat) :
  Lemma (let q = CV.issue cv ep av cap in let h = q.local'.conn.cs_model.model_handshake in
    q.outcome == N.Running /\ B.length h.hs_transcript + 36 <= Bounds.max_transcript_len /\ bounded n h /\
    (match h.hs_keys.ks_server_handshake_traffic with | Some k -> B.length k.traffic_secret == 32 | _ -> False) ==>
    selected n q.local') =
  CV.next_finished cv src ep av cap;
  let h = ep.conn.cs_model.model_handshake in let w = ep.conn.cs_model.model_record.record_write in
  let Some k = w.key in let Some iv = w.static_iv in let Some s = h.hs_certificate_verify in
  let body,wire = cv w.alg k iv s.TLS13.Wire.Generated.CertificateVerify.signature in
  let q = CV.issue cv ep av cap in assert (q.local'.conn == CV.sent ep.conn s body wire)

let after_production (#n:nat) (tab:I.tables n) (f:functions n) (p:N.point)
  (ep:E.local{selected n ep /\ Some? ep.conn.cs_model.model_handshake.hs_keys.ks_master_secret /\
    None? ep.conn.cs_model.model_handshake.hs_keys.ks_server_application_traffic}) (av cap:nat) :
  Lemma (let q = issue tab f p ep av cap in q.outcome == N.Running ==>
    I.selected n q.local' /\ TLS13.Impl.Server.Schedule.installation_kind q.local'.conn == Some ST.LocalInstallServerApplicationTrafficKeys) =
  let E.Server (Clock.Tick fuel) = ep.pc in let m = ep.conn.cs_model in let h = m.model_handshake in
  let Some t = h.hs_keys.ks_server_handshake_traffic in let fin,body,wire = f m.model_record.record_write.alg t.traffic_secret h.hs_transcript in
  let after = sent ep.conn fin body wire in let q = issue tab f p ep av cap in
  assert (q.local'.conn == after /\ after.cs_model.model_control == S.ControlHandshaking S.HsServerFinishedSent);
  let pc = if cap >= B.length wire then Clock.boundary (fuel-1) after else Clock.Stop Stop.HandshakeTransportFailed in
  assert (q.local'.pc == E.Server pc /\ q.outcome == Clock.public_status pc);
  if fuel = 1 then () else assert (Clock.boundary (fuel-1) after == Clock.Tick (fuel-1))
