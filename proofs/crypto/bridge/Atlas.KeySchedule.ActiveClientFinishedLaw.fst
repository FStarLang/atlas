module Atlas.KeySchedule.ActiveClientFinishedLaw

(* A concrete kernel layer for the honest client's Finished send. After the
   client has verified the server Finished and installed both application
   traffic secrets, its next Tick seals its own Finished under the client
   handshake traffic key (writer sequence 0). This layer computes that record
   with a tabulated, total codec and is proved equal to the native endpoint
   step, so the turn no longer falls through to the abstract tail. *)

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveClientClock
module FW = Atlas.KeySchedule.ActiveClientFinishedWrite
module FO = Atlas.KeySchedule.ClientFinishedOutput
module Send = TLS13.Impl.ConnectionState.LocalSend
module CM = TLS13.Impl.ConnectionState.Model
module Bounds = TLS13.Impl.ConnectionState.Bounds
module S = TLS13.Spec.StateMachine
module R = TLS13.Record.Spec
module C = TLS13.Crypto.Spec
module Keys = TLS13.Keys
module B = TLS13.Bytes
module W = TLS13.Wire.Spec
module Msg = TLS13.Messages
module CL = TLS13.ConnectionLog
module F = Atlas.KeySchedule.Finite
module X = Atlas.KeySchedule.Encoding
module Records = Atlas.KeySchedule.Records
module CT = TLS13.Impl.Client.Types
module CDS = TLS13.Impl.Client.Driver.State
module Client = TLS13.Impl.Client
module Reach = TLS13.Spec.StateMachine.Reachability
module D = SSProve.Distribution
module L = FStar.List.Tot
module SZ = FStar.SizeT

type payload = C.digest32 & B.bytes_of_len 36 & B.bytes
let payload_for (a:C.aead_alg) (traffic t:B.bytes) : GTot payload =
  let fin = Keys.finished_verify_data traffic (C.sha256 t) in
  TLS13.Impl.Server.Send.lemma_serialize_handshake_finished_len fin;
  let body = W.serialize_handshake (Msg.Finished fin) in fin,body,Records.packet a 0 traffic body

type codec (n:nat) (a:C.aead_alg) = k:B.bytes_of_len 32 -> t:B.bytes{B.length t <= n} ->
  Tot (v:payload{v == payload_for a k t})
type functions (n:nat) = a:C.aead_alg -> Tot (codec n a)
private let table (n:nat) (a:C.aead_alg) : GTot (codec n a) =
  let tab = F.tabulate2 32 n (fun k t -> payload_for a (X.to_bytes k) (X.to_bytes t)) (payload_for a B.empty B.empty) in
  fun k t -> X.bytes_inverse k; X.bytes_inverse t; tab (X.from_bytes k) (X.from_bytes t)
let concrete (n:nat) : GTot (functions n) =
  let aes = table n C.AEAD_AES128_GCM in let cha = table n C.AEAD_CHACHA20_POLY1305 in
  fun a -> match a with | C.AEAD_AES128_GCM -> aes | C.AEAD_CHACHA20_POLY1305 -> cha

let network : n:SZ.t{SZ.v n == 58} = 58sz

let selected (n:nat) (ep:E.local) =
  let m = ep.conn.cs_model in let h = m.model_handshake in let w = m.model_record.record_write in
  (match ep.pc with | E.Client (K.Tick _) -> true | _ -> false) &&
  m.model_config.config_role = S.ClientEndpoint &&
  m.model_control = S.ControlHandshaking S.HsServerFinishedVerified &&
  B.length h.hs_buffers.hb_encrypted_server_handshake_bytes = 0 &&
  h.hs_buffers.hb_encrypted_server_handshake_parsed = 0 &&
  None? h.hs_client_finished &&
  (match h.hs_keys.ks_client_handshake_traffic with | Some k -> B.length k.traffic_secret = 32 | None -> false) &&
  Some? h.hs_keys.ks_client_application_traffic && Some? h.hs_keys.ks_server_application_traffic &&
  Some? w.key && Some? w.static_iv && w.seq = 0 &&
  B.length h.hs_transcript <= n && B.length h.hs_transcript + 36 <= Bounds.max_transcript_len

let sent (st:S.connection_state) (fin:C.digest32) (body:B.bytes{body == W.serialize_handshake (Msg.Finished fin)}) (wire:B.bytes) :
  out:S.connection_state{out == CM.sent_client_finished_state st fin wire} =
  let m = st.cs_model in let h = m.model_handshake in
  let hs = {h with S.hs_client_finished=Some fin;hs_transcript=B.append h.hs_transcript body} in
  {S.cs_model={m with S.model_control=S.ControlApplicationData;
     model_record=S.install_client_application_write_after_finished m.model_record h.hs_keys;model_handshake=hs};
   cs_wire_log={CL.raw_sent=B.append st.cs_wire_log.raw_sent wire;raw_received=B.append st.cs_wire_log.raw_received B.empty};
   cs_event_log=st.cs_event_log @ [S.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=Msg.TlsHandshake (Msg.Finished fin)}]}

let cursor (fuel:pos) (wire:B.bytes) (cap:nat) : K.cursor =
  if B.length wire <= cap then K.Drain fuel else K.Stop CDS.DriverWorkflowStepFailed

let issue (#n:nat) (f:functions n) (ep:E.local{selected n ep}) (av cap:nat) :
  q:N.quantum E.local N.Client av cap{q.attempts == [] /\ q.draws == [] /\ q.milestones == [] /\ q.consumed == 0} =
  let E.Client (K.Tick fuel) = ep.pc in let m = ep.conn.cs_model in let h = m.model_handshake in
  let Some t = h.hs_keys.ks_client_handshake_traffic in
  let fin,body,wire = f m.model_record.record_write.alg t.traffic_secret h.hs_transcript in
  let pc = cursor fuel wire cap in
  E.retain ep #av #cap (pc,{N.local'=sent ep.conn fin body wire;consumed=0;emitted=B.take (min cap (B.length wire)) wire;
    attempts=[];draws=[];milestones=[];outcome=E.status (E.Client pc)})

let native (#n:nat) (f:functions n) (ep:E.local{selected n ep /\ E.synchronized ep /\ Reach.connection_state_consistent ep.conn})
  (av cap:nat) :
  Lemma (Client.local_action_enabled ep.conn (SZ.v network) 0 CT.LocalSendClientFinished /\
    issue f ep av cap == E.client_finished_write ep [] network av cap) =
  let st = ep.conn in let m = st.cs_model in let h = m.model_handshake in let w = m.model_record.record_write in
  assert_norm (FStar.UInt64.fits 1);
  assert (Seq.equal h.hs_buffers.hb_encrypted_server_handshake_bytes B.empty);
  assert (Send.client_finished_ready st 58);
  assert (Client.local_action_enabled st (SZ.v network) 0 CT.LocalSendClientFinished);
  FW.handshake_writer st 58;
  let Some t = h.hs_keys.ks_client_handshake_traffic in
  let fin,body,wire = f w.alg t.traffic_secret h.hs_transcript in
  assert (fin == FW.message st);
  assert (wire == FW.produce st 58);
  let E.Client (K.Tick fuel) = ep.pc in
  let q = E.client_finished_write ep [] network av cap in let z = issue f ep av cap in
  assert (q.local'.conn == z.local'.conn);
  assert (q.local'.pc == z.local'.pc);
  assert (q.emitted == z.emitted);
  assert (q.local' == z.local')

let kernel (#n:nat) (f:functions n) (tail:N.kernel E.local) =
  let drive (role:N.role) (ep:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (dist:N.law (N.quantum E.local role (B.length input) cap){D.supported dist (fun q -> L.length q.attempts <= work)}) =
    match role as r returns (dist:N.law (N.quantum E.local r (B.length input) cap){D.supported dist (fun q -> L.length q.attempts <= work)}) with
    | N.Server -> tail.drive N.Server ep hist input cap work
    | N.Client -> if work = 0 then tail.drive N.Client ep hist input cap work else
      if selected n ep then D.Return (issue f ep (B.length input) cap)
      else tail.drive N.Client ep hist input cap work in
  {tail with N.drive=drive}

module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module Guard = Atlas.KeySchedule.ActiveInitializedProjection

let preserves (#n:nat) (f:functions n)
  (tail:N.kernel E.local{Guard.implements Check.domain tail E.project Check.spec}) :
  Lemma (Guard.implements Check.domain (kernel f tail) E.project Check.spec) =
  let k = kernel f tail in
  introduce forall (r:N.role) (ep:E.local) (h:N.rng_history) (bs:B.bytes) (cap w:nat). Check.domain r ep ==>
    D.supported (k.drive r ep h bs cap w) (fun q -> Check.domain r q.local' /\
      Check.spec r (E.project ep) h bs cap w (Atlas.KeySchedule.ActiveTraceProjection.quantum E.project q))
  with (if Check.domain r ep then (
    Guard.at Check.domain E.project Check.spec tail r ep h bs cap w;
    match r with | N.Server -> () | N.Client ->
    if w > 0 && selected n ep then (
      let av = B.length bs in
      assert (CT.connection_control_not_failed ep.conn);
      native f ep av cap;
      let q = E.client_finished_write ep [] network av cap in assert (Check.sound ep q);
      assert (k.drive N.Client ep h bs cap w == D.Return #(N.quantum E.local N.Client av cap) q))))
