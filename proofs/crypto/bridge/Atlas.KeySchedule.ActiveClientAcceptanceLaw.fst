module Atlas.KeySchedule.ActiveClientAcceptanceLaw

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveClientClock
module I = Atlas.KeySchedule.ActiveInstallLaw
module P = Atlas.KeySchedule.ActiveProductionLaw
module Mil = Atlas.KeySchedule.ActiveClientMilestone
module J = Atlas.KeySchedule.ActivePairReaderReceipt
module V = Atlas.KeySchedule.ActiveClientFinishedStep
module Fin = Atlas.KeySchedule.Finite
module Enc = Atlas.KeySchedule.Encoding
module S = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module M = TLS13.Impl.ConnectionState.Model
module CL = TLS13.ConnectionLog
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module Raw = TLS13.Crypto.RawKey
module W = TLS13.Wire.Spec
module Msg = TLS13.Messages
module CT = TLS13.Impl.Client.Types
module Client = TLS13.Impl.Client
module DS = TLS13.Impl.Client.Driver.State
module RT = TLS13.Crypto.RandomTrace
module D = SSProve.Distribution
module L = FStar.List.Tot

let point (leaf:B.bytes) : GTot (option N.point) =
  match C.certificate_raw_public_key leaf with | Some (Raw.RawP256 p) -> if B.length p = 64 then Some p else None
  | _ -> None

type decoder (bound:nat) = leaf:B.bytes{B.length leaf <= bound} -> Tot (p:option N.point{p == point leaf})
let concrete (bound:nat) : GTot (decoder bound) =
  let tab = Fin.tabulate bound (fun b -> point (Enc.to_bytes b)) None in
  fun leaf -> Enc.bytes_inverse leaf; tab (Enc.from_bytes leaf)

let selected (n bound:nat) (ep:E.local) =
  let m = ep.conn.cs_model in let h = m.model_handshake in
  (match ep.pc with | E.Client (K.Tick _) -> true | _ -> false) && m.model_config.config_role = S.ClientEndpoint &&
  m.model_control = S.ControlHandshaking S.HsServerFinishedReceived && not h.hs_server_finished_verified && Some? h.hs_server_finished &&
  B.length h.hs_transcript + 36 <= TLS13.Impl.ConnectionState.Bounds.max_transcript_len && P.bounded n h &&
  Some? h.hs_keys.ks_master_secret &&
  (match h.hs_keys.ks_server_handshake_traffic with | Some t -> B.length t.traffic_secret = 32 | _ -> false) &&
  (match h.hs_validated_peer with | Some p -> B.length p.TLS13.X509.Spec.leaf_public_key <= bound | None -> true)

let mark (#n #bound:nat) (tab:I.tables n) (decode:decoder bound) (h:S.handshake_state{P.bounded n h /\
    Some? h.hs_keys.ks_master_secret /\ (match h.hs_validated_peer with | Some p -> B.length p.TLS13.X509.Spec.leaf_public_key <= bound | None -> True)})
  (through:B.bytes{B.length through <= n}) : N.milestone N.Client =
  let a = S.negotiated_aead_alg h in let Some master = h.hs_keys.ks_master_secret in
  let keys = {N.client_app=(tab S.TrafficApplication S.TrafficRead a master through).traffic_secret;
    server_app=(tab S.TrafficApplication S.TrafficWrite a master through).traffic_secret} in
  match h.hs_validated_peer with | None -> N.VerifiedOutsideProfile keys | Some peer ->
    match decode peer.leaf_public_key with | None -> N.VerifiedOutsideProfile keys | Some p ->
      match P.observation tab p h through with | None -> N.VerifiedOutsideProfile keys | Some a -> N.VerifiedServerFinished a

let checked (st:S.connection_state) (fin:C.digest32) (body:B.bytes{body == W.serialize_handshake (Msg.Finished fin)}) :
  out:S.connection_state{out == M.verified_server_finished_state st fin} =
  let m = st.cs_model in let h = m.model_handshake in
  let after = {h with S.hs_server_finished=Some fin;hs_server_finished_verified=true;hs_transcript=B.append h.hs_transcript body} in
  {S.cs_model=S.with_handshake_stage m after S.HsServerFinishedVerified;cs_event_log=st.cs_event_log @ [S.ConnLocalEvent (S.LocalVerifyFinished fin)];
   cs_wire_log={CL.raw_sent=B.append st.cs_wire_log.raw_sent B.empty;raw_received=B.append st.cs_wire_log.raw_received B.empty}}

let issue (#n #bound:nat) (tab:I.tables n) (codec:P.functions n) (decode:decoder bound)
  (ep:E.local{selected n bound ep}) (av cap:nat) : q:N.quantum E.local N.Client av cap{q.attempts == []} =
  let E.Client (K.Tick ticks) = ep.pc in let h = ep.conn.cs_model.model_handshake in
  let Some fin = h.hs_server_finished in let Some key = h.hs_keys.ks_server_handshake_traffic in
  let tag,body,_ = codec (S.negotiated_aead_alg h) key.traffic_secret h.hs_transcript in
  let pc,after,events = if fin = tag then K.Drain ticks,checked ep.conn fin body,[mark tab decode h (B.append h.hs_transcript body)]
    else K.Stop DS.DriverWorkflowStepFailed,M.local_fail_state ep.conn M.tls_bad_finished_error,[] in
  E.retain ep #av #cap (pc,{N.local'=after;consumed=0;emitted=B.empty;draws=[];attempts=[];milestones=events;outcome=K.public_status pc})

let mark_post (#n #bound:nat) (tab:I.tables n) (decode:decoder bound)
  (h:S.handshake_state{P.bounded n h /\ Atlas.KeySchedule.ActiveHelloBuffers.buffers h /\ Some? h.hs_keys.ks_master_secret /\
    (match h.hs_validated_peer with | Some p -> B.length p.TLS13.X509.Spec.leaf_public_key <= bound | None -> True)})
  (post:S.handshake_state{post.hs_client_hello == h.hs_client_hello /\ post.hs_server_hello == h.hs_server_hello /\
    post.hs_certificate_verify == h.hs_certificate_verify /\ post.hs_validated_peer == h.hs_validated_peer /\
    post.hs_keys.ks_handshake_secret == h.hs_keys.ks_handshake_secret /\ post.hs_keys.ks_master_secret == h.hs_keys.ks_master_secret /\
    B.length post.hs_transcript <= n}) :
  Lemma (mark tab decode h post.hs_transcript == Mil.milestone post) =
  let a = S.negotiated_aead_alg h in let through = post.hs_transcript in
  let Some master = h.hs_keys.ks_master_secret in
  let _ = tab S.TrafficApplication S.TrafficRead a master through in let _ = tab S.TrafficApplication S.TrafficWrite a master through in
  match h.hs_validated_peer,h.hs_client_hello,h.hs_server_hello,h.hs_certificate_verify,h.hs_keys.ks_handshake_secret with
  | Some peer,Some ch,Some sh,Some cv,Some hs ->
    let _ = decode peer.TLS13.X509.Spec.leaf_public_key in
    let t = P.hello h in let _ = tab S.TrafficHandshake S.TrafficRead a hs t in let _ = tab S.TrafficHandshake S.TrafficWrite a hs t in
    (match C.certificate_raw_public_key peer.TLS13.X509.Spec.leaf_public_key,S.client_hello_kex ch C.KexX25519,S.server_hello_kex sh with
     | Some (Raw.RawP256 p),Some _,Some (|g,share|) -> if g = C.KexX25519 then () else ()
     | _ -> ())
  | _ -> ()

let mark_exact (#n #bound:nat) (tab:I.tables n) (decode:decoder bound) (ep:E.local{selected n bound ep /\ Reach.connection_state_consistent ep.conn})
  (fin:C.digest32) (body:B.bytes_of_len 36{body == W.serialize_handshake (Msg.Finished fin)}) :
  Lemma (let h = ep.conn.cs_model.model_handshake in let post = (checked ep.conn fin body).cs_model.model_handshake in
    Some? post.hs_keys.ks_master_secret /\ mark tab decode h (B.append h.hs_transcript body) == Mil.milestone post) =
  Atlas.KeySchedule.ActiveHelloBuffers.reachable ep.conn;
  mark_post tab decode ep.conn.cs_model.model_handshake (checked ep.conn fin body).cs_model.model_handshake

let native (#n #bound:nat) (tab:I.tables n) (codec:P.functions n) (decode:decoder bound)
  (ep:E.local{selected n bound ep /\ Reach.connection_state_consistent ep.conn /\ E.synchronized ep})
  (hist:RT.trace) (net:B.bytes) (av cap:nat) :
  Lemma (Client.local_action_enabled ep.conn (B.length net) 0 CT.LocalVerifyFinished /\
    issue tab codec decode ep av cap == E.client_finished ep hist net av cap) =
  let E.Client (K.Tick ticks) = ep.pc in let h = ep.conn.cs_model.model_handshake in
  let Some fin = h.hs_server_finished in let Some key = h.hs_keys.ks_server_handshake_traffic in
  let tag,body,_ = codec (S.negotiated_aead_alg h) key.traffic_secret h.hs_transcript in
  (if fin = tag then FStar.Seq.lemma_eq_intro fin tag else if FStar.Seq.equal fin tag then FStar.Seq.lemma_eq_elim fin tag);
  J.unread ep.conn; V.generates ep.conn hist net ticks;
  let q = E.client_finished ep hist net av cap in
  if fin = tag then (mark_exact tab decode ep fin body; assert (q.local'.pc == E.Client (K.Drain ticks)))
  else assert (q.local'.pc == E.Client (K.Stop DS.DriverWorkflowStepFailed))

let kernel (#n #bound:nat) (tab:I.tables n) (codec:P.functions n) (decode:decoder bound) (tail:N.kernel E.local) =
  let drive (role:N.role) (ep:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (dist:N.law (N.quantum E.local role (B.length input) cap){D.supported dist (fun q -> L.length q.attempts <= work)}) =
    match role as r returns (dist:N.law (N.quantum E.local r (B.length input) cap){D.supported dist (fun q -> L.length q.attempts <= work)}) with
    | N.Server -> tail.drive N.Server ep hist input cap work
    | N.Client -> if work > 0 && selected n bound ep then D.Return (issue tab codec decode ep (B.length input) cap)
      else tail.drive N.Client ep hist input cap work in
  {tail with N.drive=drive}
