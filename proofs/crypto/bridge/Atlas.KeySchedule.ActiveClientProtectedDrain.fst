module Atlas.KeySchedule.ActiveClientProtectedDrain

open FStar.List.Tot

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveClientClock
module G = Atlas.KeySchedule.ActiveFragment
module CI = Atlas.KeySchedule.ClientInput
module CV = Atlas.KeySchedule.ClientAuthenticationInput
module A = Atlas.KeySchedule.ActiveClientAcceptanceLaw
module P = Atlas.KeySchedule.ActiveProductionLaw
module I = Atlas.KeySchedule.ActiveInstallLaw
module F = Atlas.KeySchedule.Finished
module X = Atlas.KeySchedule.Encoding
module D = Atlas.KeySchedule.ActiveClientDrain
module J = Atlas.KeySchedule.ActiveClientJournal
module Read = Atlas.KeySchedule.ActiveClientReadQuantum
module Room = Atlas.KeySchedule.ActivePairReaderRoom
module S = TLS13.Spec.StateMachine
module C = TLS13.Impl.Client
module R = TLS13.Record.Spec
module B = TLS13.Bytes
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module Sem = TLS13.Wire.Semantics
module Reach = TLS13.Spec.StateMachine.Reachability

noeq type tools (n leaf:nat) = {
  parse:p:G.parser{G.parses 16640 p};
  mac:f:F.builder{F.realizes n f};
  cv:f:CV.builder{CV.realizes n f};
  installs:I.tables n;
  point:A.decoder leaf
}

let selected (n leaf:nat) (st:S.connection_state) =
  let h = st.cs_model.model_handshake in
  st.cs_model.model_config.config_role = S.ClientEndpoint && Room.reading st.cs_model.model_control &&
  P.bounded n h && Some? h.hs_keys.ks_master_secret &&
  (match h.hs_keys.ks_server_handshake_traffic with | Some v -> B.length v.traffic_secret = 32 | None -> false) &&
  (match h.hs_validated_peer with | Some v -> B.length v.TLS13.X509.Spec.leaf_public_key <= leaf | None -> true)

let gate (#n #leaf:nat) (f:tools n leaf) (st:S.connection_state{selected n leaf st}) :
  g:G.ready{G.agrees st g} =
  let h = st.cs_model.model_handshake in let Some t = h.hs_keys.ks_server_handshake_traffic in
  G.gate_exact st n f.mac t.traffic_secret;
  CI.ready f.mac (CI.structural st) st.cs_model.model_record.record_read.seq (X.from_bytes h.hs_transcript) (X.encode t.traffic_secret)

let input (#n #leaf:nat) (f:tools n leaf) (t:B.bytes{B.length t <= n}) :
  b:B.bytes{b == TLS13.Handshake.Spec.certificate_verify_input (TLS13.Transcript.hash t)} =
  X.bytes_inverse t;
  X.bytes_inverse (TLS13.Handshake.Spec.certificate_verify_input (TLS13.Transcript.hash t));
  X.to_bytes (f.cv (X.from_bytes t))

private let next_eq (st:S.connection_state) (msg:M.handshake_msg) (count:nat)
  (after:S.connection_state) : Lemma
  (requires C.pending_prefix st == Some (msg,count) /\ C.protected_drain_ready st msg count /\
    S.step_protected_handshake st.cs_model (C.pending_step st msg count) == Some after.cs_model /\
    after.cs_event_log == st.cs_event_log @ [S.ConnProtectedHandshake (C.pending_step st msg count)] /\
    after.cs_wire_log == st.cs_wire_log)
  (ensures after == D.next st) =
  FStar.Seq.lemma_eq_intro B.empty FStar.Seq.empty;
  FStar.Seq.append_empty_r st.cs_wire_log.raw_received; FStar.Seq.append_empty_r st.cs_wire_log.raw_sent;
  let out = TLS13.Impl.ConnectionState.Model.protected_handshake_state st (C.pending_step st msg count) B.empty in
  assert (out.cs_wire_log == st.cs_wire_log);
  assert (out == after);
  match C.pending_prefix st with | Some (_,_) -> () | None -> false_elim ()

private let accepted (st after:S.connection_state) (e:S.conn_event) : Lemma
  (requires J.journal st == Some (st.cs_model,None) /\ st.cs_model.model_config.config_role == S.ClientEndpoint /\
    after.cs_model.model_config == st.cs_model.model_config /\ S.step_model st.cs_model e == Some after.cs_model /\
    after.cs_event_log == st.cs_event_log @ [e] /\ after.cs_model.model_control == S.ControlHandshaking S.HsServerFinishedVerified /\
    Some? after.cs_model.model_handshake.hs_keys.ks_master_secret)
  (ensures Read.events st after == Some [Atlas.KeySchedule.ActiveClientMilestone.milestone after.cs_model.model_handshake]) =
  J.append_event st after e

// What the drive that verifies the server Finished changes: it installs the
// server application read key and moves to HsServerFinishedVerified, and
// leaves the writer, the client's handshake and application secrets, the
// master secret and the client Finished untouched.
let finished_shape (st after:S.connection_state) : prop =
  let h0 = st.cs_model.model_handshake in let h1 = after.cs_model.model_handshake in
  after.cs_model.model_record.S.record_write == st.cs_model.model_record.S.record_write /\
  h1.S.hs_keys.S.ks_client_handshake_traffic == h0.S.hs_keys.S.ks_client_handshake_traffic /\
  h1.S.hs_keys.S.ks_client_application_traffic == h0.S.hs_keys.S.ks_client_application_traffic /\
  h1.S.hs_keys.S.ks_master_secret == h0.S.hs_keys.S.ks_master_secret /\
  Some? h1.S.hs_keys.S.ks_server_application_traffic /\ h1.S.hs_client_finished == h0.S.hs_client_finished /\
  after.cs_model.model_control == S.ControlHandshaking S.HsServerFinishedVerified

let deliver (#n #leaf:nat) (f:tools n leaf) (st:S.connection_state{selected n leaf st})
  (msg:M.handshake_msg{M.Certificate? msg \/ M.CertificateVerify? msg \/ M.Finished? msg})
  (count:nat{C.pending_prefix st == Some (msg,count) /\ C.protected_drain_ready st msg count}) :
  Tot (p:(S.connection_state & list (N.milestone N.Client)){
    let after,events = p in let ev = S.ConnProtectedHandshake (C.pending_step st msg count) in
    after == D.next st /\ S.step_model st.cs_model ev == Some after.cs_model /\
    after.cs_event_log == st.cs_event_log @ [ev] /\ after.cs_model.model_config == st.cs_model.model_config /\
    (match msg with
     | M.Finished _ -> B.length after.cs_model.model_handshake.hs_transcript <= n /\ events == [A.mark f.installs f.point st.cs_model.model_handshake after.cs_model.model_handshake.hs_transcript] /\
       finished_shape st after
     | _ -> events == [] /\ after.cs_model.model_control <> S.ControlHandshaking S.HsServerFinishedVerified) /\
    (Reach.connection_state_consistent st ==> Read.events st after == Some events)}) =
  let m = st.cs_model in let h = m.model_handshake in let b = G.project m in let rem = G.leftover b in
  Atlas.KeySchedule.ActivePairDrainState.prefix rem msg count;
  let through = B.append h.hs_transcript (B.take count rem) in
  let model,events = match msg with
    | M.Certificate cert ->
      let leaf = match Sem.certificate_entries cert with | [] -> None | v::_ -> Some v in
      S.with_handshake_stage m {h with S.hs_certificate=Some cert;hs_transcript=through;
        hs_buffers={h.hs_buffers with S.hb_certificate_leaf_der=leaf}} S.HsCertificateReceived,[]
    | M.CertificateVerify cv ->
      S.with_handshake_stage m {h with S.hs_certificate_verify=Some cv;hs_transcript=through;
        hs_buffers={h.hs_buffers with S.hb_certificate_verify_input=Some (input f h.hs_transcript)}} S.HsCertificateVerifyReceived,[]
    | M.Finished tag ->
      TLS13.Impl.Server.Send.lemma_serialize_handshake_finished_len tag;
      let Some master = h.hs_keys.ks_master_secret in let alg = S.negotiated_aead_alg h in
      let mat = f.installs S.TrafficApplication S.TrafficWrite alg master through in
      let recs = {m.model_record with S.record_read=R.install_keys m.model_record.record_read R.Application alg mat.traffic_key mat.traffic_iv} in
      S.with_handshake_stage {m with S.model_record=recs} {h with S.hs_server_finished=Some tag;hs_server_finished_verified=true;
        hs_transcript=through;hs_keys={h.hs_keys with S.ks_server_application_traffic=Some mat}} S.HsServerFinishedVerified,
      [A.mark f.installs f.point h through]
    | _ -> false_elim () in
  let op = C.pending_step st msg count in let model = S.set_pending_protected_handshake model b.bytes (b.parsed+count) in
  assert (through == B.append h.hs_transcript (W.serialize_handshake msg));
  (match msg with
   | M.Certificate _ -> assert (S.step_protected_handshake m op == Some model)
   | M.CertificateVerify _ -> assert (S.step_protected_handshake m op == Some model)
   | M.Finished _ -> assert (S.step_protected_handshake m op == Some model)
   | _ -> false_elim ());
  assert (S.step_protected_handshake m op == Some model);
  FStar.Seq.append_empty_r st.cs_wire_log.raw_received; FStar.Seq.append_empty_r st.cs_wire_log.raw_sent;
  let after = {st with S.cs_model=model;cs_event_log=st.cs_event_log @ [S.ConnProtectedHandshake op]} in
  next_eq st msg count after;
  let exact () : Lemma (Reach.connection_state_consistent st ==> Read.events st after == Some events) =
    if Reach.connection_state_consistent st then (
      Atlas.KeySchedule.ActivePairReaderReceipt.unread st;
      J.append_event st after (S.ConnProtectedHandshake op);
      match msg with
      | M.Finished _ ->
        Atlas.KeySchedule.ActiveHelloBuffers.reachable st;
        accepted st after (S.ConnProtectedHandshake op);
        assert (after.cs_model.model_handshake.hs_transcript == through);
        assert (events == [A.mark f.installs f.point h through]);
        A.mark_post f.installs f.point h after.cs_model.model_handshake
      | _ -> ()) in
  exact (); after,events

let run (#n #leaf:nat) (f:tools n leaf) (st:S.connection_state{selected n leaf st}) :
  Tot (p:(S.connection_state & list (N.milestone N.Client)){
    fst p == D.next st /\ (Reach.connection_state_consistent st ==> Read.events st (fst p) == Some (snd p)) /\
    (Cons? (snd p) ==> B.length (fst p).cs_model.model_handshake.hs_transcript <= n /\ snd p == [A.mark f.installs f.point st.cs_model.model_handshake (fst p).cs_model.model_handshake.hs_transcript] /\ finished_shape st (fst p)) /\
    (Nil? (snd p) ==> fst p == st \/ (fst p).cs_model.model_control <> S.ControlHandshaking S.HsServerFinishedVerified)}) =
  let b = G.project st.cs_model in let rem = G.leftover b in let g = gate f st in
  if b.parsed < B.length b.bytes && B.length rem <= 16640 then (
    assert (f.parse rem == G.syntax_spec rem);
    assert (C.pending_prefix st == (f.parse rem).prefix);
    match (f.parse rem).prefix with
    | Some (m,k) ->
      eliminate forall msg count. g msg count <==> TLS13.Impl.Handle.Handshake.protected_receive_ready st msg count with m k
    | None -> ());
  match G.drain f.parse g b with
  | G.Deliver m k -> deliver f st m k
  | _ ->
    let quiet () : Lemma (Reach.connection_state_consistent st ==> Read.events st st == Some []) =
      if Reach.connection_state_consistent st then Atlas.KeySchedule.ActivePairReaderReceipt.unread st in
    quiet (); st,[]

let enabled (n leaf:nat) (ep:E.local) =
  (match ep.pc with | E.Client (K.Drain _) -> true | _ -> false) && selected n leaf ep.conn

let issue (#n #leaf:nat) (f:tools n leaf) (ep:E.local{enabled n leaf ep}) (av cap:nat) :
  q:N.quantum E.local N.Client av cap{q.attempts == []} =
  let E.Client (K.Drain ticks) = ep.pc in let after,events = run f ep.conn in
  let pc = K.boundary (ticks-1) after in
  E.retain ep #av #cap (pc,{N.local'=after;consumed=0;emitted=B.empty;draws=[];attempts=[];
    milestones=events;outcome=K.public_status pc})

let native (#n #leaf:nat) (f:tools n leaf)
  (ep:E.local{enabled n leaf ep /\ E.synchronized ep /\ Reach.connection_state_consistent ep.conn})
  (hist:TLS13.Crypto.RandomTrace.trace) (av cap:nat) :
  Lemma (issue f ep av cap == E.client_drain ep hist av cap) =
  let _,_ = run f ep.conn in ()

module Dist = SSProve.Distribution

let kernel (#n #leaf:nat) (f:tools n leaf) (tail:N.kernel E.local) =
  let drive (role:N.role) (ep:E.local) (hist:N.rng_history) (bs:B.bytes) (cap work:nat) :
    Tot (d:N.law (N.quantum E.local role (B.length bs) cap){Dist.supported d (fun q -> length q.attempts <= work)}) =
    match role as r returns (d:N.law (N.quantum E.local r (B.length bs) cap){Dist.supported d (fun q -> length q.attempts <= work)}) with
    | N.Server -> tail.drive N.Server ep hist bs cap work
    | N.Client -> if work > 0 && enabled n leaf ep then Dist.Return (issue f ep (B.length bs) cap)
      else tail.drive N.Client ep hist bs cap work in
  {tail with N.drive=drive}
