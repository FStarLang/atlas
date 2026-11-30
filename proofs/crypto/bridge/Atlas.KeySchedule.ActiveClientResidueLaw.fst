module Atlas.KeySchedule.ActiveClientResidueLaw

(* The client's drives after it verifies the server Finished when its own
   Finished cannot be sent: plaintext is left in the protected handshake
   buffer (a Finished parsed from a record with trailing bytes), or the
   transcript has no room for the client Finished. No received message is
   legal at HsServerFinishedVerified, so a drain leaves the state unchanged.
   Once both application secrets are installed, no local action is enabled,
   reads are not allowed at this stage, and the driver's workflow stops with
   a failure. Both drives are deterministic and public, so these turns no
   longer fall through to the abstract tail kernel. *)

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveClientClock
module Drain = Atlas.KeySchedule.ActiveClientDrain
module CJ = Atlas.KeySchedule.ActiveClientJournal
module CQ = Atlas.KeySchedule.ActiveClientQuantum
module Session = Atlas.KeySchedule.ActiveClientSession
module P = Atlas.KeySchedule.ActiveTraceProjection
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module S = TLS13.Spec.StateMachine
module C = TLS13.Impl.Client
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module H = TLS13.Impl.Client.HandshakeTrace
module W = TLS13.Impl.Client.HandshakeTrace.Workflow
module Bounds = TLS13.Impl.ConnectionState.Bounds
module Reach = TLS13.Spec.StateMachine.Reachability
module RT = TLS13.Crypto.RandomTrace
module B = TLS13.Bytes
module D = SSProve.Distribution
module L = FStar.List.Tot
module SZ = FStar.SizeT

let verified (ep:E.local) : bool =
  ep.conn.cs_model.model_config.config_role = S.ClientEndpoint &&
  ep.conn.cs_model.model_control = S.ControlHandshaking S.HsServerFinishedVerified

// A drain with unparsed plaintext left after the server Finished.
let parked (ep:E.local) : bool =
  let b = ep.conn.cs_model.model_handshake.hs_buffers in
  (match ep.pc with | E.Client (K.Drain _) -> true | _ -> false) && verified ep &&
  b.hb_encrypted_server_handshake_parsed < B.length b.hb_encrypted_server_handshake_bytes

let unready (st:S.connection_state) (m:TLS13.Messages.handshake_msg) (k:nat) :
  Lemma (requires st.cs_model.model_control == S.ControlHandshaking S.HsServerFinishedVerified)
    (ensures ~(C.protected_drain_ready st m k)) = ()

let still (st:S.connection_state) :
  Lemma (requires st.cs_model.model_control == S.ControlHandshaking S.HsServerFinishedVerified)
    (ensures Drain.next st == st) =
  match C.pending_prefix st with | None -> () | Some (m,k) -> unready st m k

let parked_drain (ep:E.local{parked ep}) (av cap:nat) : N.quantum E.local N.Client av cap =
  let E.Client (K.Drain fuel) = ep.pc in let pc = K.boundary (fuel-1) ep.conn in
  E.retain ep #av #cap (pc,{N.local'=ep.conn;consumed=0;emitted=B.empty;attempts=[];draws=[];milestones=[];
    outcome=K.public_status pc})

let parked_exact (ep:E.local{parked ep /\ E.synchronized ep /\ Reach.connection_state_consistent ep.conn})
  (h:RT.trace) (av cap:nat) : Lemma (parked_drain ep av cap == E.client_drain ep h av cap) =
  still ep.conn;
  let q = E.client_drain ep h av cap in assert (q.milestones == [])

// The client Finished's enabling condition (with the 58-byte write buffer of
// the Finished layer), except for control, role and the application keys.
let sendable (st:S.connection_state) : bool =
  let m = st.cs_model in let h = m.model_handshake in let w = m.model_record.record_write in
  B.length h.hs_buffers.hb_encrypted_server_handshake_bytes = 0 &&
  h.hs_buffers.hb_encrypted_server_handshake_parsed = 0 &&
  None? h.hs_client_finished && Some? h.hs_keys.ks_client_handshake_traffic &&
  Some? w.key && Some? w.static_iv && w.seq + 1 < 18446744073709551616 &&
  B.length h.hs_transcript + 36 <= Bounds.max_transcript_len

// A Tick with both application secrets installed and the Finished not sendable.
let stalled (ep:E.local) : bool =
  let keys = ep.conn.cs_model.model_handshake.hs_keys in
  (match ep.pc with | E.Client (K.Tick _) -> true | _ -> false) && verified ep &&
  Some? keys.ks_client_application_traffic && Some? keys.ks_server_application_traffic &&
  not (sendable ep.conn)

let network : B.bytes = Seq.create 58 0uy

let none : CT.next_local_action =
  {CT.next_local_ready=false;next_local_kind=CT.LocalFail;next_local_payload=CT.LocalPayloadNone}

let nothing (st:S.connection_state) :
  Lemma (requires st.cs_model.model_config.config_role == S.ClientEndpoint /\
    st.cs_model.model_control == S.ControlHandshaking S.HsServerFinishedVerified /\
    Some? st.cs_model.model_handshake.hs_keys.ks_client_application_traffic /\
    Some? st.cs_model.model_handshake.hs_keys.ks_server_application_traffic /\ not (sendable st))
    (ensures C.next_local_action_exact st (B.length network) 0 none) =
  let one (k:CT.local_event_kind) : Lemma (~(C.local_action_enabled st (B.length network) 0 k)) =
    match k with
    | CT.LocalSendClientFinished ->
      let b = st.cs_model.model_handshake.hs_buffers in
      if B.length b.hb_encrypted_server_handshake_bytes = 0 then
        FStar.Seq.lemma_eq_intro b.hb_encrypted_server_handshake_bytes B.empty
    | _ -> () in
  assert_norm (pow2 64 == 18446744073709551616);
  FStar.Classical.forall_intro one

let step (st:S.connection_state) (h:RT.trace) : H.step =
  let resp = {CT.status=CT.NeedMoreInput; network_out_len=0sz; app_out_len=0sz} in
  let local = {DS.ready_local_action=none; ready_local_processed=false; ready_local_resp=resp; ready_local_written=0sz} in
  {H.before=st;after=st;history=h;final_history=h;action=H.Local local network B.empty}

let ready (st:S.connection_state) : prop =
  st.cs_model.model_config.config_role == S.ClientEndpoint /\
  st.cs_model.model_control == S.ControlHandshaking S.HsServerFinishedVerified /\
  Some? st.cs_model.model_handshake.hs_keys.ks_client_application_traffic /\
  Some? st.cs_model.model_handshake.hs_keys.ks_server_application_traffic /\ not (sendable st)

let generates (st:S.connection_state{ready st /\ Reach.connection_state_consistent st}) (h:RT.trace) (fuel:pos) :
  Lemma (let s = step st h in H.valid s /\ CJ.exact s.before /\ CJ.exact s.after /\
      CQ.new_milestones s == [] /\
      K.advance (K.Tick fuel) s == Some (K.Stop DS.DriverWorkflowStepFailed)) =
  nothing st;
  reveal_opaque (`%TLS13.Impl.Client.ActionTrace.signature_checked) TLS13.Impl.Client.ActionTrace.signature_checked;
  CJ.reachable st;
  match CJ.journal st with | Some (_,None) | Some (_,Some _) -> () | None -> false_elim ()

let stall (ep:E.local{stalled ep}) (av cap:nat) :
  q:N.quantum E.local N.Client av cap{q.local'.conn == ep.conn /\ q.local'.ahead == ep.ahead /\
    q.local'.physical == ep.physical /\ q.local'.pc == E.Client (K.Stop DS.DriverWorkflowStepFailed) /\
    q.outcome == N.Failure /\ q.consumed == 0 /\ q.emitted == B.empty /\ q.draws == [] /\
    q.attempts == [] /\ q.milestones == []} =
  E.retain ep #av #cap (K.Stop DS.DriverWorkflowStepFailed,{N.local'=ep.conn;consumed=0;emitted=B.empty;
    draws=[];attempts=[];milestones=[];outcome=N.Failure})

let stall_sound (ep:E.local{stalled ep /\ Check.domain N.Client ep}) (av cap:nat) :
  Lemma (Check.sound ep (stall ep av cap)) =
  let E.Client (K.Tick fuel) = ep.pc in
  generates ep.conn [] fuel;
  let s = step ep.conn [] in
  let q = stall ep av cap in
  introduce exists (a:H.step). H.valid a /\ CJ.exact a.before /\ CJ.exact a.after /\
    a.before == ep.conn /\ a.after == (P.quantum E.project q).local' /\
    CQ.new_milestones a == (P.quantum E.project q).milestones with s and ()

let parked_sound (ep:E.local{parked ep /\ Check.domain N.Client ep}) (av cap:nat) :
  Lemma (Check.sound ep (parked_drain ep av cap)) =
  assert (CT.connection_control_not_failed ep.conn);
  parked_exact ep [] av cap;
  let _ = E.client_drain ep [] av cap in ()

let kernel (tail:N.kernel E.local) =
  let drive (role:N.role) (ep:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (dist:N.law (N.quantum E.local role (B.length input) cap){D.supported dist (fun q -> L.length q.attempts <= work)}) =
    match role as r returns (dist:N.law (N.quantum E.local r (B.length input) cap){D.supported dist (fun q -> L.length q.attempts <= work)}) with
    | N.Server -> tail.drive N.Server ep hist input cap work
    | N.Client -> if work = 0 then tail.drive N.Client ep hist input cap work else
      if parked ep then D.Return (parked_drain ep (B.length input) cap)
      else if stalled ep then D.Return (stall ep (B.length input) cap)
      else tail.drive N.Client ep hist input cap work in
  {tail with N.drive=drive}

let preserves (tail:N.kernel E.local{Guard.implements Check.domain tail E.project Check.spec}) :
  Lemma (Guard.implements Check.domain (kernel tail) E.project Check.spec) =
  let k = kernel tail in
  introduce forall (r:N.role) (ep:E.local) (h:N.rng_history) (bs:B.bytes) (cap w:nat). Check.domain r ep ==>
    D.supported (k.drive r ep h bs cap w) (fun q -> Check.domain r q.local' /\
      Check.spec r (E.project ep) h bs cap w (P.quantum E.project q))
  with (if Check.domain r ep then (
    Guard.at Check.domain E.project Check.spec tail r ep h bs cap w;
    match r with | N.Server -> () | N.Client ->
    let av = B.length bs in
    if w > 0 && parked ep then (
      parked_sound ep av cap;
      assert (k.drive N.Client ep h bs cap w == D.Return #(N.quantum E.local N.Client av cap) (parked_drain ep av cap)))
    else if w > 0 && stalled ep then (
      stall_sound ep av cap;
      assert (k.drive N.Client ep h bs cap w == D.Return #(N.quantum E.local N.Client av cap) (stall ep av cap)))))

let pass (tail:N.kernel E.local) (ep:E.local) (h:N.rng_history) (input:B.bytes) (cap w:nat) :
  Lemma (requires w = 0 \/ (not (parked ep) /\ not (stalled ep)))
    (ensures (kernel tail).N.drive N.Client ep h input cap w == tail.N.drive N.Client ep h input cap w) = ()

let server (tail:N.kernel E.local) (ep:E.local) (h:N.rng_history) (input:B.bytes) (cap w:nat) :
  Lemma ((kernel tail).N.drive N.Server ep h input cap w == tail.N.drive N.Server ep h input cap w) = ()
