module Atlas.KeySchedule.ActivePairReaderFrameState

module CS = TLS13.Spec.StateMachine
module Rec = TLS13.Record.Spec
module Room = Atlas.KeySchedule.ActivePairReaderRoom
module M = TLS13.Messages
module CL = TLS13.ConnectionLog
module G = Atlas.KeySchedule.ActiveFragment
module Client = TLS13.Impl.Client
module DR = TLS13.Impl.Client.DrainReplay
module RD = Atlas.KeySchedule.ActiveClientRecord
module CT = TLS13.Impl.Client.Types
module CI = Atlas.KeySchedule.ClientInput
module E = Atlas.KeySchedule.Encoding
module B = TLS13.Bytes
module Reach = TLS13.Spec.StateMachine.Reachability

let same (m n:CS.connection_model) =
  m.model_config == n.model_config /\ m.model_handshake.hs_keys == n.model_handshake.hs_keys /\
  m.model_record.record_read.epoch == n.model_record.record_read.epoch /\
  m.model_record.record_read.alg == n.model_record.record_read.alg

let next (m n:CS.connection_model) =
  n.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified \/
    (Room.reading n.model_control /\ same m n)

private let protected_step (m n:CS.connection_model) (op:CS.protected_handshake_step) :
  Lemma (requires Room.reading m.model_control /\ CS.step_model m (CS.ConnProtectedHandshake op) == Some n)
    (ensures next m n) =
  if op.protected_handshake_buffering then () else
  match CS.step_handshake_message m CL.Received op.protected_handshake_message with
  | None -> false_elim ()
  | Some plain ->
    (match op.protected_handshake_message with
    | M.EncryptedExtensions _ | M.CertificateVerify _ -> ()
    | M.Certificate cert -> (match TLS13.Wire.Semantics.certificate_entries cert with | [] | _::_ -> ())
    | M.Finished _ -> (match m.model_handshake.hs_keys.ks_master_secret with | Some _ | None -> ())
    | _ -> false_elim ())

let drain (st after:CS.connection_state) :
  Lemma (requires Room.reading st.cs_model.model_control /\ DR.completed st after)
    (ensures next st.cs_model after.cs_model) =
  let p = G.concrete 16640 in let gate = G.native_gate st in
  G.completed p st after gate;
  match G.drain p gate (G.project st.cs_model) with
  | G.Deliver m n -> protected_step st.cs_model after.cs_model (Client.pending_step st m n)
  | _ -> ()

module Direct = Atlas.KeySchedule.ActiveDirect

private let direct (st:CS.connection_state) (parsed:option M.tls_message) (n:nat) (raw:B.bytes)
  (gate:G.ready{G.agrees st gate}) :
  Lemma (requires Room.reading st.cs_model.model_control /\
    Direct.status (CI.structural st) gate (Direct.hello st) parsed n == CT.StepOk)
    (ensures next st.cs_model (Direct.next st CT.StepOk parsed raw).cs_model) =
  match parsed with
  | Some (M.TlsHandshake msg) ->
    (match msg with
     | M.EncryptedExtensions _ | M.CertificateVerify _ ->
       assert (TLS13.Impl.Handle.Handshake.protected_receive_ready st msg n)
     | M.Certificate cert ->
       assert (TLS13.Impl.Handle.Handshake.protected_receive_ready st msg n);
       (match TLS13.Wire.Semantics.certificate_entries cert with | [] | _::_ -> ())
     | M.Finished _ ->
       assert (TLS13.Impl.Handle.Handshake.protected_receive_ready st msg n);
       (match st.cs_model.model_handshake.hs_keys.ks_master_secret with | None | Some _ -> ())
     | _ -> false_elim ())
  | Some M.TlsChangeCipherSpec -> ()
  | _ -> false_elim ()

private let record (st mid:CS.connection_state) (limit:nat) (wire:B.bytes{B.length wire <= limit})
  (f:RD.opener{RD.opens limit st.cs_model.model_record.record_read f})
  (r:CT.client_buffer_response{r.response.status == CT.StepOk}) (net app:B.bytes) :
  Lemma (requires Room.reading st.cs_model.model_control /\ Client.coalesced_execution st mid r wire net net app app)
    (ensures next st.cs_model mid.cs_model) =
  let gate = G.native_gate st in
  RD.exact limit st mid f gate r wire net net app app;
  let m = st.cs_model in
  match RD.choose f gate (CI.structural st) m.model_record.record_read.seq (G.project m) (E.from_bytes wire) with
  | RD.Short | RD.Malformed -> false_elim ()
  | RD.Handled _ op _ -> protected_step m mid.cs_model op
  | RD.Direct count pt parsed ->
    direct st parsed (B.length pt.fragment) (FStar.Seq.slice wire 0 count) gate

let network (st after:CS.connection_state) (limit:nat) (wire:B.bytes{B.length wire <= limit})
  (f:RD.opener{RD.opens limit st.cs_model.model_record.record_read f})
  (r:CT.client_buffer_response{r.response.status == CT.StepOk}) (net app:B.bytes) :
  Lemma (requires Room.reading st.cs_model.model_control /\ DR.network st after r wire net net app app)
    (ensures next st.cs_model after.cs_model) =
  eliminate exists mid. Client.coalesced_execution st mid r wire net net app app /\ DR.completed mid after with (
    record st mid limit wire f r net app;
    if Room.reading mid.cs_model.model_control then drain mid after else (
      let p = G.concrete 16640 in let gate = G.native_gate mid in
      G.completed p mid after gate;
      match G.drain p gate (G.project mid.cs_model) with
      | G.Deliver msg n ->
        assert (gate msg n);
        (match msg with | M.Certificate _ | M.CertificateVerify _ | M.Finished _ | _ -> false_elim ())
      | _ -> ()))
