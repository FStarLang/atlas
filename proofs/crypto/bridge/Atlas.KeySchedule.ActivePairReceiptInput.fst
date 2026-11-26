module Atlas.KeySchedule.ActivePairReceiptInput

module J = Atlas.KeySchedule.ActiveClientReadJournal
module CJ = Atlas.KeySchedule.ActiveClientJournal
module Cut = Atlas.KeySchedule.ActiveCut
module Rep = Atlas.KeySchedule.ActiveFirstReport
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module CP = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module Drain = Atlas.KeySchedule.ActiveClientDrain
module D = Atlas.KeySchedule.ActiveDrain
module Wait = Atlas.KeySchedule.ActiveWaitingFinished
module Mac = Atlas.KeySchedule.ActiveFinished
module G = Atlas.KeySchedule.ActiveFragment
module Rd = Atlas.KeySchedule.ActiveClientRecord
module Stage = Atlas.KeySchedule.ActiveReceiveStage
module CI = Atlas.KeySchedule.ClientInput
module Enc = Atlas.KeySchedule.Encoding
module Side = TLS13.Impl.Client.HandshakeSideInput
module DR = TLS13.Impl.Client.DrainReplay
module CT = TLS13.Impl.Client.Types

#set-options "--z3rlimit 10"

let waiting (m:CI.metadata) : v:option (x:CI.metadata{x.control == Wait.waiting}){
    if m.control = Wait.waiting then v == Some m else v == None} =
  if m.control = Wait.waiting then Some m else None

let recorded (st:CS.connection_state) (msg:B.bytes) =
  J.current st /\ CP.transcript_checkpoint_bytes Id.TH_before_SF st.cs_model.model_handshake == Some msg

private let suffix (st:CS.connection_state{Reach.connection_state_consistent st /\ J.current st})
  (msg:B.bytes) (v:C.digest32)
  : Lemma (requires st.cs_model.model_handshake.hs_transcript == B.append msg (W.serialize_handshake (M.Finished v)))
    (ensures recorded st msg) =
  TLS13.ConnectionState.Lemmas.lemma_accepted_client_checkpoint st;
  let hs = st.cs_model.model_handshake in let fin = Some?.v hs.hs_server_finished in
  let prior = Some?.v (CP.transcript_checkpoint_bytes Id.TH_before_SF hs) in
  TLS13.Wire.Spec.Reveal.Finished.lemma_serialize_finished_reveal fin;
  TLS13.Wire.Spec.Reveal.Finished.lemma_serialize_finished_reveal v;
  FStar.Seq.Properties.append_slices prior (W.serialize_handshake (M.Finished fin));
  FStar.Seq.Properties.append_slices msg (W.serialize_handshake (M.Finished v))

let report (r:Cut.cut CS.connection_state) (hash:Hash.hash) (msg input:B.bytes) (tag:C.digest32)
  : Lemma (requires recorded r.after input /\ Rep.at_cut hash r == Rep.Finished msg tag)
    (ensures msg == input /\ r.after.cs_model.model_handshake.hs_server_finished == Some tag) =
  match r.intended,CJ.journal r.after with
  | Some p,Some (_,Some (_,m)) ->
    (match CP.transcript_checkpoint_bytes Id.TH_before_CV m.CS.model_handshake,m.CS.model_handshake.hs_certificate_verify with
    | Some t,Some _ ->
      (match Hash.report hash r.prior t (Some input) with | Some _ -> false_elim () | None ->
        match Atlas.KeySchedule.ActiveAuthBranches.lookup (Cut.ledger r.prior) p t with | None -> false_elim () | Some _ -> ())
    | _ -> false_elim ())
  | _ -> false_elim ()

let drain (st:CS.connection_state{Reach.connection_state_consistent st})
  : Lemma (requires J.new_receipt st (Drain.next st))
    (ensures recorded (Drain.next st) st.cs_model.model_handshake.hs_transcript) =
  let post = Drain.next st in
  Drain.generates st [] 1; Drain.first st; J.drain st;
  D.finished_tail st post;
  let Some (M.Finished v,_) = TLS13.Impl.Client.pending_prefix st in
  suffix post st.cs_model.model_handshake.hs_transcript v

let read_phase (st:CS.connection_state{Reach.connection_state_consistent st /\ Side.active st /\
    st.cs_model.model_config.config_role == CS.ClientEndpoint})
  (post:CS.connection_state) (limit:nat) (f:Rd.opener{Rd.opens limit st.cs_model.model_record.record_read f})
  (resp:CT.client_buffer_response) (input:B.bytes{B.length input <= limit}) (onw nw oa app:B.bytes)
  : Lemma (requires J.new_receipt st post /\ DR.network st post resp input onw nw oa app)
    (ensures st.cs_model.model_control == Wait.waiting) =
  if Stage.phase st <> Wait.waiting then (
    CJ.reachable st;
    J.network st post resp input onw nw oa app;
    let gate = Stage.structural_gate st in let m = CI.structural st in let seq = st.cs_model.model_record.record_read.seq in
    let how = Rd.choose f gate m seq (G.project st.cs_model) (Enc.from_bytes input) in
    Stage.agrees st;
    introduce forall tag n. not (gate (M.Finished tag) n) with ();
    eliminate exists mid. CT.coalesced_network_bytes_end_to_end_correct st mid resp input onw nw oa app /\
      TLS13.Impl.Client.coalesced_execution st mid resp input onw nw oa app /\ DR.completed mid post with (
      Rd.exact limit st mid f gate resp input onw nw oa app;
      Rd.advances st mid resp input onw nw oa app gate how;
      Stage.middle st mid input f gate;
      D.finished_tail mid post))

let read (st:CS.connection_state{Reach.connection_state_consistent st /\ st.cs_model.model_control == Wait.waiting})
  (post:CS.connection_state) (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac})
  (p:G.parser{G.parses 16640 p}) (limit:nat) (f:Rd.opener{Rd.opens limit st.cs_model.model_record.record_read f})
  (resp:TLS13.Impl.Client.Types.client_buffer_response) (input:B.bytes{B.length input <= limit}) (onw nw oa app:B.bytes)
  : Lemma (requires J.new_receipt st post /\ TLS13.Impl.Client.DrainReplay.network st post resp input onw nw oa app)
    (ensures recorded post st.cs_model.model_handshake.hs_transcript) =
  J.network st post resp input onw nw oa app;
  Wait.network hash mac p st post limit f resp input onw nw oa app;
  let fin = Some?.v post.cs_model.model_handshake.hs_server_finished in
  suffix post st.cs_model.model_handshake.hs_transcript fin

let no_separate_finished (st:CS.connection_state{Reach.connection_state_consistent st}) (network_len:nat) :
  Lemma (~(TLS13.Impl.Client.local_action_enabled st network_len 0 CT.LocalVerifyFinished)) =
  Atlas.KeySchedule.ActiveClientOrigin.reachable st

let local_verify (st:CS.connection_state{Reach.connection_state_consistent st})
  (network:B.bytes{TLS13.Impl.Client.local_action_enabled st (B.length network) 0 TLS13.Impl.Client.Types.LocalVerifyFinished})
  : Lemma (requires J.new_receipt st (snd (TLS13.Impl.Handle.Local.server_finished_result st)))
    (ensures recorded (snd (TLS13.Impl.Handle.Local.server_finished_result st)) st.cs_model.model_handshake.hs_transcript) =
  no_separate_finished st (B.length network)
