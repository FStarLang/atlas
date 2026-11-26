module Atlas.KeySchedule.ActiveClientCVStep

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module R = TLS13.Spec.StateMachine.Reachability
module CM = TLS13.Impl.ConnectionState.Model
module CT = TLS13.Impl.Client.Types
module C = TLS13.Impl.Client
module H = TLS13.Impl.Client.HandshakeTrace
module AT = TLS13.Impl.Client.ActionTrace
module DS = TLS13.Impl.Client.Driver.State
module HL = TLS13.Impl.Handle.Local
module K = Atlas.KeySchedule.ActiveClientClock
module J = Atlas.KeySchedule.ActiveClientJournal
module Q = Atlas.KeySchedule.ActiveClientQuantum
module RT = TLS13.Crypto.RandomTrace
module X = TLS13.X509.Spec
module Sem = TLS13.Wire.Semantics
module Crypto = TLS13.Crypto.Spec
module T = TLS13.Types
module Guard = Atlas.KeySchedule.ActiveClientAuthReject

let passes (st:CS.connection_state) =
  let hs = st.cs_model.model_handshake in
  match hs.hs_validated_peer,hs.hs_certificate_verify,hs.hs_buffers.hb_certificate_verify_input with
  | Some peer, Some cv, Some input ->
    Sem.certificateVerify_scheme cv == T.Ecdsa_secp256r1_sha256 /\
    Crypto.credential_signature_scheme peer.X.leaf_public_key == T.Ecdsa_secp256r1_sha256 /\
    Crypto.verify_signature T.Ecdsa_secp256r1_sha256 peer.X.leaf_public_key input
      (Sem.certificateVerify_signature_bytes cv)
  | _,_,_ -> False

let step (st:CS.connection_state{passes st}) (h:RT.trace) (network:B.bytes) : GTot H.step =
  let after = CM.verified_certificate_signature_state st (Some?.v st.cs_model.model_handshake.hs_certificate_verify) in
  let resp = {CT.status=CT.StepOk; network_out_len=0sz; app_out_len=0sz} in
  let local = {DS.ready_local_action=Guard.action Guard.Signature; ready_local_processed=true;
               ready_local_resp=resp; ready_local_written=0sz} in
  {H.before=st;after;history=h;final_history=h;action=H.Local local network B.empty}

let generates (st:CS.connection_state{R.connection_state_consistent st /\ passes st}) (h:RT.trace)
  (network:B.bytes{C.local_action_enabled st (B.length network) 0 CT.LocalVerifyCertificateSignature}) (fuel:pos)
  : Lemma (let s = step st h network in H.valid s /\ R.connection_state_consistent s.after /\
    s.after.cs_wire_log == st.cs_wire_log /\ K.advance (K.Tick fuel) s == Some (K.Drain fuel) /\
    J.exact st /\ J.exact s.after /\ Q.new_milestones s == []) =
  Guard.selected Guard.Signature st network;
  let cv = Some?.v st.cs_model.model_handshake.hs_certificate_verify in
  let s = step st h network in let H.Local local _ _ = s.action in
  let resp = local.ready_local_resp in let k = CT.LocalVerifyCertificateSignature in
  let ev = CS.ConnLocalEvent (CS.LocalVerifyCertificateSignature cv) in
  CT.lemma_local_input_wf_verify_certificate_signature st;
  CM.lemma_verified_certificate_signature_state_evolves st cv;
  Atlas.KeySchedule.ActiveClientFinishedStep.unchanged_wire st s.after ev;
  FStar.Seq.lemma_eq_intro (FStar.Seq.slice network 0 0) B.empty;
  FStar.Seq.lemma_eq_intro (FStar.Seq.slice B.empty 0 0) B.empty;
  assert (CT.event_api_app_out ev == B.empty);
  assert (CT.legal_response_for_event st s.after resp ev B.empty B.empty network B.empty);
  introduce exists e sent recv. CT.legal_response_for_event st s.after resp e sent recv network B.empty
    with ev B.empty B.empty and ();
  introduce exists e sent recv. CT.legal_local_response st s.after resp k B.empty e sent recv network B.empty
    with ev B.empty B.empty and ();
  CT.lemma_local_event_step_correct_end_to_end st s.after resp k B.empty network B.empty;
  assert (HL.local_execution_result st s.after k resp (B.length network));
  TLS13.Impl.Client.StartPreservation.local st s.after resp k B.empty network B.empty;
  AT.from_payload st s.after local B.empty network B.empty;
  reveal_opaque (`%AT.signature_checked) AT.signature_checked;
  assert (H.valid s);
  J.reachable st; J.reachable s.after; J.append_event st s.after ev;
  match J.journal st with | Some (_,None) | Some (_,Some _) -> () | None -> false_elim ()
