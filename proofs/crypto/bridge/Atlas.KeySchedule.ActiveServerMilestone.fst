module Atlas.KeySchedule.ActiveServerMilestone

module N = Atlas.KeySchedule.ActiveHandshake
module J = Atlas.KeySchedule.ActiveServerJournal
module G = Atlas.KeySchedule.ActiveAgreement
module S = Atlas.KeySchedule.Signing
module CS = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module K = TLS13.Keys
module B = TLS13.Bytes
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module Sem = TLS13.Wire.Semantics
module T = TLS13.Types
module Tr = Atlas.KeySchedule.Transcript
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module LT = TLS13.Impl.Server.LocalTrace
module HT = TLS13.Impl.Server.HandshakeTrace
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BS = Common.BufferedStream
module ST = TLS13.Impl.Server.Types
module Aw = Atlas.KeySchedule.ServerAwaitFinished
module L = FStar.List.Tot

// Use the signing credential, not an identifier extracted from network
// bytes. Production precedes the physical write, including a short write.
let observation (p:N.point) (h:CS.handshake_state)
  (fin:TLS13.Wire.Generated.Finished.finished) : GTot (option N.agreement) =
  match h.hs_client_hello,h.hs_server_hello,h.hs_certificate_verify,h.hs_keys.ks_handshake_secret,
        h.hs_keys.ks_master_secret,Corr.transcript_checkpoint_bytes Id.TH_SH h with
  | Some ch,Some sh,Some cv,Some hs,Some master,Some hello ->
    (match CS.client_hello_kex ch C.KexX25519,CS.server_hello_kex sh,Sem.serverHello_cipher_suite sh with
     | Some client,Some (| g,server |),Some suite ->
       if g = C.KexX25519 && Sem.certificateVerify_scheme cv = T.Ecdsa_secp256r1_sha256 &&
         Tr.server_mode sh = Some (TLS.Check.WithoutPSK TLS.Types.SHA256)
       then
         let through = B.append h.hs_transcript (W.serialize_handshake (M.Finished fin)) in
         let digest = C.sha256 through in
         Some {N.leaf_point=p; suite=suite; client_share=client; server_share=server;
           through_finished=through; client_hs=K.client_handshake_traffic_secret hs (C.sha256 hello);
           server_hs=K.server_handshake_traffic_secret hs (C.sha256 hello);
           app={N.client_app=K.client_application_traffic_secret master digest;
                server_app=K.server_application_traffic_secret master digest}}
       else None
     | _ -> None)
  | _ -> None

let produced (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (s:LT.step{LT.valid c.identity c.scalar s}) : GTot (list (N.milestone N.Server)) =
  match J.receipt_of c f s with
  | Some (J.Production _ fin) -> (match observation c.verification_point s.before.cs_model.model_handshake fin with
    | Some obs -> [N.ProducedServerFinished obs] | None -> [])
  | _ -> []

let agrees (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (s:LT.step{LT.valid c.identity c.scalar s}) (l:G.local) (sel:CS.server_handshake_selection)
  : Lemma (requires (
    let h = s.before.cs_model.model_handshake in
    s.kind == ST.LocalSendServerFinished /\
    Atlas.KeySchedule.ActiveServer.local_receipt l s.before sel /\
    s.before.cs_model.model_control == CS.ControlHandshaking CS.HsServerEncryptedFlightSent /\
    h.hs_transcript == G.pre_finished l.messages /\
    (match h.hs_certificate_verify with
     | Some cv -> Sem.certificateVerify_scheme cv == T.Ecdsa_secp256r1_sha256 | None -> False)))
    (ensures produced c f s == [N.ProducedServerFinished (G.observation c.verification_point l (G.tag l))]) =
  let h = s.before.cs_model.model_handshake in
  assert (Corr.transcript_checkpoint_bytes Id.TH_SH h == Some (G.hellos l.messages));
  Atlas.KeySchedule.Reachable.base_secrets s.before l.shared;
  match J.receipt_of c f s with
  | Some (J.Production _ fin) ->
    eliminate exists delta.
      delta.CS.delta_event == CS.ConnNetworkEvent {TLS13.ConnectionLog.message_direction=TLS13.ConnectionLog.Sent;
        message_value=M.TlsHandshake (M.Finished fin)} /\ CS.legal_connection_delta s.before delta s.after
    with (Atlas.KeySchedule.ActiveServer.produced l s.before s.after sel delta fin)
  | _ -> false_elim ()

let rec local (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (before after:CS.connection_state) (steps:list LT.step{LT.follows c.identity c.scalar before after steps})
  : GTot (list (N.milestone N.Server)) (decreases steps) =
  match steps with
  | [] -> []
  | s::tl -> L.append (produced c f s) (local c f s.after after tl)

let milestones (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (s:HT.step{HT.valid c.identity c.scalar s})
  : GTot (ms:list (N.milestone N.Server){
      match s.action with
      | HT.Network _ _ _ _ result ->
        (match result.BN.completed_drive_outcome with
         | BS.DriveYield _ _ _ _ ->
           if s.before.cs_model.model_control = CS.ControlHandshaking CS.HsServerFinishedSent then
             ((ms == [N.VerifiedClientFinished]) <==> s.after.cs_model.model_control == CS.ControlApplicationData) /\
             (ms == [N.VerifiedClientFinished] ==> (exists fin.
               Atlas.KeySchedule.FinishedTransition.client_received s.before s.after fin))
           else ms == []
         | _ -> ms == [])
      | _ -> True}) =
  match s.action with
  | HT.Local _ steps -> local c f s.before s.after steps
  | HT.Network _ network _ app result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield read _ _ _ ->
       if s.before.cs_model.model_control = CS.ControlHandshaking CS.HsServerFinishedSent then
         let r = read.buffered_network_read in
         let msg = Aw.accepted s.before s.after r.network_read_buffer_resp
           (Ghost.reveal r.network_read_prefix) network app in
         (match msg with | M.TlsHandshake (M.Finished _) -> [N.VerifiedClientFinished] | _ -> [])
       else []
     | _ -> [])
  | _ -> []
