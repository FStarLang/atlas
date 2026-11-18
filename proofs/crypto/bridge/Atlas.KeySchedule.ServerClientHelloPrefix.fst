module Atlas.KeySchedule.ServerClientHelloPrefix

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module ST = TLS13.Impl.Server.Types
module HT = TLS13.Impl.Server.HandshakeTrace
module LT = TLS13.Impl.Server.LocalTrace
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BS = Common.BufferedStream
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module Receive = Atlas.KeySchedule.ServerClientHello
module Clear = Atlas.KeySchedule.CleartextWire
module Transport = Atlas.KeySchedule.ClientFlightTransport
module History = Common.TCP.History
module CH = TLS13.Wire.Generated.ClientHello
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module ID = FStar.IndefiniteDescription
module Seq = FStar.Seq
module SZ = FStar.SizeT

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let pending (st:CS.connection_state) : prop =
  st.cs_model.model_config.config_role == CS.ServerEndpoint /\
  st.cs_model.model_control == CS.ControlHandshaking CS.HsAwaitingClientHello

let no_local_step (identity secret:B.bytes) (step:LT.step)
  : Lemma (requires pending step.before /\ LT.valid identity secret step) (ensures False)
  =
  let chain = ID.indefinite_description_ghost B.bytes
    (fun chain -> ST.server_local_event_input_ready_with_credentials
      step.before step.kind B.empty chain identity) in
  match step.kind with
  | ST.LocalStartServer | ST.LocalSelectServerParameters | ST.LocalDeriveSharedSecret
  | ST.LocalInstallClientHandshakeTrafficKeys | ST.LocalInstallServerHandshakeTrafficKeys
  | ST.LocalInstallClientApplicationTrafficKeys | ST.LocalInstallServerApplicationTrafficKeys
  | ST.LocalSignCertificateVerify | ST.LocalVerifyClientFinished | ST.LocalDeliverApplicationData
  | ST.LocalSendServerHello | ST.LocalSendEncryptedExtensions | ST.LocalSendCertificate
  | ST.LocalSendCertificateVerify | ST.LocalSendServerFinished | ST.LocalSendApplicationData
  | ST.LocalSendCloseNotify | ST.LocalSendKeyUpdate | ST.LocalSendKeyUpdateRequested | ST.LocalFail -> ()

let local_result (identity secret:B.bytes) (before after:CS.connection_state)
  (last:BL.local_status) (steps:list LT.step)
  : Lemma
      (requires pending before /\ BL.execution before after identity secret 1 last steps /\
        (last == BL.LocalUnsupported ==> BL.unsupported before))
      (ensures after == before /\ steps == [] /\ last == BL.LocalNotReady)
  =
  match steps with
  | [] -> assert (not (BL.unsupported before))
  | step::_ -> no_local_step identity secret step

let rec journal_extends (initial:B.bytes) (steps:list HT.step)
  : Lemma (History.bytes_exact_prefix initial (HT.received initial steps)) (decreases steps)
  =
  match steps with
  | [] -> Seq.lemma_eq_intro initial (Seq.slice initial 0 (B.length initial))
  | first::rest ->
    (match first.action with
     | HT.Network _ _ _ _ result -> Transport.read_extends initial (Ghost.reveal result.completed_drive_read_chunks)
     | _ -> Seq.lemma_eq_intro initial (Seq.slice initial 0 (B.length initial)));
    let next = HT.step_received initial first.action in
    journal_extends next rest;
    Transport.prefix_transitive initial next (HT.received next rest)

let first_probe (identity secret:B.bytes) (before:CS.connection_state{pending before})
  (after:CS.connection_state) (first:HT.step) (rest:list HT.step)
  (fuel:pos) (last:Workflow.handshake_status)
  : Lemma
      (requires HT.follows identity secret before after (first::rest) /\
        Workflow.replay_status fuel after (first::rest) == Some last)
      (ensures first.before == before /\ first.after == before /\
        first.action == HT.Local BL.LocalNotReady [])
  =
  match first.action with
  | HT.Local status local_steps -> local_result identity secret before first.after status local_steps
  | _ -> false_elim ()

let receipt (hello:CH.clientHello) (identity secret:B.bytes)
  (before after:CS.connection_state) (steps:list HT.step)
  (fuel:nat) (last:Workflow.handshake_status) : GTot prop =
  if fuel = 0 then steps == [] /\ after == before /\ last == Workflow.HandshakeExhausted
  else match steps with
  | local::network::tail ->
    local.before == before /\ local.after == before /\ local.action == HT.Local BL.LocalNotReady [] /\
    HT.valid identity secret network /\ network.before == before /\
    HT.step_draws network.action == [] /\
    (match network.action with
     | HT.Network _ _ _ _ result ->
       (match result.completed_drive_outcome with
        | BS.DriveYield _ consumed _ _ ->
          Receive.ready hello before /\ SZ.v consumed == B.length (Clear.packet (M.ClientHello hello)) /\
          network.after == CM.received_client_hello_state before hello (Clear.packet (M.ClientHello hello)) /\
          HT.follows identity secret network.after after tail /\
          (if fuel > 0 then Workflow.replay_status (fuel-1) after tail == Some last else False)
        | BS.DriveExhausted ->
          tail == [] /\ after == before /\ last == Workflow.HandshakeExhausted
        | BS.DriveReject _ error _ ->
          not (Receive.ready hello before) /\ error == ST.IllegalTransition /\
          tail == [] /\ after == before /\ last == Workflow.HandshakeStepFailed
        | _ -> False)
     | _ -> False)
  | _ -> False

let extract (hello:CH.clientHello{Clear.profile (M.ClientHello hello)}) (identity secret:B.bytes)
  (before:CS.connection_state{pending before}) (after:CS.connection_state)
  (steps:list HT.step) (received:B.bytes) (fuel:nat) (last:Workflow.handshake_status) (tail:B.bytes)
  : Lemma
      (requires HT.follows identity secret before after steps /\ HT.reads_from received steps /\
        Workflow.replay_status fuel after steps == Some last /\
        History.bytes_exact_prefix (HT.received received steps)
          (B.append before.cs_wire_log.raw_received (B.append (Clear.packet (M.ClientHello hello)) tail)))
      (ensures receipt hello identity secret before after steps fuel last)
  =
  if fuel = 0 then ()
  else match steps with
  | first::rest ->
    (match first.action with
     | HT.Local status local_steps ->
       local_result identity secret before first.after status local_steps;
       (match rest with
        | network::remaining ->
          (match network.action with
           | HT.Network _ _ _ _ result ->
             let current = HT.step_received received network.action in
             journal_extends current remaining;
             Transport.prefix_transitive current (HT.received received steps)
               (B.append before.cs_wire_log.raw_received (B.append (Clear.packet (M.ClientHello hello)) tail));
             Receive.actual hello identity secret network tail;
             (match result.completed_drive_outcome with
              | BS.DriveYield _ _ _ _ -> ()
              | BS.DriveExhausted | BS.DriveReject _ _ _ ->
                assert (remaining == []);
                assert (HT.follows identity secret network.after after remaining)
              | _ -> false_elim ())
           | _ -> false_elim ())
        | [] -> false_elim ())
     | _ -> false_elim ())
  | [] -> false_elim ()

let empty_stream (identity secret:B.bytes) (before:CS.connection_state{pending before})
  (after:CS.connection_state) (steps:list HT.step) (received:B.bytes)
  (fuel:nat) (last:Workflow.handshake_status)
  : Lemma
      (requires HT.follows identity secret before after steps /\ HT.reads_from received steps /\
        Workflow.replay_status fuel after steps == Some last /\
        History.bytes_exact_prefix (HT.received received steps) before.cs_wire_log.raw_received)
      (ensures after == before /\ last == Workflow.HandshakeExhausted /\
        HT.draws steps == [] /\ HT.sent before.cs_wire_log.raw_sent steps == before.cs_wire_log.raw_sent)
  =
  if fuel = 0 then ()
  else match steps with
  | local::network::rest ->
    first_probe identity secret before after local (network::rest) fuel last;
    assert (HT.Network? network.action /\ network.before == before);
    assert (HT.follows identity secret network.after after rest);
    let midway = HT.step_received received network.action in
    journal_extends midway rest;
    assert (Receive.received network == midway);
    Receive.input_history identity secret network;
    (match network.action with
     | HT.Network _ _ _ _ result ->
       (match result.completed_drive_outcome with
        | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
          let bytes = BN.result_input input in
          assert (B.length bytes == 0);
          assert (W.record_prefix_incomplete bytes);
          false_elim ()
        | BS.DriveExhausted ->
          assert (rest == []);
          assert (HT.draws (network::rest) == []);
          assert (HT.sent before.cs_wire_log.raw_sent (network::rest) == before.cs_wire_log.raw_sent);
          assert (after == network.after /\ network.after == before)
        | _ -> false_elim ())
     | _ -> false_elim ())
  | [local] ->
    first_probe identity secret before after local [] fuel last;
    false_elim ()
  | [] -> false_elim ()
