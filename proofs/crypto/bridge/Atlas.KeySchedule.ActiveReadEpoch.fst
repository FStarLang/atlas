module Atlas.KeySchedule.ActiveReadEpoch

module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module R = TLS13.Record.Spec
module H = TLS13.Impl.Client.HandshakeTrace
module W = TLS13.Impl.Client.HandshakeTrace.Workflow
module K = Atlas.KeySchedule.ActiveClientClock
module RT = TLS13.Crypto.RandomTrace
module DS = TLS13.Impl.Client.Driver.State
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module L = FStar.List.Tot

let allowed (st:CS.connection_state)
  : Lemma (requires Reach.connection_state_consistent st /\ W.handshake_read_allowed st)
    (ensures st.cs_model.model_record.record_read.R.epoch =!= R.Application) =
  TLS13.System.ServerNotCFR.lemma_consistent_not_cfr st;
  match st.cs_model.model_control with
  | CS.ControlNew | CS.ControlHandshaking _ ->
    TLS13.ConnectionState.Lemmas.lemma_handshaking_nonfinal_read_not_application st
  | _ -> false_elim ()

let rec guarded (ss:list H.step) : prop =
  match ss with
  | [] -> True
  | s::tl -> (H.Network? s.action ==> W.handshake_read_allowed s.before) /\ guarded tl

private let rec cursor_reads (pc:K.cursor) (before after:CS.connection_state) (h f:RT.trace)
  (ss:list H.step)
  : Lemma (requires H.follows before after h f ss /\ Some? (K.run pc ss) /\
      (K.Read? pc ==> W.handshake_read_allowed before))
    (ensures guarded ss) (decreases ss) =
  match ss with
  | [] -> ()
  | s::tl ->
    assert (s.before == before /\ H.valid s);
    match K.advance pc s with
    | None -> false_elim ()
    | Some next ->
      (match pc,s.action with
       | K.Tick _, H.Local result _ _ ->
         if not result.DS.ready_local_processed then assert (s.after == before)
       | K.Read _, H.Network _ _ _ _ result ->
         (match result.BN.completed_drive_outcome with | _ -> ())
       | _,_ -> ());
      cursor_reads next s.after after s.final_history f tl

let native_reads (fuel:nat) (before after:CS.connection_state) (h f:RT.trace) (ss:list H.step)
  : Lemma (requires H.follows before after h f ss /\ Some? (W.replay_status fuel after ss))
    (ensures guarded ss) =
  K.exact fuel before after h f ss;
  cursor_reads (K.boundary fuel before) before after h f ss

private let rec member (ss:list H.step) (s:H.step)
  : Lemma (requires guarded ss /\ L.memP s ss /\ H.Network? s.action)
    (ensures W.handshake_read_allowed s.before) (decreases ss) =
  match ss with
  | [] -> false_elim ()
  | head::tl -> if L.memP s tl then member tl s

let network_epoch (fuel:nat) (before after:CS.connection_state) (h f:RT.trace) (ss:list H.step) (s:H.step)
  : Lemma (requires H.follows before after h f ss /\ Some? (W.replay_status fuel after ss) /\
      L.memP s ss /\ H.Network? s.action /\ Reach.connection_state_consistent s.before)
    (ensures s.before.cs_model.model_record.record_read.R.epoch =!= R.Application) =
  native_reads fuel before after h f ss; member ss s; allowed s.before
