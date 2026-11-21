module Atlas.KeySchedule.ActiveNativeOffer

module O = Atlas.KeySchedule.ActiveOfferHistory
module Q = Atlas.KeySchedule.ActiveClientHelloWrite
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CT = TLS13.Impl.Client.Types
module CL = TLS13.ConnectionLog
module D = TLS13.Impl.Client.Drain
module SP = TLS13.Impl.Client.StartPreservation
module H = TLS13.Impl.Client.HandshakeTrace
module DS = TLS13.Impl.Client.Driver.State
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module M = TLS13.Messages
module B = TLS13.Bytes
module L = FStar.List.Tot
module ID = FStar.IndefiniteDescription
module Seq = FStar.Seq

let invariant (s:CS.connection_state) =
  O.history s.cs_event_log /\ (match s.cs_model.model_handshake.hs_start with
    | Some start -> start.start_client_hybrid_private == None | None -> True)

private let snoc (xs:list CS.conn_event) (e:CS.conn_event) : Lemma
  (O.history (L.append xs [e]) <==> O.history xs /\ O.generated e)
  [SMTPat (O.history (L.append xs [e]))] = O.append xs [e]

private let failed (x y:CS.connection_state) (r:CT.client_response) (net app:B.bytes)
  : Lemma (requires O.history x.cs_event_log /\ (CT.unexpected_message_response x y r net app \/
      CT.bad_finished_response x y r net app \/ CT.decode_error_response x y r net app))
    (ensures O.history y.cs_event_log) =
  if CT.unexpected_message_response x y r net app then ()
  else if CT.bad_finished_response x y r net app then () else ()

private let local (s:H.step{H.valid s /\ invariant s.before}) (r:DS.ready_local_action_result) (net app:B.bytes)
  : Lemma (requires s.action == H.Local r net app /\ not TLS13.KEX.client_offers_hybrid)
    (ensures invariant s.after) =
  let x = s.before in let y = s.after in let k = r.ready_local_action.next_local_kind in
  let resp = r.ready_local_resp in
  if r.ready_local_processed then (
    if k = CT.LocalStartHandshake then (
      eliminate exists ds. s.final_history == L.append s.history ds /\
        TLS13.Impl.Handle.Local.startup_response x y resp ds with
      (match resp.status with | CT.StepOk -> () | _ -> ()));
    if k = CT.LocalSendClientHello then (
      if resp.status = CT.StepOk then (
        let start = Some?.v x.cs_model.model_handshake.hs_start in
        let packet = Atlas.KeySchedule.ClientHelloProduction.packet start in
        eliminate exists (a:CS.handshake_start) (raw:B.bytes).
          x.cs_model.model_handshake.hs_start == Some a /\ CM.valid_start a /\
          y == CM.sent_client_hello_state x (CM.client_hello_of_start a) raw /\
          Seq.equal raw (Atlas.KeySchedule.ClientHelloProduction.packet a)
        with (Seq.lemma_eq_elim raw packet));
      Q.generated x (B.length net))
    else (
      let payload = ID.indefinite_description_ghost B.bytes (fun p ->
        CT.local_event_end_to_end_correct x y resp k p net app) in
      if resp.status <> CT.StepOk then failed x y resp net app else
      eliminate exists ev sent received. CT.legal_local_response x y resp k payload ev sent received net app
      with (match ev with
        | CS.ConnNetworkEvent n -> (match n.message_value with
          | M.TlsHandshake (M.ClientHello _) -> (match k with | CT.LocalSendClientHello -> false_elim () | _ -> ())
          | _ -> ())
        | _ -> ())))

private let rec drain (x y:CS.connection_state) (fuel:nat)
  : Lemma (requires O.history x.cs_event_log /\ D.drain_chain fuel x y)
    (ensures O.history y.cs_event_log) (decreases fuel) =
  if fuel > 0 && x <> y then (
    let mid = ID.indefinite_description_ghost CS.connection_state (fun m ->
      D.drain_step x m /\ D.drain_chain (fuel-1) m y) in
    let _,_ = D.drain_step_witness x mid in
    drain mid y (fuel-1))

private let drained (x y:CS.connection_state) : Lemma (requires O.history x.cs_event_log /\ D.drained x y)
  (ensures O.history y.cs_event_log) =
  eliminate exists fuel. D.drain_chain fuel x y with (drain x y fuel)

private let network (x y:CS.connection_state) (r:CT.client_buffer_response) (input n0 n a0 a:B.bytes)
  : Lemma (requires invariant x /\ D.drained_network_bytes_end_to_end_correct x y r input n0 n a0 a)
    (ensures invariant y) =
  SP.network x y r input n0 n a0 a;
  let mid = D.drained_network_middle x y r input n0 n a0 a in
  let resp = r.response in let raw = CT.network_consumed_prefix input r.consumed_len in
  (if CT.network_bytes_end_to_end_correct x mid r input n0 n a0 a then (
    if CT.response_stuttered x mid resp n0 n a0 a then ()
    else if resp.status = CT.DecodeError || (resp.status = CT.IllegalTransition && r.consumed_len = 0sz) then failed x mid resp n a
    else if r.consumed_len = 0sz then CT.lemma_raw_record_parse_success_nonempty raw
    else (
      let msg = ID.indefinite_description_ghost M.tls_message (fun msg ->
        CT.decoded_message_event_projection x mid resp msg raw n a) in
      if CT.unexpected_message_response x mid resp n a then failed x mid resp n a
      else O.append x.cs_event_log [CS.ConnNetworkEvent {CL.message_direction=CL.Received;message_value=msg}]))
   else (
     let step = ID.indefinite_description_ghost CS.protected_handshake_step (fun step ->
       CT.protected_handshake_step_correct x mid resp step raw n a) in
     O.append x.cs_event_log [CS.ConnProtectedHandshake step]));
  drained mid y

let step (s:H.step{H.valid s}) : Lemma (requires invariant s.before /\ not TLS13.KEX.client_offers_hybrid)
  (ensures invariant s.after) =
  match s.action with
  | H.Local r net app -> local s r net app
  | H.Drained -> SP.drained s.before s.after; drained s.before s.after
  | H.Network n0 n a0 a op ->
    match op.completed_drive_outcome with
    | BS.DriveYield v _ _ _ | BS.DriveReject v _ _ ->
      let read = v.DS.buffered_network_read in
      network s.before s.after read.network_read_buffer_resp (FStar.Ghost.reveal read.network_read_prefix) n0 n a0 a
    | _ -> ()

let rec trace (x y:CS.connection_state) (initial final:TLS13.Crypto.RandomTrace.trace) (steps:list H.step)
  : Lemma (requires invariant x /\ not TLS13.KEX.client_offers_hybrid /\ H.follows x y initial final steps)
    (ensures invariant y) (decreases steps) =
  match steps with
  | [] -> ()
  | s::tl -> step s; trace s.after y s.final_history final tl
