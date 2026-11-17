module Atlas.KeySchedule.ClientServerHello

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CT = TLS13.Impl.Client.Types
module C = TLS13.Impl.Client
module CQ = TLS13.Impl.ConnectionState.Queries
module HT = TLS13.Impl.Client.HandshakeTrace
module DR = TLS13.Impl.Client.DrainReplay
module DW = TLS13.Impl.Parser.DecoderWF
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module DS = TLS13.Impl.Client.Driver.State
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module SH = TLS13.Wire.Generated.ServerHello
module Flight = Atlas.KeySchedule.ClientFlight
module Derive = Atlas.KeySchedule.ClientDerivationPrefix
module Seq = FStar.Seq
module SZ = FStar.SizeT
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let input (hello:SH.serverHello) (before:CS.connection_state) (bytes:B.bytes) : GTot prop =
  match DW.buffered_plaintext before.cs_model.model_record.record_read bytes with
  | None -> True
  | Some (_, protected, pt) ->
    not protected /\ W.parse_tls_message pt.M.content_type pt.M.fragment == Some (M.TlsHandshake (M.ServerHello hello))

let direct_empty (hello:SH.serverHello) (before after:CS.connection_state)
  (response:CT.client_buffer_response) (bytes:B.bytes)
  : Lemma
      (requires CS.protected_handshake_buffer_empty before.cs_model /\
        input hello before bytes /\ C.direct_execution before after response bytes)
      (ensures CS.protected_handshake_buffer_empty after.cs_model)
  =
  match DW.buffered_plaintext before.cs_model.model_record.record_read bytes with
  | None -> ()
  | Some _ -> ()

let network (hello:SH.serverHello) (before after:CS.connection_state)
  (response:CT.client_buffer_response) (bytes old_network output old_app app:B.bytes)
  : Lemma
      (requires CS.protected_handshake_buffer_empty before.cs_model /\ input hello before bytes /\
        DR.network before after response bytes old_network output old_app app)
      (ensures C.direct_execution before after response bytes /\
        CS.protected_handshake_buffer_empty after.cs_model)
  =
  let middle = ID.indefinite_description_ghost CS.connection_state
    (fun middle -> C.coalesced_execution before middle response bytes old_network output old_app app /\
      DR.completed middle after) in
  (match DW.buffered_plaintext before.cs_model.model_record.record_read bytes with
   | None -> ()
   | Some _ -> ());
  assert (C.direct_execution before middle response bytes);
  direct_empty hello before middle response bytes;
  Flight.empty_drain middle after

let decoded (hello:SH.serverHello) (before after:CS.connection_state)
  (response:CT.client_buffer_response) (bytes:B.bytes)
  (count:nat) (pt:M.plaintext)
  : Lemma
      (requires C.direct_execution before after response bytes /\
        DW.buffered_plaintext before.cs_model.model_record.record_read bytes == Some (count, false, pt) /\
        W.parse_tls_message pt.M.content_type pt.M.fragment == Some (M.TlsHandshake (M.ServerHello hello)))
      (ensures
        response.CT.response.CT.network_out_len == 0sz /\ response.CT.response.CT.app_out_len == 0sz /\
        (response.CT.response.CT.status == CT.StepOk <==> CQ.server_hello_ready before (B.length pt.M.fragment)) /\
        (if response.CT.response.CT.status = CT.StepOk then
           SZ.v response.CT.consumed_len == count /\
           after == CM.received_server_hello_state before hello (Seq.slice bytes 0 count)
         else response.CT.response.CT.status == CT.IllegalTransition /\
           response.CT.consumed_len == 0sz /\
           after == CM.local_fail_state before CM.tls_unexpected_message_error))
  = ()

let network_input (hello:SH.serverHello) (step:HT.step) : GTot prop =
  match step.action with
  | HT.Network _ _ _ _ result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield received _ _ _ | BS.DriveReject received _ _ ->
       input hello step.before (BN.result_input received)
     | BS.DriveExhausted -> True
     | _ -> False)
  | _ -> False

let actual (hello:SH.serverHello) (step:HT.step)
  : Lemma
      (requires HT.valid step /\ network_input hello step /\
        CS.protected_handshake_buffer_empty step.before.cs_model)
      (ensures step.final_history == step.history /\
        CS.protected_handshake_buffer_empty step.after.cs_model /\
        (match step.action with
         | HT.Network _ _ _ _ result ->
           (match result.completed_drive_outcome with
            | BS.DriveYield received _ _ _ | BS.DriveReject received _ _ ->
              C.direct_execution step.before step.after
                received.DS.buffered_network_read.DS.network_read_buffer_resp (BN.result_input received)
            | BS.DriveExhausted -> step.after == step.before
            | _ -> False)
         | _ -> False))
  =
  match step.action with
  | HT.Network old_network output old_app app result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield received _ _ _ | BS.DriveReject received _ _ ->
       network hello step.before step.after
         received.buffered_network_read.network_read_buffer_resp (BN.result_input received)
         old_network output old_app app
     | BS.DriveExhausted -> ()
     | _ -> false_elim ())
  | _ -> false_elim ()

let derivation_entry (hello:SH.serverHello) (before after:CS.connection_state) (raw:B.bytes)
  : Lemma
      (requires before.cs_model.model_config.config_role == CS.ClientEndpoint /\
        before.cs_model.model_handshake.hs_keys.ks_handshake_secret == None /\
        before.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic == None /\
        before.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic == None /\
        after == CM.received_server_hello_state before hello raw)
      (ensures Derive.pending after /\
        after.cs_model.model_handshake.hs_server_hello == Some hello /\
        after.cs_model.model_handshake.hs_start == before.cs_model.model_handshake.hs_start /\
        after.cs_model.model_handshake.hs_keys == before.cs_model.model_handshake.hs_keys /\
        after.cs_model.model_record == before.cs_model.model_record /\
        after.cs_model.model_handshake.hs_transcript ==
          B.append before.cs_model.model_handshake.hs_transcript (W.serialize_handshake (M.ServerHello hello)))
  = ()
