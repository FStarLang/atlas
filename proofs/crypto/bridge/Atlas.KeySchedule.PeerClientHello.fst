module Atlas.KeySchedule.PeerClientHello

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CH = TLS13.Impl.Client.HandshakeTrace
module CT = TLS13.Impl.Client.Types
module HT = TLS13.Impl.Server.HandshakeTrace
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BS = Common.BufferedStream
module RT = TLS13.Crypto.RandomTrace
module Startup = Atlas.KeySchedule.ClientStartup
module Initial = Atlas.KeySchedule.ClientInitialPrefix
module Production = Atlas.KeySchedule.ClientHelloProduction
module Receive = Atlas.KeySchedule.ServerClientHello
module Client = Atlas.KeySchedule.ClientServerHelloPrefix
module Server = Atlas.KeySchedule.ServerHelloProduction
module Clear = Atlas.KeySchedule.CleartextWire
module Transport = Atlas.KeySchedule.ClientFlightTransport
module History = Common.TCP.History
module CPI = Common.ProtocolImplementation
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module ID = FStar.IndefiniteDescription
module Seq = FStar.Seq
module SZ = FStar.SizeT
module KEX = TLS13.KEX

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

private let complete_write (network:B.bytes) (written requested:SZ.t) (received:nat)
  : Lemma
      (requires SZ.v written <= SZ.v requested /\ SZ.v requested <= B.length network /\
        received <= B.length (CPI.output_prefix network written) /\ SZ.v requested <= received)
      (ensures SZ.eq written requested)
  =
  assert (B.length (CPI.output_prefix network written) == SZ.v written);
  SZ.size_v_inj written;
  SZ.size_v_inj requested

let accepted (client_config:CS.connection_config{client_config.config_role == CS.ClientEndpoint})
  (server_config:CS.connection_config{server_config.config_role == CS.ServerEndpoint})
  (identity secret:B.bytes) (draws:RT.trace) (send:CH.step) (receive:HT.step)
  (capacity:nat{1766 <= capacity})
  : Lemma
      (requires Startup.selected (CS.initial client_config) send.before draws /\
        CH.valid send /\ CH.output_capacity capacity [send] /\
        (match send.action with
         | CH.Local result _ _ -> result.ready_local_resp.status == CT.StepOk
         | _ -> False) /\
        receive.before == CM.started_server_state (CS.initial server_config) /\
        HT.valid identity secret receive /\
        (match receive.action with
         | HT.Network _ _ _ _ result -> BS.DriveYield? result.completed_drive_outcome
         | _ -> False) /\
        History.bytes_exact_prefix (Receive.received receive)
          (CH.step_sent send.before.cs_wire_log.raw_sent send.action))
      (ensures
        CH.write_complete send.action /\ Client.pending send.after /\
        send.final_history == send.history /\ HT.step_draws receive.action == [] /\
        send.after.cs_model.model_config == client_config /\
        receive.after.cs_model.model_config == server_config /\
        send.after.cs_wire_log.raw_received == B.empty /\ receive.after.cs_wire_log.raw_sent == B.empty /\
        receive.after.cs_model.model_handshake.hs_server_hello == None /\
        (not KEX.client_offers_hybrid ==> Server.profile receive.after) /\
        send.after.cs_model.model_handshake.hs_keys.ks_shared_secret == None /\
        send.after.cs_model.model_handshake.hs_client_finished == None /\
        send.after.cs_model.model_handshake.hs_keys.ks_client_application_traffic == None /\
        B.length send.after.cs_model.model_handshake.hs_transcript <= 16640 /\
        send.after.cs_model.model_handshake.hs_transcript == receive.after.cs_model.model_handshake.hs_transcript /\
        send.after.cs_wire_log.raw_received == receive.after.cs_wire_log.raw_sent /\
        send.after.cs_wire_log.raw_sent == receive.after.cs_wire_log.raw_received /\
        (exists (start:CS.handshake_start) (own:C.x25519_private).
          send.after.cs_model.model_handshake.hs_start == Some start /\
          start.start_client_key_share_private == Some own /\
          start.start_client_key_share_public == C.x25519_public_from_private own /\
          Some? start.start_client_hybrid_private == KEX.client_offers_hybrid /\
          send.after.cs_model.model_handshake.hs_client_hello == Some (CM.client_hello_of_start start) /\
          receive.after.cs_model.model_handshake.hs_client_hello == Some (CM.client_hello_of_start start) /\
          CS.client_hello_kex (CM.client_hello_of_start start) C.KexX25519 ==
            Some (C.x25519_public_from_private own)))
  =
  Initial.initial client_config;
  Initial.selected_pending (CS.initial client_config) send.before draws capacity;
  Startup.selected_frame (CS.initial client_config) send.before draws;
  Production.actual send capacity;
  let start = Some?.v send.before.cs_model.model_handshake.hs_start in
  let hello = CM.client_hello_of_start start in
  let packet = Clear.packet (M.ClientHello hello) in
  Production.state send.before send.after start;
  Initial.selected_message (CS.initial client_config) send.before send.after draws start;
  W.lemma_serialize_tls_message_handshake (M.ClientHello hello);
  assert (Production.packet start == packet);
  assert (send.before.cs_wire_log.raw_sent == B.empty /\
    receive.before.cs_wire_log.raw_received == B.empty /\
    receive.before.cs_wire_log.raw_sent == B.empty);
  Seq.lemma_eq_intro (B.append B.empty packet) packet;
  Seq.lemma_eq_elim (B.append B.empty packet) packet;
  Seq.lemma_eq_intro (B.append packet B.empty) packet;
  Seq.lemma_eq_elim (B.append packet B.empty) packet;
  Transport.prefix_transitive (Receive.received receive)
    (CH.step_sent send.before.cs_wire_log.raw_sent send.action) packet;
  Receive.actual hello identity secret receive B.empty;
  Receive.state hello receive.before receive.after packet;
  (if not KEX.client_offers_hybrid then Production.classical start);
  Receive.input_history identity secret receive;
  match send.action, receive.action with
  | CH.Local result network _, HT.Network _ _ _ _ received ->
    (match received.completed_drive_outcome with
     | BS.DriveYield input _ _ _ ->
       let bytes = BN.result_input input in
       Seq.lemma_eq_intro (B.append B.empty bytes) bytes;
       Seq.lemma_eq_elim (B.append B.empty bytes) bytes;
       Clear.complete_message_prefix (M.ClientHello hello) receive.before.cs_model.model_record.record_read bytes B.empty;
       Clear.framing (M.ClientHello hello);
       assert (SZ.v result.ready_local_resp.network_out_len <= B.length network);
       complete_write network result.ready_local_written result.ready_local_resp.network_out_len (B.length bytes)
     | _ -> false_elim ())
  | _, _ -> false_elim ()


(* Generic offer: the server-side profile facts of [accepted] that hold for
   every client offer (cf. [ServerHelloOffer.offer_profile]). *)
let offer_accepted (client_config:CS.connection_config{client_config.config_role == CS.ClientEndpoint})
  (server_config:CS.connection_config{server_config.config_role == CS.ServerEndpoint})
  (identity secret:B.bytes) (draws:RT.trace) (send:CH.step) (receive:HT.step)
  (capacity:nat{1766 <= capacity})
  : Lemma
      (requires Startup.selected (CS.initial client_config) send.before draws /\
        CH.valid send /\ CH.output_capacity capacity [send] /\
        (match send.action with
         | CH.Local result _ _ -> result.ready_local_resp.status == CT.StepOk
         | _ -> False) /\
        receive.before == CM.started_server_state (CS.initial server_config) /\
        HT.valid identity secret receive /\
        (match receive.action with
         | HT.Network _ _ _ _ result -> BS.DriveYield? result.completed_drive_outcome
         | _ -> False) /\
        History.bytes_exact_prefix (Receive.received receive)
          (CH.step_sent send.before.cs_wire_log.raw_sent send.action))
      (ensures
        receive.after.cs_model.model_config.config_role == CS.ServerEndpoint /\
        receive.after.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\
        CM.stored_client_hello_kex_group receive.after == C.KexX25519)
  =
  Initial.initial client_config;
  Initial.selected_pending (CS.initial client_config) send.before draws capacity;
  Startup.selected_frame (CS.initial client_config) send.before draws;
  Production.actual send capacity;
  let start = Some?.v send.before.cs_model.model_handshake.hs_start in
  let hello = CM.client_hello_of_start start in
  let packet = Clear.packet (M.ClientHello hello) in
  Production.state send.before send.after start;
  Initial.selected_message (CS.initial client_config) send.before send.after draws start;
  W.lemma_serialize_tls_message_handshake (M.ClientHello hello);
  assert (Production.packet start == packet);
  assert (send.before.cs_wire_log.raw_sent == B.empty /\
    receive.before.cs_wire_log.raw_received == B.empty /\
    receive.before.cs_wire_log.raw_sent == B.empty);
  Seq.lemma_eq_intro (B.append B.empty packet) packet;
  Seq.lemma_eq_elim (B.append B.empty packet) packet;
  Seq.lemma_eq_intro (B.append packet B.empty) packet;
  Seq.lemma_eq_elim (B.append packet B.empty) packet;
  Transport.prefix_transitive (Receive.received receive)
    (CH.step_sent send.before.cs_wire_log.raw_sent send.action) packet;
  Receive.actual hello identity secret receive B.empty;
  Receive.state hello receive.before receive.after packet;
  Receive.input_history identity secret receive;
  match send.action, receive.action with
  | CH.Local result network _, HT.Network _ _ _ _ received ->
    (match received.completed_drive_outcome with
     | BS.DriveYield input _ _ _ ->
       let bytes = BN.result_input input in
       Seq.lemma_eq_intro (B.append B.empty bytes) bytes;
       Seq.lemma_eq_elim (B.append B.empty bytes) bytes;
       Clear.complete_message_prefix (M.ClientHello hello) receive.before.cs_model.model_record.record_read bytes B.empty;
       Clear.framing (M.ClientHello hello);
       assert (SZ.v result.ready_local_resp.network_out_len <= B.length network);
       complete_write network result.ready_local_written result.ready_local_resp.network_out_len (B.length bytes)
     | _ -> false_elim ())
  | _, _ -> false_elim ()
