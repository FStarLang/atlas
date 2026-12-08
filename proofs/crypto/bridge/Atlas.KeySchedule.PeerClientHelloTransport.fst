module Atlas.KeySchedule.PeerClientHelloTransport

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CH = TLS13.Impl.Client.HandshakeTrace
module HT = TLS13.Impl.Server.HandshakeTrace
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BS = Common.BufferedStream
module DS = TLS13.Impl.Client.Driver.State
module Q = TLS13.Impl.ConnectionState.Queries
module RT = TLS13.Crypto.RandomTrace
module KEX = TLS13.KEX
module CPI = Common.ProtocolImplementation
module Startup = Atlas.KeySchedule.ClientStartup
module Draws = Atlas.KeySchedule.ClientStartupSampling
module Initial = Atlas.KeySchedule.ClientInitialPrefix
module Production = Atlas.KeySchedule.ClientHelloProduction
module Client = Atlas.KeySchedule.ClientHelloSampling
module Hello = Atlas.KeySchedule.ClientHello
module Public = Atlas.KeySchedule.PeerPublicClientHello
module PeerStartup = Atlas.KeySchedule.PeerStartup
module Frames = Atlas.KeySchedule.PeerInitialPrefix
module Prefix = Atlas.KeySchedule.ClientFlightTransport
module Transport = Atlas.KeySchedule.ClientHelloTransport
module Serialize = Atlas.KeySchedule.HelloSerializer
module Receive = Atlas.KeySchedule.ServerClientHello
module Selection = Atlas.KeySchedule.ServerSelection
module Read = Atlas.KeySchedule.ReadReplay
module Clear = Atlas.KeySchedule.CleartextWire
module E = Atlas.KeySchedule.Encoding
module X = Atlas.KeySchedule.X25519
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module Seq = FStar.Seq
module SZ = FStar.SizeT

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let write_policy (net:Transport.network) (send:CH.step) : GTot prop =
  match send.action with
  | CH.Local result network _ ->
    net.write net.write_index []
      (E.from_bytes (CPI.output_prefix network result.ready_local_resp.network_out_len)) ==
        SZ.v result.ready_local_written
  | _ -> False

let read_policy (net:Transport.network) (send:CH.step) (receive:HT.step) : GTot prop =
  match receive.action with
  | HT.Network _ _ _ _ result ->
    SZ.v (Ghost.reveal result.completed_drive_read_fuel) == net.read_fuel /\
    Read.policy (net.reads (E.from_bytes (CH.step_sent B.empty send.action))) net.read_index [] []
      (Ghost.reveal result.completed_drive_read_chunks)
  | _ -> False

private let prepend_empty (raw:B.bytes) : Lemma (B.append B.empty raw == raw) =
  Seq.lemma_eq_intro (B.append B.empty raw) raw;
  Seq.lemma_eq_elim (B.append B.empty raw) raw

private let append_empty (raw:B.bytes) : Lemma (B.append raw B.empty == raw) =
  Seq.lemma_eq_intro (B.append raw B.empty) raw;
  Seq.lemma_eq_elim (B.append raw B.empty) raw

private let initial_reads (start probe receive:HT.step) (rest:list HT.step)
  : Lemma
      (requires HT.reads_from B.empty (start::probe::receive::rest) /\
        start.action == HT.StartServer /\ HT.Local? probe.action)
      (ensures HT.reads_from B.empty [receive])
  =
  assert (HT.reads_from B.empty (probe::receive::rest));
  assert (HT.reads_from B.empty (receive::rest))

private let client_valid (before after:CS.connection_state) (history final_history:RT.trace)
  (start drained send:CH.step) (rest:list CH.step)
  : Lemma
      (requires CH.follows before after history final_history (start::drained::send::rest))
      (ensures CH.valid send)
  =
  assert (CH.follows start.after after start.final_history final_history (drained::send::rest));
  assert (CH.follows drained.after after drained.final_history final_history (send::rest))

let received (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function{Client.realizes_p256 p256})
  (identity secret:B.bytes) (r:Public.execution)
  (serialize:Serialize.client_serializer{Serialize.client_agrees r.client_config serialize})
  (config:CS.server_config)
  (scheme:TLS13.Types.signature_scheme{
    scheme == C.credential_signature_scheme config.server_credential_identity})
  (net:Transport.network) (draws:RT.trace)
  (kind:Public.outcome{
    match kind with
    | Public.ClientHelloAccepted ds | Public.ReceiveStopped ds _ -> ds == draws
    | _ -> False})
  (client_start client_started send:CH.step) (client_tail:list CH.step)
  (server_start probe receive:HT.step) (server_tail:list HT.step)
  : Ghost (Draws.outcome & Hello.public_inputs & C.x25519_public)
      (requires Public.valid identity secret r /\ Public.causal r /\ not KEX.client_offers_hybrid /\
        r.server_config.config_server == Some config /\
        Public.receipt identity secret r kind /\
        r.client_steps == client_start::client_started::send::client_tail /\
        r.server_steps == server_start::probe::receive::server_tail /\
        write_policy net send /\ read_policy net send receive)
      (ensures (fun (startup,input,key) ->
        startup.draws == draws /\ startup.successful /\
        Client.metadata_ready r.client_config /\
        (input,key) == Client.sampled_start x p256 r.client_config startup.draws /\
        ((Transport.run serialize input key net).accepted <==> Public.ClientHelloAccepted? kind) /\
        (Transport.run serialize input key net).output.sent ==
          E.from_bytes (CH.step_sent B.empty send.action) /\
        (Transport.run serialize input key net).input.received == E.from_bytes (Receive.received receive) /\
        (Public.ClientHelloAccepted? kind ==>
          (Selection.ready scheme input key <==> Q.server_parameters_ready receive.after)) /\
        Transport.receive serialize scheme r.client_fuel r.server_fuel (Some? r.server_last) net input key ==
          (if Public.ReceiveStopped? kind || r.server_fuel <= 2 then None
           else Some (Selection.ready scheme input key))))
  =
  let before = CS.initial r.client_config in
  assert (Startup.selected before send.before draws);
  client_valid before r.client_after r.history r.final_history
    client_start client_started send client_tail;
  assert_norm (SZ.v DS.driver_network_out_capacity == 20000);
  Frames.client_capacity 20000 client_start (client_started::send::client_tail);
  Frames.client_capacity 20000 client_started (send::client_tail);
  Frames.client_capacity 20000 send client_tail;
  Draws.selected_widths before send.before draws;
  Startup.selected_frame before send.before draws;
  Initial.initial r.client_config;
  Initial.selected_pending before send.before draws 20000;
  Production.actual send 20000;
  let start = Some?.v send.before.cs_model.model_handshake.hs_start in
  Client.actual before send.before draws start;
  Client.sampled_start_realizes x p256 r.client_config draws;
  let input,key = Client.sampled_start x p256 r.client_config draws in
  let _,_,_ = Client.seeds draws in
  assert (Serialize.client_canonical r.client_config input);
  assert (Serialize.client_realizes serialize input key);
  let packet = Clear.packet (M.ClientHello (Hello.message input key)) in
  assert (serialize input key == E.from_bytes packet);
  W.lemma_serialize_tls_message_handshake (M.ClientHello (CM.client_hello_of_start start));
  assert (Production.packet start == packet);
  E.bytes_inverse packet;
  prepend_empty packet;
  append_empty packet;
  Transport.started_initial r.server_config;
  (match send.action with
   | CH.Local result network application ->
     Production.written send.before send.after start result network application;
     Transport.actual_write (serialize input key) net network
       result.ready_local_resp.network_out_len result.ready_local_written;
     prepend_empty (CPI.output_prefix network result.ready_local_written)
   | _ -> false_elim ());
  assert ((Transport.sent (serialize input key) net).sent ==
    E.from_bytes (CH.step_sent B.empty send.action));
  initial_reads server_start probe receive server_tail;
  Prefix.prefix_transitive (Receive.received receive) (CH.step_sent B.empty send.action) packet;
  Transport.actual_receive serialize input key net r.server_config identity secret receive;
  if Public.ClientHelloAccepted? kind then (
    Receive.actual (Hello.message input key) identity secret receive B.empty;
    Selection.received r.server_config scheme input key packet
  );
  Draws.observed draws,input,key

let policy (net:Transport.network) (r:Public.execution) : GTot prop =
  match r.client_steps, r.server_steps with
  | _::_::send::_, _::_::receive::_ -> write_policy net send /\ read_policy net send receive
  | _, _ -> True

let refresh_decision (r:Public.execution) (kind:Public.outcome) (decision:option bool) : GTot prop =
  if Public.ClientHelloAccepted? kind && r.server_fuel >= 3 then
    match r.server_steps, decision with
    | _::_::receive::_, Some ready -> ready == true <==> Q.server_parameters_ready receive.HT.after
    | _, _ -> False
  else decision == None

noeq type initial_outcome = {
  kind: Public.outcome;
  startup: option Draws.outcome
}

let actual (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function{Client.realizes_p256 p256})
  (identity secret:B.bytes) (r:Public.execution{not KEX.client_offers_hybrid})
  (serialize:Serialize.client_serializer{Serialize.client_agrees r.client_config serialize})
  (config:CS.server_config)
  (scheme:TLS13.Types.signature_scheme{
    scheme == C.credential_signature_scheme config.server_credential_identity})
  (net:Transport.network)
  : Ghost initial_outcome
      (requires Public.valid identity secret r /\ Public.causal r /\
        r.server_config.config_server == Some config /\ policy net r)
      (ensures (fun result ->
        Public.receipt identity secret r result.kind /\
        Some? result.startup == PeerStartup.reached r /\
        (match result.startup with
         | None -> result.kind == Public.NoClientHello /\ r.final_history == r.history
         | Some startup ->
           PeerStartup.receipt r startup /\
           refresh_decision r result.kind
             (Client.receive_callback x p256 r.client_config
               (Transport.receive serialize scheme r.client_fuel r.server_fuel (Some? r.server_last) net)
               startup))))
  =
  let kind = Public.classify identity secret r in
  match kind with
  | Public.NoClientHello ->
    let startup = PeerStartup.no_hello identity secret r in
    (match startup with
     | None -> ()
     | Some sampled -> PeerStartup.no_hello_callback x p256 r serialize scheme net sampled);
    {kind; startup}
  | Public.EarlyServer draws ->
    let startup = PeerStartup.selected identity secret r draws kind in
    PeerStartup.early_callback x p256 r serialize scheme net startup;
    {kind; startup=Some startup}
  | Public.ReceiveStopped draws _ | Public.ClientHelloAccepted draws ->
    let startup = PeerStartup.selected identity secret r draws kind in
    (match r.client_steps, r.server_steps with
     | client_start::client_started::send::client_tail, server_start::probe::receive::server_tail ->
       let sampled,input,key = received x p256 identity secret r serialize config scheme net draws kind
         client_start client_started send client_tail server_start probe receive server_tail in
       assert (sampled == startup)
     | _, _ -> false_elim ());
    {kind; startup=Some startup}

(* ---- Both builds: the ClientHello of [Client.offer_start] (carrying the
   hybrid share in the hybrid build). ---- *)

let offer_received (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function{Client.realizes_p256 p256})
  (identity secret:B.bytes) (r:Public.execution)
  (serialize:Serialize.client_serializer{Serialize.client_offer_agrees r.client_config serialize})
  (config:CS.server_config)
  (scheme:TLS13.Types.signature_scheme{
    scheme == C.credential_signature_scheme config.server_credential_identity})
  (net:Transport.network) (draws:RT.trace)
  (kind:Public.outcome{
    match kind with
    | Public.ClientHelloAccepted ds | Public.ReceiveStopped ds _ -> ds == draws
    | _ -> False})
  (client_start client_started send:CH.step) (client_tail:list CH.step)
  (server_start probe receive:HT.step) (server_tail:list HT.step)
  : Ghost (Draws.outcome & Hello.public_inputs & C.x25519_public)
      (requires Public.valid identity secret r /\ Public.causal r /\
        r.server_config.config_server == Some config /\
        Public.receipt identity secret r kind /\
        r.client_steps == client_start::client_started::send::client_tail /\
        r.server_steps == server_start::probe::receive::server_tail /\
        write_policy net send /\ read_policy net send receive)
      (ensures (fun (startup,input,key) ->
        startup.draws == draws /\ startup.successful /\
        Client.metadata_ready r.client_config /\
        (input,key) == Client.offer_start x p256 r.client_config startup.draws /\
        ((Transport.run serialize input key net).accepted <==> Public.ClientHelloAccepted? kind) /\
        (Transport.run serialize input key net).output.sent ==
          E.from_bytes (CH.step_sent B.empty send.action) /\
        (Transport.run serialize input key net).input.received == E.from_bytes (Receive.received receive) /\
        (Public.ClientHelloAccepted? kind ==>
          (Selection.ready scheme input key <==> Q.server_parameters_ready receive.after)) /\
        Transport.receive serialize scheme r.client_fuel r.server_fuel (Some? r.server_last) net input key ==
          (if Public.ReceiveStopped? kind || r.server_fuel <= 2 then None
           else Some (Selection.ready scheme input key))))
  =
  let before = CS.initial r.client_config in
  assert (Startup.selected before send.before draws);
  client_valid before r.client_after r.history r.final_history
    client_start client_started send client_tail;
  assert_norm (SZ.v DS.driver_network_out_capacity == 20000);
  Frames.client_capacity 20000 client_start (client_started::send::client_tail);
  Frames.client_capacity 20000 client_started (send::client_tail);
  Frames.client_capacity 20000 send client_tail;
  Draws.selected_widths before send.before draws;
  Startup.selected_frame before send.before draws;
  Initial.initial r.client_config;
  Initial.selected_pending before send.before draws 20000;
  Production.actual send 20000;
  let start = Some?.v send.before.cs_model.model_handshake.hs_start in
  Client.offer_actual x p256 before send.before draws start;
  let input,key = Client.offer_start x p256 r.client_config draws in
  let _,_,_,_ = Client.offer_seeds draws in
  assert (Serialize.client_offer_canonical r.client_config input);
  assert (Serialize.client_realizes serialize input key);
  let packet = Clear.packet (M.ClientHello (Hello.message input key)) in
  assert (serialize input key == E.from_bytes packet);
  W.lemma_serialize_tls_message_handshake (M.ClientHello (CM.client_hello_of_start start));
  assert (Production.packet start == packet);
  E.bytes_inverse packet;
  prepend_empty packet;
  append_empty packet;
  Transport.started_initial r.server_config;
  (match send.action with
   | CH.Local result network application ->
     Production.written send.before send.after start result network application;
     Transport.actual_write (serialize input key) net network
       result.ready_local_resp.network_out_len result.ready_local_written;
     prepend_empty (CPI.output_prefix network result.ready_local_written)
   | _ -> false_elim ());
  assert ((Transport.sent (serialize input key) net).sent ==
    E.from_bytes (CH.step_sent B.empty send.action));
  initial_reads server_start probe receive server_tail;
  Prefix.prefix_transitive (Receive.received receive) (CH.step_sent B.empty send.action) packet;
  Transport.actual_receive serialize input key net r.server_config identity secret receive;
  if Public.ClientHelloAccepted? kind then (
    Receive.actual (Hello.message input key) identity secret receive B.empty;
    Selection.received r.server_config scheme input key packet
  );
  Draws.observed draws,input,key

let offer_actual (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function{Client.realizes_p256 p256})
  (identity secret:B.bytes) (r:Public.execution)
  (serialize:Serialize.client_serializer{Serialize.client_offer_agrees r.client_config serialize})
  (config:CS.server_config)
  (scheme:TLS13.Types.signature_scheme{
    scheme == C.credential_signature_scheme config.server_credential_identity})
  (net:Transport.network)
  : Ghost initial_outcome
      (requires Public.valid identity secret r /\ Public.causal r /\
        r.server_config.config_server == Some config /\ policy net r)
      (ensures (fun result ->
        Public.receipt identity secret r result.kind /\
        Some? result.startup == PeerStartup.reached r /\
        (match result.startup with
         | None -> result.kind == Public.NoClientHello /\ r.final_history == r.history
         | Some startup ->
           PeerStartup.receipt r startup /\
           refresh_decision r result.kind
             (Client.offer_callback x p256 r.client_config
               (Transport.receive serialize scheme r.client_fuel r.server_fuel (Some? r.server_last) net)
               startup))))
  =
  let kind = Public.classify identity secret r in
  match kind with
  | Public.NoClientHello ->
    let startup = PeerStartup.no_hello identity secret r in
    (match startup with
     | None -> ()
     | Some sampled -> PeerStartup.offer_no_hello_callback x p256 r serialize scheme net sampled);
    {kind; startup}
  | Public.EarlyServer draws ->
    let startup = PeerStartup.selected identity secret r draws kind in
    PeerStartup.offer_early_callback x p256 r serialize scheme net startup;
    {kind; startup=Some startup}
  | Public.ReceiveStopped draws _ | Public.ClientHelloAccepted draws ->
    let startup = PeerStartup.selected identity secret r draws kind in
    (match r.client_steps, r.server_steps with
     | client_start::client_started::send::client_tail, server_start::probe::receive::server_tail ->
       let sampled,input,key = offer_received x p256 identity secret r serialize config scheme net draws kind
         client_start client_started send client_tail server_start probe receive server_tail in
       assert (sampled == startup)
     | _, _ -> false_elim ());
    {kind; startup=Some startup}
