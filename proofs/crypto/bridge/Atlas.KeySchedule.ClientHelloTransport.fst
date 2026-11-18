module Atlas.KeySchedule.ClientHelloTransport

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module ST = TLS13.Impl.Server.Types
module HT = TLS13.Impl.Server.HandshakeTrace
module BS = Common.BufferedStream
module CPI = Common.ProtocolImplementation
module History = Common.TCP.History
module Bounds = TLS13.Impl.ConnectionState.Bounds
module Client = Atlas.KeySchedule.ClientHello
module ClientSampling = Atlas.KeySchedule.ClientHelloSampling
module Selection = Atlas.KeySchedule.ServerSelection
module Serialize = Atlas.KeySchedule.HelloSerializer
module Receive = Atlas.KeySchedule.ServerClientHello
module Read = Atlas.KeySchedule.ReadReplay
module Write = Atlas.KeySchedule.WriteReplay
module Records = Atlas.KeySchedule.Records
module Clear = Atlas.KeySchedule.CleartextWire
module E = Atlas.KeySchedule.Encoding
module M = TLS13.Messages
module Seq = FStar.Seq
module L = FStar.List.Tot
module SZ = FStar.SizeT

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

noeq type network = {
  write: Write.writer;
  reads: TLS.Types.bytes -> Read.reader;
  write_index: nat;
  read_index: nat;
  read_fuel: nat
}

type result = {
  output: Records.write_observation;
  input: Read.result;
  accepted: bool
}

let sent (wire:TLS.Types.bytes) (net:network) : Records.write_observation =
  Records.observe_write wire (net.write net.write_index [] wire)

let run (serialize:Serialize.client_serializer) (client:Client.public_inputs)
  (key:C.x25519_public) (net:network) : result =
  let wire = serialize client key in
  let output = sent wire net in
  let input = Read.run net.read_fuel Read.record_more (net.reads output.sent) net.read_index [] [] in
  {output; input;
   accepted=(input.status = Read.InputReady && L.length wire <= Bounds.max_client_hello_len + 5)}

let receive (serialize:Serialize.client_serializer) (scheme:TLS13.Types.signature_scheme)
  (client_fuel server_fuel:nat) (server_entered:bool) (net:network) : ClientSampling.receive =
  Selection.receive scheme (fun client key ->
    client_fuel >= 2 && server_entered && server_fuel >= 3 && (run serialize client key net).accepted)

private let prefix_written (wire network:B.bytes) (requested written:SZ.t)
  : Lemma
      (requires SZ.v written <= SZ.v requested /\ SZ.v requested <= B.length network /\
        CPI.output_prefix network requested == wire)
      (ensures CPI.output_prefix network written == Seq.slice wire 0 (SZ.v written))
  =
  Seq.lemma_eq_intro (CPI.output_prefix network written) (Seq.slice wire 0 (SZ.v written));
  Seq.lemma_eq_elim (CPI.output_prefix network written) (Seq.slice wire 0 (SZ.v written))

let actual_write (wire:TLS.Types.bytes) (net:network)
  (network:B.bytes) (requested written:SZ.t)
  : Lemma
      (requires SZ.v written <= SZ.v requested /\ SZ.v requested <= B.length network /\
        CPI.output_prefix network requested == E.to_bytes wire /\
        net.write net.write_index [] wire == SZ.v written)
      (ensures (sent wire net).sent == E.from_bytes (CPI.output_prefix network written) /\
        ((sent wire net).complete <==> SZ.eq written requested))
  =
  prefix_written (E.to_bytes wire) network requested written;
  SZ.size_v_inj written;
  SZ.size_v_inj requested

private let started_initial (config:CS.connection_config{config.config_role == CS.ServerEndpoint})
  : Lemma (
      let before = CM.started_server_state (CS.initial config) in
      ST.server_connection_control_not_failed before /\ before.cs_wire_log.raw_received == B.empty)
  =
  Seq.lemma_eq_intro (B.append B.empty B.empty) B.empty;
  Seq.lemma_eq_elim (B.append B.empty B.empty) B.empty

let actual_receive (serialize:Serialize.client_serializer)
  (client:Client.public_inputs) (key:C.x25519_public) (net:network)
  (config:CS.connection_config{config.config_role == CS.ServerEndpoint /\ Some? config.config_server})
  (identity secret:B.bytes) (step:HT.step)
  : Lemma
      (requires Serialize.client_realizes serialize client key /\
        HT.valid identity secret step /\ HT.Network? step.action /\
        step.before == CM.started_server_state (CS.initial config) /\ HT.reads_from B.empty [step] /\
        History.bytes_exact_prefix (Receive.received step) (Clear.packet (M.ClientHello (Client.message client key))) /\
        (match step.action with
         | HT.Network _ _ _ _ result ->
           SZ.v (Ghost.reveal result.completed_drive_read_fuel) == net.read_fuel /\
           Read.policy (net.reads (sent (serialize client key) net).sent) net.read_index [] []
             (Ghost.reveal result.completed_drive_read_chunks)
         | _ -> False))
      (ensures (match step.action with
        | HT.Network _ _ _ _ result ->
          ((run serialize client key net).accepted <==> BS.DriveYield? result.completed_drive_outcome) /\
          (run serialize client key net).input.received == E.from_bytes (Receive.received step) /\
          (run serialize client key net).input.fuel_left == SZ.v (BS.drive_fuel_left result.completed_drive_outcome)
        | _ -> False))
  =
  started_initial config;
  Client.constructed client key;
  Client.parseback client key;
  let hello = Client.message client key in
  Clear.framing (M.ClientHello hello);
  Receive.initial_ready config hello;
  let read = net.reads (sent (serialize client key) net).sent in
  Receive.replay identity secret step read net.read_index;
  Receive.accepted_replay hello identity secret step read net.read_index net.read_fuel
