module Atlas.KeySchedule.PairedHandshakePlans

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module Initial = Atlas.KeySchedule.ClientInitialReplay
module Metadata = Atlas.KeySchedule.ClientHelloSampling
module Inputs = Atlas.KeySchedule.HandshakePublicInputs
module Auxiliary = Atlas.KeySchedule.HandshakeAuxiliary
module Sample = Atlas.KeySchedule.HelloSampling
module Server = Atlas.KeySchedule.HandshakePublicOutput
module Transport = Atlas.KeySchedule.ServerHelloTransport
module Hello = Atlas.KeySchedule.ServerHello
module Controller = Atlas.KeySchedule.HandshakeController
module Pair = Atlas.KeySchedule.PairedHandshakeFrontend
module Transcript = Atlas.KeySchedule.ClientHelloTranscript
module Wire = Atlas.KeySchedule.ClientServerHelloWire
module Write = Atlas.KeySchedule.WriteReplay
module E = Atlas.KeySchedule.Encoding
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module History = Common.TCP.History
module Seq = FStar.Seq
module Serialize = Atlas.KeySchedule.HelloSerializer
module Prepare = Atlas.KeySchedule.PairedHandshakePreparation
module Frontend = Atlas.KeySchedule.PublicHandshakeFrontend
module Mixture = Atlas.KeySchedule.PairedHandshakeMixture
module Replay = Atlas.KeySchedule.PairedStartupReplay
module Public = Atlas.KeySchedule.ClientPublicPrefix
module Client = Atlas.KeySchedule.ClientStartupHandshake
module StartupAuxiliary = Atlas.KeySchedule.ClientStartupAuxiliary
module Read = Atlas.KeySchedule.ReadReplay
module Stop = Atlas.KeySchedule.ClientServerHelloStopReplay
module X = Atlas.KeySchedule.X25519
module P = TLS.Crypto
module R = TLS13.Record.Spec

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let view (p256:Metadata.p256_public_function) (config:Initial.config) (start:bool)
  (receive:Metadata.receive) (fallback:Sample.public_view)
  (value:Auxiliary.sample) (own peer:C.x25519_public) : Sample.public_view =
  // The fallback supplies a framing witness when no ServerHello was produced.
  if not start then fallback
  else match Inputs.receive p256 config receive value.client own with
  | None -> fallback
  | Some ready ->
    (match Inputs.project p256 config value.client value.rest.server ready own peer with
     | None -> fallback
     | Some selected -> selected)

let with_hello (base:Pair.client_plan) (packet:Transport.serializer) (selected:Sample.public_view)
  : Pair.client_plan =
  {base with Pair.packet=packet selected; Pair.fragment=Transcript.payload (packet selected)}

let plans (p256:Metadata.p256_public_function) (config:Initial.config) (start:bool)
  (receive:Metadata.receive) (fallback:Sample.public_view)
  (base:Sample.public_view -> Tot Pair.client_plan) (packet:Transport.serializer)
  (value:Auxiliary.sample) (own peer:C.x25519_public) : Pair.client_plan =
  let selected = view p256 config start receive fallback value own peer in
  with_hello (base selected) packet selected

let profile (base:Pair.client_plan) (packet:Transport.serializer)
  (selected:Sample.public_view{Transport.realizes packet selected})
  : Lemma (
      let hello = Transport.message selected in
      let plan = with_hello base packet selected in
      Wire.profile hello /\ plan.packet == E.from_bytes (Wire.packet hello) /\
      plan.fragment == E.from_bytes (W.serialize_handshake (M.ServerHello hello)))
  =
  let input,_,peer = selected in
  Hello.constructed input.server_random peer input.client.random input.suite;
  Hello.length input.server_random peer input.client.random input.suite;
  Transcript.cleartext (M.ServerHello (Transport.message selected))

private let written_prefix (packet:Transport.serializer)
  (selected:Sample.public_view{Transport.realizes packet selected}) (write:Write.writer) (index:nat)
  : Lemma (History.bytes_exact_prefix (E.to_bytes (Transport.run packet selected write index).sent)
      (Wire.packet (Transport.message selected)))
  =
  let wire = Wire.packet (Transport.message selected) in
  E.bytes_inverse wire;
  E.bytes_inverse (Seq.slice (E.to_bytes (packet selected)) 0 (write index [] (packet selected)))

private let empty_prefix (bytes:B.bytes)
  : Lemma (History.bytes_exact_prefix (E.to_bytes []) bytes)
  =
  Seq.lemma_eq_intro (E.to_bytes []) (Seq.slice bytes 0 0)

let prepared (p256:Metadata.p256_public_function) (config:Initial.config) (start:bool)
  (receive:Metadata.receive) (fallback:Sample.public_view)
  (base:Sample.public_view -> Tot Pair.client_plan)
  (packet:Transport.serializer{forall selected. Transport.realizes packet selected})
  (select:Controller.selection) (write:Write.writer) (index:nat)
  (value:Auxiliary.sample) (own peer:C.x25519_public)
  : Lemma (
      let selected = view p256 config start receive fallback value own peer in
      let hello = Transport.message selected in
      let plan = plans p256 config start receive fallback base packet value own peer in
      Wire.profile hello /\ plan.packet == E.from_bytes (Wire.packet hello) /\
      plan.fragment == E.from_bytes (W.serialize_handshake (M.ServerHello hello)) /\
      (match Server.prepare p256 config start receive select packet write index value own peer with
       | Server.Stopped sent -> History.bytes_exact_prefix (E.to_bytes sent) (Wire.packet hello)
       | Server.Protected actual _ -> actual == selected))
  =
  let selected = view p256 config start receive fallback value own peer in
  profile (base selected) packet selected;
  empty_prefix (Wire.packet (Transport.message selected));
  if not start then ()
  else match Inputs.receive p256 config receive value.client own with
  | None -> ()
  | Some ready ->
    (match Inputs.project p256 config value.client value.rest.server ready own peer with
     | None -> ()
     | Some actual ->
       match select actual with
       | None -> written_prefix packet actual write index
       | Some _ -> ())

let selection (p256:Metadata.p256_public_function) (config:Initial.config)
  (client_serialize:Serialize.client_serializer) (fuel:nat) (connected:bool)
  (receive:Metadata.receive) (fallback:Sample.public_view)
  (base:Sample.public_view -> Tot Pair.client_plan) (packet:Transport.serializer)
  (select:Controller.selection) (write:Write.writer) (index:nat)
  (value:Auxiliary.sample) : Pair.selection =
  let start = connected && fuel > 0 in
  Prepare.select p256 config client_serialize fuel connected
    (plans p256 config start receive fallback base packet value) value.client
    (Server.prepare p256 config start receive select packet write index value)

let observer (p256:Metadata.p256_public_function) (config:Initial.config)
  (client_serialize:Serialize.client_serializer) (serialize:Serialize.serializer)
  (fuel:nat) (connected:bool) (receive:Metadata.receive) (fallback:Sample.public_view)
  (base:Sample.public_view -> Tot Pair.client_plan) (packet:Transport.serializer)
  (select:Controller.selection) (write:Write.writer) (index:nat)
  (test:Pair.observation -> Tot bool) : Mixture.observer = {
  Mixture.serialize=serialize;
  Mixture.select=selection p256 config client_serialize fuel connected receive fallback base packet select write index;
  Mixture.test=test
}

let valid (p256:Metadata.p256_public_function) (config:Initial.config)
  (client_serialize:Serialize.client_serializer) (serialize:Serialize.serializer{Serialize.agrees config serialize})
  (fuel:nat) (connected:bool) (receive:Metadata.receive) (fallback:Sample.public_view)
  (base:Sample.public_view -> Tot Pair.client_plan) (packet:Transport.serializer)
  (select:Controller.selection) (write:Write.writer) (index:nat)
  (test:Pair.observation -> Tot bool)
  : Lemma (Mixture.valid (observer p256 config client_serialize serialize fuel connected
      receive fallback base packet select write index test))
  =
  let start = connected && fuel > 0 in
  let one (value:Auxiliary.sample)
    : Lemma (Pair.valid serialize
        (selection p256 config client_serialize fuel connected receive fallback base packet select write index value)) =
    Frontend.prepared p256 config serialize start receive select packet write index value;
    Prepare.valid p256 config client_serialize fuel connected
      (plans p256 config start receive fallback base packet value) value.client serialize
      (Server.prepare p256 config start receive select packet write index value) in
  FStar.Classical.forall_intro one

let correspondence (p:P.primitives) (x:X.functions) (p256:Metadata.p256_public_function)
  (config:Initial.config) (client_serialize:Serialize.client_serializer{Serialize.client_agrees config client_serialize})
  (serialize:Serialize.serializer{Serialize.agrees config serialize})
  (fuel:nat) (connected:bool) (receive:Metadata.receive) (fallback:Sample.public_view)
  (base:Sample.public_view -> Tot Pair.client_plan)
  (packet:Transport.serializer{forall selected. Transport.realizes packet selected})
  (select:Controller.selection) (write:Write.writer) (index:nat)
  (test:Pair.observation -> Tot bool) (value:Auxiliary.sample) (state:R.direction_state)
  (own peer:C.x25519_private)
  : Lemma
      (requires forall selected.
        Read.realizes (base selected).more /\
        (forall sent. Stop.causal sent ((base selected).reader sent)))
      (ensures (
        let start = connected && fuel > 0 in
        let plan = plans p256 config start receive fallback base packet value (x.public own) (x.public peer) in
        let server = Server.prepare p256 config start receive select packet write index value (x.public own) (x.public peer) in
        Mixture.observation p x (observer p256 config client_serialize serialize fuel connected
          receive fallback base packet select write index test) value (own,peer) ==
          Client.observe p x p256 config client_serialize fuel connected plan peer
            (Server.real_output p x serialize value.rest.signing server own peer)
            (if start then Some (StartupAuxiliary.observed own value.client) else None)))
  =
  let start = connected && fuel > 0 in
  let selected = view p256 config start receive fallback value (x.public own) (x.public peer) in
  let plan = plans p256 config start receive fallback base packet value (x.public own) (x.public peer) in
  let server = Server.prepare p256 config start receive select packet write index value (x.public own) (x.public peer) in
  prepared p256 config start receive fallback base packet select write index value (x.public own) (x.public peer);
  Replay.prepared_transcript p256 config client_serialize serialize fuel connected start plan receive select
    packet write index value (x.public own) (x.public peer);
  Replay.correspondence p x p256 config client_serialize fuel connected plan value.client serialize
    value.rest.signing server (Transport.message selected) state own peer
