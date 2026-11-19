module Atlas.KeySchedule.PairedStartupReplay

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module KEX = TLS13.KEX
module P = TLS.Crypto
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module Material = Atlas.KeySchedule.Derivations
module Initial = Atlas.KeySchedule.ClientInitialReplay
module Entry = Atlas.KeySchedule.ClientConnectReplay
module Metadata = Atlas.KeySchedule.ClientHelloSampling
module Auxiliary = Atlas.KeySchedule.ClientStartupAuxiliary
module Inputs = Atlas.KeySchedule.HandshakePublicInputs
module Public = Atlas.KeySchedule.ClientPublicPrefix
module Prefix = Atlas.KeySchedule.ClientHelloSendReplay
module Receiving = Atlas.KeySchedule.ClientStartupReceiving
module Client = Atlas.KeySchedule.ClientStartupHandshake
module Transcript = Atlas.KeySchedule.ClientHelloTranscript
module Pair = Atlas.KeySchedule.PairedHandshakeFrontend
module Prepare = Atlas.KeySchedule.PairedHandshakePreparation
module Server = Atlas.KeySchedule.HandshakePublicOutput
module Serialize = Atlas.KeySchedule.HelloSerializer
module Signing = Atlas.KeySchedule.Signing
module Read = Atlas.KeySchedule.ReadReplay
module Stop = Atlas.KeySchedule.ClientServerHelloStopReplay
module Wire = Atlas.KeySchedule.ClientServerHelloWire
module History = Common.TCP.History
module R = TLS13.Record.Spec
module E = Atlas.KeySchedule.Encoding
module Hello = Atlas.KeySchedule.ClientHello
module Sample = Atlas.KeySchedule.HelloSampling
module Controller = Atlas.KeySchedule.HandshakeController
module ServerTransport = Atlas.KeySchedule.ServerHelloTransport
module AllAuxiliary = Atlas.KeySchedule.HandshakeAuxiliary
module Write = Atlas.KeySchedule.WriteReplay
module W = TLS13.Wire.Spec
module M = TLS13.Messages

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let keys (p:P.primitives) (x:X.functions) (value:Auxiliary.sample)
  (own:C.x25519_private{not KEX.client_offers_hybrid}) (peer:C.x25519_private) (transcript:TLS.Types.bytes)
  : Lemma
      (requires (Auxiliary.observed own value).successful)
      (ensures Receiving.keys p x (Auxiliary.observed own value) peer transcript ==
        Material.no_psk p (DH.shared x (DH.encode own) (DH.encode (x.public peer))) transcript [])
  =
  Inputs.startup_success own value;
  let startup = Auxiliary.observed own value in
  assert (startup.draws ==
    [{TLS13.Crypto.RandomTrace.width=32; TLS13.Crypto.RandomTrace.value=value.random};
     {TLS13.Crypto.RandomTrace.width=32; TLS13.Crypto.RandomTrace.value=Some own};
     {TLS13.Crypto.RandomTrace.width=32; TLS13.Crypto.RandomTrace.value=value.auxiliary}]);
  let _,sampled,_ = Metadata.seeds startup.draws in
  assert (sampled == own);
  reveal_opaque (`%Receiving.keys) Receiving.keys

private let sent_packet (p256:Metadata.p256_public_function) (config:Initial.config)
  (serialize:Serialize.client_serializer) (fuel:nat) (connected:bool)
  (write:Write.writer) (index:nat) (value:Auxiliary.sample) (own:C.x25519_public)
  : Lemma (
      match Public.observe p256 config serialize fuel connected write index value own with
      | Prefix.Stopped _ _ -> True
      | Prefix.Sent sent _ -> sent == Public.packet p256 config serialize value own)
  =
  let packet = Public.packet p256 config serialize value own in
  E.bytes_roundtrip packet;
  FStar.Seq.lemma_eq_intro
    (FStar.Seq.slice (E.to_bytes packet) 0 (B.length (E.to_bytes packet))) (E.to_bytes packet);
  FStar.Seq.lemma_eq_elim
    (FStar.Seq.slice (E.to_bytes packet) 0 (B.length (E.to_bytes packet))) (E.to_bytes packet);
  if not connected || fuel <= 1 then ()
  else if value.selected && Some? value.random && Some? value.auxiliary then ()

private let wire_transcript (client_serialize:Serialize.client_serializer)
  (serialize:Serialize.serializer) (view:Sample.public_view) (fragment:TLS.Types.bytes)
  : Lemma
      (requires Serialize.realizes serialize view /\
        (let input,own,_ = view in Serialize.client_realizes client_serialize input.client own) /\
        fragment == E.from_bytes (W.serialize_handshake (M.ServerHello (ServerTransport.message view))))
      (ensures (
        let input,own,_ = view in
        serialize view == E.from_bytes (B.append
          (E.to_bytes (Transcript.payload (client_serialize input.client own))) (E.to_bytes fragment))))
  =
  let input,own,_ = view in
  Hello.constructed input.client own;
  Transcript.cleartext (M.ClientHello (Hello.message input.client own));
  E.bytes_inverse (W.serialize_handshake (M.ClientHello (Hello.message input.client own)));
  E.bytes_inverse (W.serialize_handshake (M.ServerHello (ServerTransport.message view)))

let transcript (p256:Metadata.p256_public_function) (config:Initial.config)
  (client_serialize:Serialize.client_serializer{Serialize.client_agrees config client_serialize})
  (serialize:Serialize.serializer) (fuel:nat) (connected:bool)
  (plan:Pair.client_plan) (value:Auxiliary.sample) (view:Sample.public_view)
  : Lemma
      (requires Serialize.realizes serialize view /\
        (let input,_,_ = view in Inputs.client p256 config value == Some input.client) /\
        plan.fragment == E.from_bytes (W.serialize_handshake (M.ServerHello (ServerTransport.message view))))
      (ensures (
        let _,own,_ = view in
        match Public.observe p256 config client_serialize fuel connected plan.write plan.write_index value own with
        | Prefix.Stopped _ _ -> True
        | Prefix.Sent sent _ ->
          serialize view == E.from_bytes
            (B.append (E.to_bytes (Transcript.payload sent)) (E.to_bytes plan.fragment))))
  =
  let input,own,_ = view in
  sent_packet p256 config client_serialize fuel connected plan.write plan.write_index value own;
  assert (Metadata.metadata_ready config /\ Serialize.client_canonical config input.client);
  wire_transcript client_serialize serialize view plan.fragment;
  match Public.observe p256 config client_serialize fuel connected plan.write plan.write_index value own with
  | Prefix.Stopped _ _ -> ()
  | Prefix.Sent sent _ -> assert (sent == client_serialize input.client own)

let prepared_transcript (p256:Metadata.p256_public_function) (config:Initial.config)
  (client_serialize:Serialize.client_serializer{Serialize.client_agrees config client_serialize})
  (serialize:Serialize.serializer{Serialize.agrees config serialize})
  (fuel:nat) (connected start:bool) (plan:Pair.client_plan)
  (receive:Metadata.receive) (select:Controller.selection)
  (packet:ServerTransport.serializer) (write:Write.writer) (index:nat)
  (value:AllAuxiliary.sample) (own peer:C.x25519_public)
  : Lemma
      (requires (match Server.prepare p256 config start receive select packet write index value own peer with
        | Server.Stopped _ -> True
        | Server.Protected view _ ->
          plan.fragment == E.from_bytes (W.serialize_handshake (M.ServerHello (ServerTransport.message view)))))
      (ensures (
        match Server.prepare p256 config start receive select packet write index value own peer with
        | Server.Stopped _ -> True
        | Server.Protected view _ ->
          (match Public.observe p256 config client_serialize fuel connected plan.write plan.write_index value.client own with
           | Prefix.Stopped _ _ -> True
           | Prefix.Sent sent _ ->
             serialize view == E.from_bytes
               (B.append (E.to_bytes (Transcript.payload sent)) (E.to_bytes plan.fragment)))))
  =
  if not start then ()
  else match Inputs.receive p256 config receive value.client own with
  | None -> ()
  | Some ready ->
    (match Inputs.project p256 config value.client value.rest.server ready own peer with
     | None -> ()
     | Some view ->
       assert (Metadata.metadata_ready config /\ Serialize.canonical config view);
       match select view with
       | None -> ()
       | Some _ -> transcript p256 config client_serialize serialize fuel connected plan value.client view)

let correspondence (p:P.primitives) (x:X.functions) (p256:Metadata.p256_public_function)
  (config:Initial.config) (client_serialize:Serialize.client_serializer)
  (fuel:nat) (connected:bool) (plan:Pair.client_plan) (value:Auxiliary.sample)
  (serialize:Serialize.serializer) (signing:option Signing.nonce) (selected:Server.stage)
  (hello:TLS13.Wire.Generated.ServerHello.serverHello{Wire.profile hello}) (state:R.direction_state)
  (own peer:C.x25519_private)
  : Lemma
      (requires (
        let prefix = Public.observe p256 config client_serialize fuel connected plan.write plan.write_index value (x.public own) in
        match selected with
        | Server.Stopped sent ->
          Read.realizes plan.more /\ Stop.causal sent (plan.reader sent) /\
          plan.packet == E.from_bytes (Wire.packet hello) /\
          History.bytes_exact_prefix (E.to_bytes sent) (Wire.packet hello)
        | Server.Protected view _ ->
          (match prefix with
           | Prefix.Stopped _ _ -> True
           | Prefix.Sent sent _ ->
             serialize view == E.from_bytes
               (B.append (E.to_bytes (Transcript.payload sent)) (E.to_bytes plan.fragment)))))
      (ensures (
        let prefix = Public.observe p256 config client_serialize fuel connected plan.write plan.write_index value (x.public own) in
        Pair.real_output p x serialize signing (Prepare.lift plan prefix selected) own peer ==
          Client.observe p x p256 config client_serialize fuel connected plan peer
            (Server.real_output p x serialize signing selected own peer)
            (if connected && fuel > 0 then Some (Auxiliary.observed own value) else None)))
  =
  let prefix = Public.observe p256 config client_serialize fuel connected plan.write plan.write_index value (x.public own) in
  let sample = if connected && fuel > 0 then Some (Auxiliary.observed own value) else None in
  Public.correspondence x p256 config client_serialize fuel connected plan.write plan.write_index value own;
  Client.sent_sample x p256 config client_serialize fuel connected plan sample;
  match prefix with
  | Prefix.Stopped _ _ ->
    (match selected with | Server.Stopped _ | Server.Protected _ _ -> ())
  | Prefix.Sent sent remaining ->
    assert (connected /\ fuel > 0 /\ (Auxiliary.observed own value).successful);
    let transcript = E.from_bytes (B.append (E.to_bytes (Transcript.payload sent)) (E.to_bytes plan.fragment)) in
    keys p x value own peer transcript;
    let material = Receiving.keys p x (Auxiliary.observed own value) peer transcript in
    (match selected with
     | Server.Stopped _ ->
       Prepare.correspondence plan prefix selected serialize signing hello state
         material.client_handshake material.server_handshake
     | Server.Protected _ _ -> ())
