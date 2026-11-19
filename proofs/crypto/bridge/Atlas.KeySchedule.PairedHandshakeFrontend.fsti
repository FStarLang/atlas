module Atlas.KeySchedule.PairedHandshakeFrontend

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module DS = TLS13.Impl.Client.Driver.State
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module P = TLS.Crypto
module Check = TLS.Check
module Serialize = Atlas.KeySchedule.HelloSerializer
module Transcript = Atlas.KeySchedule.Transcript
module Sample = Atlas.KeySchedule.HelloSampling
module Controller = Atlas.KeySchedule.HandshakeController
module Output = Atlas.KeySchedule.HandshakePublicOutput
module Signing = Atlas.KeySchedule.Signing
module Material = Atlas.KeySchedule.Derivations
module Adversary = Atlas.KeySchedule.PublicHandshakeAdversary
module Frontend = Atlas.KeySchedule.PublicHandshakeFrontend
module Client = Atlas.KeySchedule.ClientHandshakeReplay
module Run = Atlas.KeySchedule.ClientReceiveController
module Receive = Atlas.KeySchedule.ClientReceive
module Auth = Atlas.KeySchedule.ClientAuthenticationInput
module Certificate = Atlas.KeySchedule.ClientCertificate
module Signature = Atlas.KeySchedule.ClientSignature
module Finished = Atlas.KeySchedule.Finished
module ClientOutput = Atlas.KeySchedule.ClientFinishedOutput
module Read = Atlas.KeySchedule.ReadReplay
module Write = Atlas.KeySchedule.WriteReplay

noeq type client_plan = {
  fuel: nat;
  hostname: B.bytes;
  certificate: Certificate.verifier;
  signature: Signature.verifier;
  more: Read.classifier;
  reader: TLS.Types.bytes -> Tot Read.reader;
  decoders: Receive.decoder_family;
  finished: Finished.builder;
  authenticate: Auth.builder;
  output: ClientOutput.builder;
  write: Write.writer;
  write_index: nat;
  initial: TLS.Types.bytes;
  before: Run.state;
  packet: TLS.Types.bytes;
  fragment: TLS.Types.bytes;
  seen: bool;
  suites: option (list TLS13.Types.cipher_suite)
}

type observation = {
  server_sent: TLS.Types.bytes;
  client_sent: TLS.Types.bytes;
  client_received: TLS.Types.bytes;
  client_status: DS.driver_workflow_status
}

let client (plan:client_plan) (sent:TLS.Types.bytes)
  (client server:TLS.Secrets.secret) : Client.result =
  Client.receive_hello plan.fuel plan.hostname plan.certificate plan.signature plan.more
    (plan.reader sent) plan.decoders plan.finished plan.authenticate plan.output plan.write plan.write_index
    plan.initial plan.before plan.packet plan.fragment plan.seen plan.suites client server

let observe (plan:client_plan) (sent:TLS.Types.bytes)
  (client_key server_key:TLS.Secrets.secret) : observation =
  let result = client plan sent client_key server_key in
  {server_sent=sent; client_sent=result.output.sent;
   client_received=result.receiving.final_state.received; client_status=result.output.status}

noeq type stage =
  | Stopped: observation -> stage
  | Protected: Sample.public_view -> Controller.flight_plan -> client_plan -> stage

type selection = C.x25519_public -> C.x25519_public -> stage

let erase (selected:stage) : Output.stage =
  match selected with
  | Stopped result -> Output.Stopped result.server_sent
  | Protected view server _ -> Output.Protected view server

let valid (serialize:Serialize.serializer) (select:selection) : prop =
  Frontend.valid serialize (fun client server -> erase (select client server))

let output (serialize:Serialize.serializer) (signing:option Signing.nonce)
  (selected:stage) (client_key server_key:TLS.Secrets.secret) : observation =
  match selected with
  | Stopped result -> result
  | Protected view server client ->
    observe client (Output.output serialize signing (Output.Protected view server) server_key) client_key server_key

let protected (serialize:Serialize.serializer) (signing:option Signing.nonce)
  (test:observation -> Tot bool) (view:Sample.public_view) (server:Controller.flight_plan)
  (client:client_plan) : Adversary.protected = {
  Adversary.hello=serialize view;
  Adversary.observe=(fun left right -> test (output serialize signing (Protected view server client) left right))
}

let driver (serialize:Serialize.serializer) (select:selection)
  (signing:option Signing.nonce) (test:observation -> Tot bool) : Adversary.driver =
  fun client server ->
    match select (DH.decode client) (DH.decode server) with
    | Stopped result -> Adversary.Stopped (test result)
    | Protected view server client -> Adversary.Protected (protected serialize signing test view server client)

let real_output (p:P.primitives) (x:X.functions) (serialize:Serialize.serializer)
  (signing:option Signing.nonce) (selected:stage) (client server:C.x25519_private) : observation =
  match selected with
  | Stopped result -> result
  | Protected view _ _ ->
    let shared = DH.shared x (DH.encode client) (DH.encode (x.public server)) in
    let keys = Material.no_psk p shared (serialize view) [] in
    output serialize signing selected keys.client_handshake keys.server_handshake

val compatible (parse:Check.transcript{Transcript.agrees 16762 parse}) (exchange:X.functions)
  (serialize:Serialize.serializer) (select:selection{valid serialize select})
  (signing:option Signing.nonce) (test:observation -> Tot bool)
  : Lemma (Adversary.pair_compatible parse exchange (driver serialize select signing test))

val correspondence (p:P.primitives) (exchange:X.functions)
  (serialize:Serialize.serializer) (select:selection)
  (signing:option Signing.nonce) (test:observation -> Tot bool)
  (client server:C.x25519_private)
  : Lemma (
      Adversary.public_result p exchange (driver serialize select signing test) (client,server) ==
      test (real_output p exchange serialize signing
        (select (exchange.public client) (exchange.public server)) client server))
