module Atlas.KeySchedule.PairedHandshakePreparation

module Pair = Atlas.KeySchedule.PairedHandshakeFrontend
module Server = Atlas.KeySchedule.HandshakePublicOutput
module Frontend = Atlas.KeySchedule.PublicHandshakeFrontend
module Prefix = Atlas.KeySchedule.ClientHelloSendReplay
module Public = Atlas.KeySchedule.ClientPublicPrefix
module HelloOnly = Atlas.KeySchedule.ClientHelloOnlyReplay
module Stop = Atlas.KeySchedule.ClientServerHelloStopReplay
module Initial = Atlas.KeySchedule.ClientInitialReplay
module Metadata = Atlas.KeySchedule.ClientHelloSampling
module Auxiliary = Atlas.KeySchedule.ClientStartupAuxiliary
module Serialize = Atlas.KeySchedule.HelloSerializer
module Signing = Atlas.KeySchedule.Signing
module Wire = Atlas.KeySchedule.ClientServerHelloWire
module Read = Atlas.KeySchedule.ReadReplay
module E = Atlas.KeySchedule.Encoding
module History = Common.TCP.History
module R = TLS13.Record.Spec
module C = TLS13.Crypto.Spec

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let lift (plan:Pair.client_plan) (prefix:Prefix.result) (selected:Server.stage) : Pair.stage =
  match selected with
  | Server.Stopped sent -> HelloOnly.stopped_stage plan sent prefix
  | Server.Protected view server -> Pair.ProtectedPrefix view server plan prefix

let erasure (plan:Pair.client_plan) (prefix:Prefix.result) (selected:Server.stage)
  : Lemma (Pair.erase (lift plan prefix selected) == selected)
  =
  match selected with
  | Server.Stopped _ -> (match prefix with | Prefix.Stopped _ _ | Prefix.Sent _ _ -> ())
  | Server.Protected _ _ -> ()

let select (p256:Metadata.p256_public_function) (config:Initial.config)
  (serialize:Serialize.client_serializer) (fuel:nat) (connected:bool)
  (plans:C.x25519_public -> C.x25519_public -> Tot Pair.client_plan)
  (value:Auxiliary.sample) (server:Frontend.selection) : Pair.selection =
  fun client peer ->
    let plan = plans client peer in
    lift plan (Public.observe p256 config serialize fuel connected plan.write plan.write_index value client)
      (server client peer)

let valid (p256:Metadata.p256_public_function) (config:Initial.config)
  (client_serialize:Serialize.client_serializer) (fuel:nat) (connected:bool)
  (plans:C.x25519_public -> C.x25519_public -> Tot Pair.client_plan) (value:Auxiliary.sample)
  (serialize:Serialize.serializer) (server:Frontend.selection{Frontend.valid serialize server})
  : Lemma (Pair.valid serialize (select p256 config client_serialize fuel connected plans value server))
  =
  FStar.Classical.forall_intro (fun client -> FStar.Classical.forall_intro (fun peer ->
    let plan = plans client peer in
    erasure plan (Public.observe p256 config client_serialize fuel connected plan.write plan.write_index value client)
      (server client peer)))

let correspondence (plan:Pair.client_plan) (prefix:Prefix.result) (selected:Server.stage)
  (serialize:Serialize.serializer) (signing:option Signing.nonce)
  (hello:TLS13.Wire.Generated.ServerHello.serverHello{Wire.profile hello}) (state:R.direction_state)
  (client server:TLS.Secrets.secret)
  : Lemma
      (requires (match selected with
        | Server.Stopped sent ->
          Read.realizes plan.more /\ Stop.causal sent (plan.reader sent) /\
          plan.packet == E.from_bytes (Wire.packet hello) /\
          History.bytes_exact_prefix (E.to_bytes sent) (Wire.packet hello)
        | Server.Protected _ _ -> True))
      (ensures Pair.output serialize signing (lift plan prefix selected) client server ==
        Pair.observe_prefix plan (Server.output serialize signing selected server) prefix client server)
  =
  match selected with
  | Server.Stopped sent -> HelloOnly.stopped_stage_actual plan sent prefix hello state client server
  | Server.Protected _ _ -> ()
