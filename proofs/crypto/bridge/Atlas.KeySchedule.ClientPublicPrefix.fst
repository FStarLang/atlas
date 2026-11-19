module Atlas.KeySchedule.ClientPublicPrefix

module C = TLS13.Crypto.Spec
module DS = TLS13.Impl.Client.Driver.State
module X = Atlas.KeySchedule.X25519
module Initial = Atlas.KeySchedule.ClientInitialReplay
module Entry = Atlas.KeySchedule.ClientConnectReplay
module Prefix = Atlas.KeySchedule.ClientHelloSendReplay
module Metadata = Atlas.KeySchedule.ClientHelloSampling
module Auxiliary = Atlas.KeySchedule.ClientStartupAuxiliary
module Inputs = Atlas.KeySchedule.HandshakePublicInputs
module Serialize = Atlas.KeySchedule.HelloSerializer
module Write = Atlas.KeySchedule.WriteReplay

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let packet (p256:Metadata.p256_public_function) (config:Initial.config)
  (serialize:Serialize.client_serializer) (value:Auxiliary.sample) (key:C.x25519_public)
  : TLS.Types.bytes =
  match Inputs.client p256 config value with
  | None -> []
  | Some input -> serialize input key

let observe (p256:Metadata.p256_public_function) (config:Initial.config)
  (serialize:Serialize.client_serializer) (fuel:nat) (connected:bool)
  (write:Write.writer) (index:nat) (value:Auxiliary.sample) (key:C.x25519_public)
  : Prefix.result =
  if not connected then Prefix.Stopped [] DS.DriverWorkflowStepFailed
  else if fuel = 0 then Prefix.Stopped [] DS.DriverWorkflowExhausted
  else if value.selected && Some? value.random && Some? value.auxiliary then
    Prefix.run (fuel-1) (Metadata.metadata_ready config) (packet p256 config serialize value key) write index
  else Prefix.Stopped [] DS.DriverWorkflowStepFailed

let correspondence (x:X.functions) (p256:Metadata.p256_public_function) (config:Initial.config)
  (serialize:Serialize.client_serializer) (fuel:nat) (connected:bool)
  (write:Write.writer) (index:nat) (value:Auxiliary.sample) (seed:C.x25519_private)
  : Lemma (
      observe p256 config serialize fuel connected write index value (x.public seed) ==
      Entry.observe x p256 config serialize fuel write index connected
        (if connected && fuel > 0 then Some (Auxiliary.observed seed value) else None))
  =
  Inputs.startup_success seed value;
  Inputs.client_matches x p256 config seed value;
  match Inputs.client p256 config value with
  | None -> ()
  | Some _ -> ()
