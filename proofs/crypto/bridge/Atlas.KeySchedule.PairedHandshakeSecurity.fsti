module Atlas.KeySchedule.PairedHandshakeSecurity

open FStar.Real

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Server.HandshakeTrace
module RT = TLS13.Crypto.RandomTrace
module KEX = TLS13.KEX
module Public = Atlas.KeySchedule.PeerPublicClientHello
module Initial = Atlas.KeySchedule.PeerClientHelloTransport
module Peer = Atlas.KeySchedule.PeerHandshakeProgram
module Native = Atlas.KeySchedule.PairedHandshakeNative
module Observation = Atlas.KeySchedule.PeerHandshakeObservation
module Paired = Atlas.KeySchedule.PairedHandshakeProgram
module Plans = Atlas.KeySchedule.PairedHandshakePlans
module Pair = Atlas.KeySchedule.PairedHandshakeFrontend
module Client = Atlas.KeySchedule.ClientStartupHandshake
module Receiving = Atlas.KeySchedule.ClientStartupReceiving
module Entry = Atlas.KeySchedule.ClientConnectReplay
module Metadata = Atlas.KeySchedule.ClientHelloSampling
module Startup = Atlas.KeySchedule.ClientStartupSampling
module ClientTransport = Atlas.KeySchedule.ClientHelloTransport
module Transport = Atlas.KeySchedule.ServerHelloTransport
module Serialize = Atlas.KeySchedule.HelloSerializer
module Sample = Atlas.KeySchedule.HelloSampling
module Server = Atlas.KeySchedule.ServerHelloPostHello
module Flight = Atlas.KeySchedule.ClientFlight
module Signing = Atlas.KeySchedule.Signing
module Stop = Atlas.KeySchedule.ClientServerHelloStopReplay
module Write = Atlas.KeySchedule.WriteReplay
module Program = Atlas.KeySchedule.EntropyProgram
module Random = Atlas.KeySchedule.RandomTrace
module Mixture = Atlas.KeySchedule.PairedHandshakeMixture
module Cost = Atlas.KeySchedule.PublicHandshakeMixture
module Primitives = Atlas.KeySchedule.Primitives
module Transcript = Atlas.KeySchedule.Transcript
module X = Atlas.KeySchedule.X25519
module P = TLS.Crypto
module E = Atlas.KeySchedule.Encoding
module Check = TLS.Check
module D = SSProve.Distribution
module G = SSProve.Game

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10"

let receive (r:Public.execution) (serialize:Serialize.client_serializer) (net:ClientTransport.network) =
  ClientTransport.receive serialize TLS13.Types.Ecdsa_secp256r1_sha256
    r.client_fuel r.server_fuel (Some? r.server_last) net

let select (r:Public.execution) (packet:Transport.serializer) (family:Transport.families)
  (write:Write.writer) (index:nat) =
  Transport.select packet family (if r.server_fuel >= 3 then r.server_fuel-3 else 0) write index

let program (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function) (r:Public.execution{not KEX.client_offers_hybrid})
  (client_serialize:Serialize.client_serializer) (serialize:Serialize.serializer)
  (fallback:Sample.public_view) (base:Sample.public_view -> Tot Pair.client_plan)
  (packet:Transport.serializer) (family:Transport.families)
  (net:ClientTransport.network) (write:Write.writer) (index:nat) : Program.code (option Pair.observation) =
  Paired.program p x p256 r.client_config client_serialize serialize r.client_fuel (Some? r.client_last)
    (receive r client_serialize net) fallback base packet (select r packet family write index) write index

let observer (p256:Metadata.p256_public_function) (r:Public.execution{not KEX.client_offers_hybrid})
  (client_serialize:Serialize.client_serializer) (serialize:Serialize.serializer)
  (fallback:Sample.public_view) (base:Sample.public_view -> Tot Pair.client_plan)
  (packet:Transport.serializer) (family:Transport.families)
  (net:ClientTransport.network) (write:Write.writer) (index:nat) (test:Pair.observation -> Tot bool)
  : Mixture.observer =
  Plans.observer p256 r.client_config client_serialize serialize r.client_fuel (Some? r.client_last)
    (receive r client_serialize net) fallback base packet (select r packet family write index) write index test

let client_law (x:X.functions) (p256:Metadata.p256_public_function)
  (r:Public.execution{not KEX.client_offers_hybrid}) (serialize:Serialize.client_serializer)
  (base:Sample.public_view -> Tot Pair.client_plan) (packet:Transport.serializer) : GTot prop =
  forall (selected:Sample.public_view) (sample:option Startup.outcome).
    Client.recorded r.history sample r.client_steps /\
    (None? sample <==> None? r.client_last \/ r.client_fuel == 0) ==>
    (let plan = Plans.with_hello (base selected) packet selected in
     let sent = E.from_bytes (HT.sent B.empty r.server_steps) in
     Receiving.realizes r.client_config (Receiving.algorithm (Transport.message selected)) plan /\
     plan.suites == Some r.client_config.config_cipher_suites /\
     Stop.causal sent (plan.reader sent) /\
     Native.client_policy plan sent
       (Entry.observe x p256 r.client_config serialize r.client_fuel plan.write plan.write_index
         (Some? r.client_last) sample) r.client_steps)

let endpoint (identity secret:B.bytes) (r:Public.execution)
  (config:CS.server_config) (template:Flight.server_flight)
  (net:ClientTransport.network) (write:Write.writer) (index:nat) : GTot prop =
  Public.valid identity secret r /\ Public.causal r /\
  r.server_config.config_server == Some config /\ config.server_certificate_chain == template.certificate_chain /\
  config.server_credential_identity == identity /\
  C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
  C.credential_signature_scheme template.certificate_chain == TLS13.Types.Ecdsa_secp256r1_sha256 /\
  B.length template.certificate_chain <= 16384 /\
  Initial.policy net r /\ Observation.write_policy r write index

let same_public (reference r:Public.execution) : prop =
  r.client_config == reference.client_config /\ r.server_config == reference.server_config /\
  r.client_fuel == reference.client_fuel /\ r.server_fuel == reference.server_fuel /\
  Some? r.client_last == Some? reference.client_last /\ Some? r.server_last == Some? reference.server_last /\
  r.history == reference.history

let interpretation (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function) (identity secret:B.bytes)
  (reference:Public.execution{not KEX.client_offers_hybrid})
  (client_serialize:Serialize.client_serializer) (serialize:Serialize.serializer)
  (fallback:Sample.public_view) (base:Sample.public_view -> Tot Pair.client_plan)
  (packet:Transport.serializer) (config:CS.server_config) (template:Flight.server_flight)
  (family:Transport.families) (net:ClientTransport.network) (write:Write.writer) (index:nat) : GTot prop =
  forall (r:Public.execution{not KEX.client_offers_hybrid}) (events:RT.trace) (output:option Pair.observation).
    same_public reference r /\ endpoint identity secret r config template net write index /\
    client_law x p256 r client_serialize base packet /\ Peer.whole_history r events /\
    Program.executes (program p x p256 reference client_serialize serialize fallback base packet family net write index)
      events output ==>
    Native.matches r output

val replay (p:P.primitives{Primitives.agrees 16762 p}) (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function{Metadata.realizes_p256 p256})
  (identity secret:B.bytes) (r:Public.execution{not KEX.client_offers_hybrid})
  (client_serialize:Serialize.client_serializer{Serialize.client_agrees r.client_config client_serialize})
  (serialize:Serialize.serializer{Serialize.agrees r.client_config serialize})
  (fallback:Sample.public_view) (base:Sample.public_view -> Tot Pair.client_plan)
  (packet:Transport.serializer{forall selected. Transport.realizes packet selected})
  (config:CS.server_config) (template:Flight.server_flight)
  (signer:Signing.functions{Signing.realizes identity secret signer})
  (f:Server.families template.certificate_chain signer)
  (family:Transport.families{forall alg. family alg == f alg})
  (net:ClientTransport.network) (write:Write.writer) (index:nat) (events:RT.trace)
  : Ghost Pair.observation
      (requires endpoint identity secret r config template net write index /\
        client_law x p256 r client_serialize base packet /\ Peer.whole_history r events)
      (ensures (fun output ->
        Native.matches r (Some output) /\
        Program.executes (program p x p256 r client_serialize serialize fallback base packet family net write index)
          events (Some output)))

val interpret (p:P.primitives{Primitives.agrees 16762 p}) (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function{Metadata.realizes_p256 p256})
  (identity secret:B.bytes) (reference:Public.execution{not KEX.client_offers_hybrid})
  (client_serialize:Serialize.client_serializer{Serialize.client_agrees reference.client_config client_serialize})
  (serialize:Serialize.serializer{Serialize.agrees reference.client_config serialize})
  (fallback:Sample.public_view) (base:Sample.public_view -> Tot Pair.client_plan)
  (packet:Transport.serializer{forall selected. Transport.realizes packet selected})
  (config:CS.server_config) (template:Flight.server_flight)
  (signer:Signing.functions{Signing.realizes identity secret signer})
  (f:Server.families template.certificate_chain signer)
  (family:Transport.families{forall alg. family alg == f alg})
  (net:ClientTransport.network) (write:Write.writer) (index:nat)
  : Lemma (interpretation p x p256 identity secret reference client_serialize serialize fallback base packet
      config template family net write index)

val security (p:P.primitives{Primitives.agrees 16762 p})
  (parse:Check.transcript{Transcript.agrees 16762 parse}) (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function{Metadata.realizes_p256 p256})
  (identity secret:B.bytes) (r:Public.execution{not KEX.client_offers_hybrid})
  (client_serialize:Serialize.client_serializer{Serialize.client_agrees r.client_config client_serialize})
  (serialize:Serialize.serializer{Serialize.agrees r.client_config serialize})
  (fallback:Sample.public_view) (base:Sample.public_view -> Tot Pair.client_plan)
  (packet:Transport.serializer{forall selected. Transport.realizes packet selected})
  (config:CS.server_config) (template:Flight.server_flight)
  (signer:Signing.functions{Signing.realizes identity secret signer})
  (f:Server.families template.certificate_chain signer)
  (family:Transport.families{forall alg. family alg == f alg})
  (net:ClientTransport.network) (write:Write.writer) (index:nat) (events:RT.trace)
  (test:Pair.observation -> Tot bool) (rng:Random.source) (policy:Random.failure_policy)
  (limit:nat{32 <= limit}) (on_win:bool) (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early output_cost:real)
  : Ghost Pair.observation
      (requires endpoint identity secret r config template net write index /\
        client_law x p256 r client_serialize base packet /\ Peer.whole_history r events /\
        Random.per_call rng policy /\
        Mixture.assumptions p parse x limit
          (observer p256 r client_serialize serialize fallback base packet family net write index test)
          on_win preprocess entry sodh xtr xpd hash endpoint_hash early output_cost)
      (ensures (fun output ->
        let code = program p x p256 r client_serialize serialize fallback base packet family net write index in
        let selected = observer p256 r client_serialize serialize fallback base packet family net write index test in
        interpretation p x p256 identity secret r client_serialize serialize fallback base packet
          config template family net write index /\
        Native.matches r (Some output) /\ Program.executes code events (Some output) /\
        Program.sequential code /\ D.mass (Program.run code rng r.history) == 1.0R /\
        D.probability (Program.run code rng r.history) (fun result -> None? result) == 0.0R /\
        G.gap_le
          (D.probability (Program.run code rng r.history) (Paired.event test))
          (D.probability (Mixture.ideal p parse x limit selected on_win policy r.history) (fun b -> b))
          (Cost.cost limit preprocess entry sodh xtr xpd hash endpoint_hash early output_cost)))
