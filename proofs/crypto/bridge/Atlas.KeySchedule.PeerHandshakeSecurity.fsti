module Atlas.KeySchedule.PeerHandshakeSecurity

open FStar.Real

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module KEX = TLS13.KEX
module Public = Atlas.KeySchedule.PeerPublicClientHello
module Startup = Atlas.KeySchedule.PeerStartup
module Physical = Atlas.KeySchedule.PeerHandshakeDistribution
module Output = Atlas.KeySchedule.HandshakeOutputDistribution
module Mixture = Atlas.KeySchedule.PublicHandshakeMixture
module Client = Atlas.KeySchedule.ClientHelloSampling
module ClientTransport = Atlas.KeySchedule.ClientHelloTransport
module ServerTransport = Atlas.KeySchedule.ServerHelloTransport
module Serialize = Atlas.KeySchedule.HelloSerializer
module Server = Atlas.KeySchedule.ServerHelloPostHello
module Flight = Atlas.KeySchedule.ServerFlight
module Signing = Atlas.KeySchedule.Signing
module Write = Atlas.KeySchedule.WriteReplay
module Primitives = Atlas.KeySchedule.Primitives
module Transcript = Atlas.KeySchedule.Transcript
module X = Atlas.KeySchedule.X25519
module P = TLS.Crypto
module Check = TLS.Check
module Random = Atlas.KeySchedule.RandomTrace
module Program = Atlas.KeySchedule.EntropyProgram
module D = SSProve.Distribution
module G = SSProve.Game

let observer (p256:Client.p256_public_function) (reference:Public.execution)
  (client_packet:Serialize.client_serializer) (serialize:Serialize.serializer)
  (packet:ServerTransport.serializer) (net:ClientTransport.network)
  (family:ServerTransport.families) (write:Write.writer) (index:nat)
  (test:option TLS.Types.bytes -> Tot bool) : Mixture.observer =
  Output.observer p256 reference.client_config serialize (Startup.reached reference)
    (ClientTransport.receive client_packet TLS13.Types.Ecdsa_secp256r1_sha256
      reference.client_fuel reference.server_fuel (Some? reference.server_last) net)
    (ServerTransport.select packet family (if reference.server_fuel >= 3 then reference.server_fuel-3 else 0) write index)
    packet write index test

val security (p:P.primitives{Primitives.agrees 16762 p})
  (parse:Check.transcript{Transcript.agrees 16762 parse}) (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function{Client.realizes_p256 p256})
  (identity secret:B.bytes) (reference:Public.execution{not KEX.client_offers_hybrid})
  (client_packet:Serialize.client_serializer{Serialize.client_agrees reference.client_config client_packet})
  (serialize:Serialize.serializer{Serialize.agrees reference.client_config serialize})
  (packet:ServerTransport.serializer{forall view. ServerTransport.realizes packet view})
  (config:CS.server_config) (chain:Flight.chain)
  (signer:Signing.functions{Signing.realizes identity secret signer})
  (f:Server.families chain signer)
  (family:ServerTransport.families{forall alg. family alg == f alg})
  (net:ClientTransport.network) (write:Write.writer) (index:nat)
  (actual:Program.code Public.execution) (rng:Random.source) (policy:Random.failure_policy)
  (limit:nat{32 <= limit}) (on_win:bool) (test:option TLS.Types.bytes -> Tot bool)
  (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early output_cost:real)
  : Lemma
      (requires reference.server_config.config_server == Some config /\
        config.server_certificate_chain == chain /\ config.server_credential_identity == identity /\
        C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        Physical.admissible identity secret reference net write index actual /\ Random.per_call rng policy /\
        Mixture.assumptions p parse x limit
          (observer p256 reference client_packet serialize packet net family write index test)
          on_win preprocess entry sodh xtr xpd hash endpoint_hash early output_cost)
      (ensures
        G.gap_le
          (D.probability (D.map Physical.physical (Program.run actual rng reference.history)) test)
          (D.probability
            (Mixture.ideal p parse x limit
              (observer p256 reference client_packet serialize packet net family write index test)
              on_win policy reference.history) (fun b -> b))
          (Mixture.cost limit preprocess entry sodh xtr xpd hash endpoint_hash early output_cost) /\
        D.mass (Program.run actual rng reference.history) == 1.0R)
