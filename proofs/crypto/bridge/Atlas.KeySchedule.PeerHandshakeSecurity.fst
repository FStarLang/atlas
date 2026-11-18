module Atlas.KeySchedule.PeerHandshakeSecurity

open FStar.Real

module Physical = Atlas.KeySchedule.PeerHandshakeDistribution
module Observation = Atlas.KeySchedule.PeerHandshakeObservation
module Output = Atlas.KeySchedule.HandshakeOutputDistribution
module Mixture = Atlas.KeySchedule.PublicHandshakeMixture
module Startup = Atlas.KeySchedule.PeerStartup
module ClientTransport = Atlas.KeySchedule.ClientHelloTransport
module ServerTransport = Atlas.KeySchedule.ServerHelloTransport
module Factor = Atlas.KeySchedule.HandshakeSeedFactor
module D = SSProve.Distribution

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let security p parse x p256 identity secret reference client_packet serialize packet config chain signer f family
  net write index actual rng policy limit on_win test preprocess entry sodh xtr xpd hash endpoint_hash early output_cost =
  let receive = ClientTransport.receive client_packet TLS13.Types.Ecdsa_secp256r1_sha256
    reference.client_fuel reference.server_fuel (Some? reference.server_last) net in
  let select = ServerTransport.select packet family
    (if reference.server_fuel >= 3 then reference.server_fuel-3 else 0) write index in
  let control = Observation.controller p x p256 reference client_packet serialize packet
    TLS13.Types.Ecdsa_secp256r1_sha256 net family write index in
  Physical.equivalent p x p256 identity secret reference client_packet serialize packet config chain signer f family
    net write index actual rng policy;
  Output.valid p256 reference.client_config serialize (Startup.reached reference) receive select packet write index test;
  Output.equivalent p x p256 reference.client_config serialize (Startup.reached reference) receive select
    packet write index test policy reference.history;
  D.expect_map (Factor.model policy reference.history control)
    (Observation.sent x p256 reference.client_config packet write index) (D.indicator test);
  D.expect_map (Factor.model policy reference.history control)
    (Output.event x p256 reference.client_config packet write index test) (D.indicator (fun b -> b));
  D.expect_ext (Factor.model policy reference.history control)
    (fun result -> D.indicator test (Observation.sent x p256 reference.client_config packet write index result))
    (fun result -> D.indicator (fun b -> b) (Output.event x p256 reference.client_config packet write index test result));
  Mixture.security p parse x limit
    (observer p256 reference client_packet serialize packet net family write index test)
    on_win policy reference.history preprocess entry sodh xtr xpd hash endpoint_hash early output_cost
