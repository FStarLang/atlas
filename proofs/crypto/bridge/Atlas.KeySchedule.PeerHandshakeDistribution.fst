module Atlas.KeySchedule.PeerHandshakeDistribution

open FStar.Real

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Server.HandshakeTrace
module RT = TLS13.Crypto.RandomTrace
module KEX = TLS13.KEX
module Public = Atlas.KeySchedule.PeerPublicClientHello
module Startup = Atlas.KeySchedule.PeerStartup
module Initial = Atlas.KeySchedule.PeerClientHelloTransport
module Observation = Atlas.KeySchedule.PeerHandshakeObservation
module Peer = Atlas.KeySchedule.PeerHandshakeProgram
module Transport = Atlas.KeySchedule.PeerTransport
module Causal = Atlas.KeySchedule.PeerTransportInitial
module Interleaved = Atlas.KeySchedule.PeerEntropyInterleaving
module Client = Atlas.KeySchedule.ClientHelloSampling
module ClientTransport = Atlas.KeySchedule.ClientHelloTransport
module ServerTransport = Atlas.KeySchedule.ServerHelloTransport
module Serialize = Atlas.KeySchedule.HelloSerializer
module Server = Atlas.KeySchedule.ServerHelloPostHello
module Flight = Atlas.KeySchedule.ServerFlight
module Signing = Atlas.KeySchedule.Signing
module Write = Atlas.KeySchedule.WriteReplay
module Primitives = Atlas.KeySchedule.Primitives
module X = Atlas.KeySchedule.X25519
module P = TLS.Crypto
module E = Atlas.KeySchedule.Encoding
module Random = Atlas.KeySchedule.RandomTrace
module Handshake = Atlas.KeySchedule.HandshakeSampling
module Program = Atlas.KeySchedule.EntropyProgram
module Canonical = Atlas.KeySchedule.HandshakeProgram
module Law = Atlas.KeySchedule.HandshakeProgramLaw
module Factor = Atlas.KeySchedule.HandshakeSeedFactor
module D = SSProve.Distribution

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let same_public (reference r:Public.execution) : prop =
  r.client_config == reference.client_config /\ r.server_config == reference.server_config /\
  r.client_fuel == reference.client_fuel /\ r.server_fuel == reference.server_fuel /\
  Startup.reached r == Startup.reached reference /\
  Some? r.server_last == Some? reference.server_last /\ r.history == reference.history

let admissible (identity secret:B.bytes) (reference:Public.execution)
  (net:ClientTransport.network) (write:Write.writer) (index:nat)
  (actual:Program.code Public.execution) : GTot prop =
  Program.sequential actual /\
  (forall events r. Program.executes actual events r ==>
    same_public reference r /\ Public.valid identity secret r /\ Public.causal r /\
    Initial.policy net r /\ Observation.write_policy r write index /\ Peer.recorded r events)

let interleaved_journal (r:Public.execution) (events:RT.trace) (turns:list Transport.turn) : GTot prop =
  r.client_steps == Transport.client_steps turns /\ r.server_steps == Transport.server_steps turns /\
  Transport.admissible B.empty B.empty B.empty B.empty turns /\ events == Interleaved.draws turns

let interleaved_admissible (identity secret:B.bytes) (reference:Public.execution)
  (net:ClientTransport.network) (write:Write.writer) (index:nat)
  (actual:Program.code Public.execution) : GTot prop =
  Program.sequential actual /\
  (forall events r. Program.executes actual events r ==>
    same_public reference r /\ Public.valid identity secret r /\
    Initial.policy net r /\ Observation.write_policy r write index /\
    (exists turns. interleaved_journal r events turns))

let from_interleavings (identity secret:B.bytes) (reference:Public.execution)
  (net:ClientTransport.network) (write:Write.writer) (index:nat)
  (actual:Program.code Public.execution)
  : Lemma
      (requires interleaved_admissible identity secret reference net write index actual)
      (ensures admissible identity secret reference net write index actual)
  =
  let one (events:RT.trace) (r:Public.execution)
    : Lemma (Program.executes actual events r ==>
        same_public reference r /\ Public.valid identity secret r /\ Public.causal r /\
        Initial.policy net r /\ Observation.write_policy r write index /\ Peer.recorded r events) =
    FStar.Classical.impl_intro (fun _ ->
      let turns = FStar.IndefiniteDescription.indefinite_description_ghost (list Transport.turn)
        (interleaved_journal r events) in
      Causal.causal identity secret r turns;
      Interleaved.actual identity secret r turns) in
  FStar.Classical.forall_intro (fun events -> FStar.Classical.forall_intro (one events))

let physical (r:Public.execution) : option TLS.Types.bytes =
  Some (E.from_bytes (HT.sent B.empty r.server_steps))

let equivalent (p:P.primitives{Primitives.agrees 16762 p}) (x:X.functions{X.realizes x})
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
  : Lemma
      (requires reference.server_config.config_server == Some config /\
        config.server_certificate_chain == chain /\ config.server_credential_identity == identity /\
        C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        admissible identity secret reference net write index actual /\ Random.per_call rng policy)
      (ensures (
        let control = Observation.controller p x p256 reference client_packet serialize packet
          TLS13.Types.Ecdsa_secp256r1_sha256 net family write index in
        D.equivalent (D.map physical (Program.run actual rng reference.history))
          (D.map (Observation.sent x p256 reference.client_config packet write index)
            (Factor.model policy reference.history control)) /\
        D.mass (Program.run actual rng reference.history) == 1.0R))
  =
  let control = Observation.controller p x p256 reference client_packet serialize packet
    TLS13.Types.Ecdsa_secp256r1_sha256 net family write index in
  let one (events:RT.trace) (r:Public.execution)
    : Lemma (Program.executes actual events r ==>
        exists result. Program.executes (Canonical.run control) events result /\
          physical r == Observation.sent x p256 reference.client_config packet write index result) =
    FStar.Classical.impl_intro (fun _ ->
      let initial,refresh,result = Observation.actual p x p256 identity secret r client_packet serialize packet
        config chain signer f family net write index in
      assert (control == Observation.controller p x p256 r client_packet serialize packet
        TLS13.Types.Ecdsa_secp256r1_sha256 net family write index);
      assert (control.start == Startup.reached r);
      Peer.recorded_trace control r initial refresh result events;
      FStar.Classical.exists_intro
        (fun result -> Program.executes (Canonical.run control) events result /\
          physical r == Observation.sent x p256 reference.client_config packet write index result)
        result) in
  FStar.Classical.forall_intro (fun events -> FStar.Classical.forall_intro (one events));
  Canonical.sequential control;
  Factor.equivalent rng policy reference.history control;
  let law (test:option TLS.Types.bytes -> Tot real)
    : Lemma (
        D.expect (D.map physical (Program.run actual rng reference.history)) test ==
        D.expect (D.map (Observation.sent x p256 reference.client_config packet write index)
          (Factor.model policy reference.history control)) test) =
    Program.transfer_observations actual (Canonical.run control) physical
      (Observation.sent x p256 reference.client_config packet write index) rng reference.history test;
    Law.expectation rng reference.history control
      (fun result -> test (Observation.sent x p256 reference.client_config packet write index result));
    D.expect_map (Program.run actual rng reference.history) physical test;
    D.expect_map (Factor.model policy reference.history control)
      (Observation.sent x p256 reference.client_config packet write index) test in
  FStar.Classical.forall_intro law;
  Factor.normalized policy reference.history control;
  D.expect_map (Program.run actual rng reference.history) physical (fun _ -> 1.0R);
  D.expect_map (Factor.model policy reference.history control)
    (Observation.sent x p256 reference.client_config packet write index) (fun _ -> 1.0R)
