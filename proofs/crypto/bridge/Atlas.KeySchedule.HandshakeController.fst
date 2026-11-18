module Atlas.KeySchedule.HandshakeController

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module K = TLS13.Keys
module KEX = TLS13.KEX
module Startup = Atlas.KeySchedule.ClientStartupSampling
module Refresh = Atlas.KeySchedule.ServerHelloSampling
module Client = Atlas.KeySchedule.ClientHelloSampling
module Sample = Atlas.KeySchedule.HelloSampling
module Hellos = Atlas.KeySchedule.Hellos
module Serialize = Atlas.KeySchedule.HelloSerializer
module Handshake = Atlas.KeySchedule.HandshakeSampling
module Flight = Atlas.KeySchedule.ServerFlightSampling
module Write = Atlas.KeySchedule.WriteReplay
module X = Atlas.KeySchedule.X25519
module E = Atlas.KeySchedule.Encoding
module Material = Atlas.KeySchedule.Derivations
module Primitives = Atlas.KeySchedule.Primitives
module Install = Atlas.KeySchedule.ServerKeyInstallation
module Server = Atlas.KeySchedule.ServerHelloPostHello
module PostHello = Atlas.KeySchedule.ServerPostHello
module Signing = Atlas.KeySchedule.Signing
module P = TLS.Crypto

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

noeq type flight_plan = {
  family: Flight.family;
  fuel: nat;
  write: Write.writer;
  index: nat;
  initial: TLS.Types.bytes
}

type selection = Sample.public_view -> option flight_plan
type serializer = Serialize.serializer

let input (p:P.primitives) (serialize:serializer) (view:Sample.public_view)
  (shared:C.x25519_shared_secret) (plan:flight_plan) : Handshake.flight_input =
  let hello = serialize view in
  {Handshake.family=plan.family; Handshake.fuel=plan.fuel; Handshake.write=plan.write;
   Handshake.index=plan.index; Handshake.initial=plan.initial; Handshake.hello=hello;
   Handshake.traffic=(Material.no_psk p (E.encode shared) hello []).server_handshake}

let prepare (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function) (serialize:serializer)
  (config:CS.connection_config{not KEX.client_offers_hybrid})
  (next:selection) (startup:Startup.outcome) (refresh:Refresh.outcome)
  : option Handshake.flight_input =
  if not startup.successful || not (Client.metadata_ready config) ||
      Some? refresh.decision then None
  else
    let material = Refresh.successful_material refresh in
    let client,key = Client.sampled_start x p256 config startup.draws in
    let view = Sample.public_inputs client key material, key, Sample.server_share x material in
    match next view with
    | None -> None
    | Some plan ->
      let _,own,_ = Client.seeds startup.draws in
      let server = CL.raw_slice material 32 64 in
      X.accepts x server own;
      let shared = Some?.v (x.shared server key) in
      Some (input p serialize view shared plan)

let controller (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function) (serialize:serializer)
  (config:CS.connection_config{not KEX.client_offers_hybrid})
  (start:bool) (receive:Client.receive) (flight:selection) : Handshake.controller = {
  Handshake.start=start;
  Handshake.receive=Client.receive_callback x p256 config receive;
  Handshake.flight=prepare p x p256 serialize config flight
}

let selected (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function) (serialize:serializer)
  (config:CS.connection_config{not KEX.client_offers_hybrid})
  (next:selection) (startup:Startup.outcome) (refresh:Refresh.outcome)
  (view:Sample.public_view) (material:B.bytes_of_len 128)
  (shared:C.x25519_shared_secret) (plan:flight_plan)
  : Lemma
      (requires Sample.project x p256 config startup refresh == Some view /\
        refresh.draw.value == Some material /\ next view == Some plan /\
        (let _,client,_ = view in x.shared (CL.raw_slice material 32 64) client == Some shared))
      (ensures prepare p x p256 serialize config next startup refresh ==
        Some (input p serialize view shared plan))
  =
  assert (startup.successful /\ Client.metadata_ready config /\ None? refresh.decision);
  let client,key = Client.sampled_start x p256 config startup.draws in
  assert (view == (Sample.public_inputs client key material, key, Sample.server_share x material))

let unselected (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function) (serialize:serializer)
  (config:CS.connection_config{not KEX.client_offers_hybrid})
  (next:selection) (startup:Startup.outcome) (refresh:Refresh.outcome)
  (view:Sample.public_view)
  : Lemma
      (requires Sample.project x p256 config startup refresh == Some view /\ next view == None)
      (ensures prepare p x p256 serialize config next startup refresh == None)
  =
  assert (startup.successful /\ Client.metadata_ready config /\ None? refresh.decision);
  let material = Refresh.successful_material refresh in
  let client,key = Client.sampled_start x p256 config startup.draws in
  assert (view == (Sample.public_inputs client key material, key, Sample.server_share x material))

private let encoded_empty () : Lemma (E.from_bytes B.empty == []) = ()

let traffic_matches (p:P.primitives{Primitives.agrees 16762 p})
  (serialize:serializer) (view:Sample.public_view{Serialize.realizes serialize view})
  (shared:C.x25519_shared_secret) (plan:flight_plan)
  (before:CS.connection_state{Install.pending before})
  : Lemma
      (requires
        (let hello,client,server = view in
         before.cs_model.model_handshake.hs_transcript == Hellos.raw hello client server) /\
        before.cs_model.model_handshake.hs_keys.ks_handshake_secret ==
          Some (K.handshake_secret (K.early_secret B.empty) shared))
      (ensures (input p serialize view shared plan).traffic == E.encode (Server.traffic before))
  =
  let hello,client,server = view in
  Hellos.bounded hello client server;
  Material.correspondence 16762 p shared (Hellos.raw hello client server) B.empty;
  encoded_empty ()

let actual (p:P.primitives{Primitives.agrees 16762 p}) (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function) (serialize:serializer)
  (config:CS.connection_config{not KEX.client_offers_hybrid})
  (next:selection) (startup:Startup.outcome) (refresh:Refresh.outcome)
  (view:Sample.public_view{Serialize.realizes serialize view}) (material:B.bytes_of_len 128)
  (shared:C.x25519_shared_secret) (plan:flight_plan)
  (before:CS.connection_state{Install.pending before})
  : Lemma
      (requires Sample.project x p256 config startup refresh == Some view /\
        refresh.draw.value == Some material /\ next view == Some plan /\
        (let hello,client,server = view in
         x.shared (CL.raw_slice material 32 64) client == Some shared /\
         before.cs_model.model_handshake.hs_transcript == Hellos.raw hello client server) /\
        before.cs_model.model_handshake.hs_keys.ks_handshake_secret ==
          Some (K.handshake_secret (K.early_secret B.empty) shared))
      (ensures prepare p x p256 serialize config next startup refresh ==
        Some {Handshake.family=plan.family; Handshake.fuel=plan.fuel; Handshake.write=plan.write;
          Handshake.index=plan.index; Handshake.initial=plan.initial;
          Handshake.hello=E.from_bytes before.cs_model.model_handshake.hs_transcript;
          Handshake.traffic=E.encode (Server.traffic before)})
  =
  selected p x p256 serialize config next startup refresh view material shared plan;
  traffic_matches p serialize view shared plan before

let observed (p:P.primitives{Primitives.agrees 16762 p}) (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function) (serialize:serializer)
  (config:CS.connection_config{not KEX.client_offers_hybrid})
  (start:bool) (receive:Client.receive) (next:selection)
  (startup:Startup.outcome) (refresh:Refresh.outcome)
  (view:Sample.public_view{Serialize.realizes serialize view}) (material:B.bytes_of_len 128)
  (shared:C.x25519_shared_secret) (plan:flight_plan)
  (before:CS.connection_state{Install.pending before}) (sample:option Signing.nonce)
  : Lemma
      (requires Sample.project x p256 config startup refresh == Some view /\
        refresh.draw.value == Some material /\ next view == Some plan /\
        (let hello,client,server = view in
         x.shared (CL.raw_slice material 32 64) client == Some shared /\
         before.cs_model.model_handshake.hs_transcript == Hellos.raw hello client server) /\
        before.cs_model.model_handshake.hs_keys.ks_handshake_secret ==
          Some (K.handshake_secret (K.early_secret B.empty) shared))
      (ensures Handshake.observed_after_hello
        (controller p x p256 serialize config start receive next) startup refresh sample ==
        Handshake.ServerFlight startup refresh
          (PostHello.observed_application plan.family plan.fuel plan.write plan.index plan.initial
            (E.from_bytes before.cs_model.model_handshake.hs_transcript)
            (E.encode (Server.traffic before)) sample))
  =
  actual p x p256 serialize config next startup refresh view material shared plan before;
  assert (None? refresh.decision);
  assert (Handshake.observed_after_hello
    (controller p x p256 serialize config start receive next) startup refresh sample ==
    Handshake.ServerFlight startup refresh
      (PostHello.observed_application plan.family plan.fuel plan.write plan.index plan.initial
        (E.from_bytes before.cs_model.model_handshake.hs_transcript)
        (E.encode (Server.traffic before)) sample))
    by (FStar.Tactics.norm [delta_only [`%Handshake.observed_after_hello; `%controller]; iota; zeta];
      FStar.Tactics.smt ())
