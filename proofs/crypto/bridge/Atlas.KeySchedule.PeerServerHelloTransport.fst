module Atlas.KeySchedule.PeerServerHelloTransport

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CH = TLS13.Impl.Client.HandshakeTrace
module HT = TLS13.Impl.Server.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module CL = TLS13.ConnectionLog
module K = TLS13.Keys
module RT = TLS13.Crypto.RandomTrace
module KEX = TLS13.KEX
module Public = Atlas.KeySchedule.PeerPublicClientHello
module Pair = Atlas.KeySchedule.PeerClientHello
module Sampled = Atlas.KeySchedule.PeerSampledHellos
module Client = Atlas.KeySchedule.ClientHelloSampling
module Startup = Atlas.KeySchedule.ClientStartupSampling
module Refresh = Atlas.KeySchedule.ServerHelloSampling
module Sample = Atlas.KeySchedule.HelloSampling
module Serialize = Atlas.KeySchedule.HelloSerializer
module Transport = Atlas.KeySchedule.ServerHelloTransport
module Controller = Atlas.KeySchedule.HandshakeController
module Handshake = Atlas.KeySchedule.HandshakeSampling
module Server = Atlas.KeySchedule.ServerHelloPostHello
module Install = Atlas.KeySchedule.ServerKeyInstallation
module Production = Atlas.KeySchedule.ServerHelloProduction
module Primitives = Atlas.KeySchedule.Primitives
module E = Atlas.KeySchedule.Encoding
module X = Atlas.KeySchedule.X25519
module Write = Atlas.KeySchedule.WriteReplay
module P = TLS.Crypto
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let actual (p:P.primitives{Primitives.agrees 16762 p}) (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function{Client.realizes_p256 p256})
  (identity secret:B.bytes) (r:Public.execution{not KEX.client_offers_hybrid})
  (serialize:Serialize.serializer{Serialize.agrees r.client_config serialize})
  (packet:Transport.serializer{forall view. Transport.realizes packet view})
  (family:Transport.families) (write:Write.writer) (index:nat)
  (draws:RT.trace) (startup:Startup.outcome{startup.draws == draws})
  (refresh:Refresh.outcome{None? refresh.decision})
  (client_start client_started send client_sent:CH.step) (client_tail:list CH.step)
  (server_start probe receive first:HT.step) (server_tail:list HT.step)
  (status:BH.server_flight_result)
  (material:B.bytes_of_len 128) (output:BH.flight_output)
  : Ghost Sample.public_view
      (requires Public.valid identity secret r /\ Public.causal r /\ r.server_fuel >= 3 /\
        Public.receipt identity secret r (Public.ClientHelloAccepted draws) /\
        r.client_steps == client_start::client_started::send::client_sent::client_tail /\
        r.server_steps == server_start::probe::receive::first::server_tail /\
        first.action == HT.Flight status material output /\ refresh.draw.value == Some material /\
        Transport.policy write index first)
      (ensures (fun view ->
        Install.pending first.after /\
        Sample.project x p256 r.client_config startup refresh == Some view /\
        Serialize.realizes serialize view /\
        serialize view == E.from_bytes first.after.cs_model.model_handshake.hs_transcript /\
        Transport.message view == Production.message first.before material /\
        (let _,_,peer = view in peer == x.public (CL.raw_slice material 32 64)) /\
        (Transport.run packet view write index).sent == E.from_bytes (HT.step_sent B.empty first.action) /\
        ((Transport.run packet view write index).complete <==> status == BH.ServerFlightOk) /\
        Controller.prepare p x p256 serialize r.client_config
          (Transport.select packet family (r.server_fuel-3) write index) startup refresh ==
          (if status = BH.ServerFlightOk then
             Some {Handshake.family=family (CS.negotiated_aead_alg first.after.cs_model.model_handshake);
               Handshake.fuel=r.server_fuel-3; Handshake.write=write; Handshake.index=index+1;
               Handshake.initial=E.from_bytes first.after.cs_wire_log.raw_sent;
               Handshake.hello=E.from_bytes first.after.cs_model.model_handshake.hs_transcript;
               Handshake.traffic=E.encode (Server.traffic first.after)}
           else None)))
  =
  Sampled.produced x identity secret r draws
    client_start client_started send (client_sent::client_tail) server_start probe receive first server_tail
    status material output;
  let view = Sampled.accepted x p256 identity secret r draws
    client_start client_started send client_sent client_tail server_start probe receive first server_tail
    status material output in
  assert (refresh == Refresh.observed true (Some material));
  assert (Sample.project x p256 r.client_config startup refresh == Some view);
  Serialize.projected x p256 r.client_config startup refresh view;
  assert (Serialize.realizes serialize view);
  Pair.accepted r.client_config r.server_config identity secret draws send receive 20000;
  Production.actual identity secret first;
  Production.state first.before first.after material status;
  Transport.actual identity secret first packet view family (r.server_fuel-3) write index status material output;
  let next = Transport.select packet family (r.server_fuel-3) write index in
  if status = BH.ServerFlightOk then (
    let _,client,_ = view in
    let shared = ID.indefinite_description_ghost C.x25519_shared_secret
      (fun shared ->
        x.shared (CL.raw_slice material 32 64) client == Some shared /\
        first.after.cs_model.model_handshake.hs_keys.ks_handshake_secret ==
          Some (K.handshake_secret (K.early_secret B.empty) shared)) in
    let plan = {Controller.family=family (CS.negotiated_aead_alg first.after.cs_model.model_handshake);
      Controller.fuel=r.server_fuel-3; Controller.write=write; Controller.index=index+1;
      Controller.initial=E.from_bytes first.after.cs_wire_log.raw_sent} in
    Controller.actual p x p256 serialize r.client_config next startup refresh view material shared plan first.after
  ) else Controller.unselected p x p256 serialize r.client_config next startup refresh view;
  view
