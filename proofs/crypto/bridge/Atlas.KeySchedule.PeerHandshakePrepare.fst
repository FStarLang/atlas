module Atlas.KeySchedule.PeerHandshakePrepare

#set-options "--z3rlimit_factor 4"

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CH = TLS13.Impl.Client.HandshakeTrace
module HT = TLS13.Impl.Server.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module KEX = TLS13.KEX
module Public = Atlas.KeySchedule.PeerPublicClientHello
module Initial = Atlas.KeySchedule.PeerClientHelloTransport
module Startup = Atlas.KeySchedule.ClientStartupSampling
module PeerStartup = Atlas.KeySchedule.PeerStartup
module Client = Atlas.KeySchedule.ClientHelloSampling
module Refresh = Atlas.KeySchedule.ServerHelloSampling
module PeerRefresh = Atlas.KeySchedule.PeerRefresh
module ClientTransport = Atlas.KeySchedule.ClientHelloTransport
module ServerTransport = Atlas.KeySchedule.ServerHelloTransport
module PeerServer = Atlas.KeySchedule.PeerServerHelloTransport
module Sampled = Atlas.KeySchedule.PeerSampledHellos
module Serialize = Atlas.KeySchedule.HelloSerializer
module Sample = Atlas.KeySchedule.HelloSampling
module Controller = Atlas.KeySchedule.HandshakeController
module Handshake = Atlas.KeySchedule.HandshakeSampling
module Install = Atlas.KeySchedule.ServerKeyInstallation
module Server = Atlas.KeySchedule.ServerHelloPostHello
module Write = Atlas.KeySchedule.WriteReplay
module Primitives = Atlas.KeySchedule.Primitives
module X = Atlas.KeySchedule.X25519
module P = TLS.Crypto
module E = Atlas.KeySchedule.Encoding
module LP = FStar.List.Tot.Properties
module RT = TLS13.Crypto.RandomTrace

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let write_policy (r:Public.execution) (write:Write.writer) (index:nat) : prop =
  match r.server_steps with
  | _::_::_::first::_ -> ServerTransport.policy write index first
  | _ -> True

[@@"opaque_to_smt"]
let flight_receipt (r:Public.execution) (family:ServerTransport.families)
  (write:Write.writer) (index:nat) (input:option Handshake.flight_input) : GTot prop =
  if r.server_fuel >= 3 then
  (match r.server_steps with
   | _::_::_::first::_ ->
     Install.pending first.after /\
     (match first.HT.action with
      | HT.Flight status _ _ ->
        (status == BH.ServerFlightOk \/ status == BH.ServerFlightTransportFailed) /\
        input ==
          (if status = BH.ServerFlightOk then
            Some {Handshake.family=family (CS.negotiated_aead_alg first.after.cs_model.model_handshake);
              Handshake.fuel=r.server_fuel-3; Handshake.write=write; Handshake.index=index+1;
              Handshake.initial=E.from_bytes first.after.cs_wire_log.raw_sent;
              Handshake.hello=E.from_bytes first.after.cs_model.model_handshake.hs_transcript;
              Handshake.traffic=E.encode (Server.traffic first.after)}
           else None)
      | _ -> False)
   | _ -> False)
  else False

[@@"opaque_to_smt"]
let prepared (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function) (r:Public.execution{not KEX.client_offers_hybrid})
  (serialize:Serialize.serializer) (packet:ServerTransport.serializer)
  (family:ServerTransport.families) (write:Write.writer) (index:nat)
  (initial:Initial.initial_outcome) (refresh:option Refresh.outcome) : GTot prop =
  match refresh with
  | None -> True
  | Some hello ->
    (match initial.startup with
     | None -> False
     | Some startup ->
       let fuel = if r.server_fuel >= 3 then r.server_fuel-3 else 0 in
       let input = Controller.prepare p x p256 serialize r.client_config
         (ServerTransport.select packet family fuel write index) startup hello in
       if Some? hello.decision then input == None
       else flight_receipt r family write index input /\
         (match r.server_steps with
          | _::_::_::first::_ ->
            (exists view. Sample.project x p256 r.client_config startup hello == Some view /\
              (ServerTransport.run packet view write index).sent ==
                E.from_bytes (HT.step_sent B.empty first.HT.action))
          | _ -> False))

let actual (p:P.primitives{Primitives.agrees 16762 p}) (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function{Client.realizes_p256 p256})
  (identity secret:B.bytes) (r:Public.execution{not KEX.client_offers_hybrid})
  (client_packet:Serialize.client_serializer{Serialize.client_agrees r.client_config client_packet})
  (serialize:Serialize.serializer{Serialize.agrees r.client_config serialize})
  (packet:ServerTransport.serializer{forall view. ServerTransport.realizes packet view})
  (config:CS.server_config)
  (scheme:TLS13.Types.signature_scheme{
    scheme == C.credential_signature_scheme config.server_credential_identity})
  (net:ClientTransport.network) (family:ServerTransport.families) (write:Write.writer) (index:nat)
  : Ghost (Initial.initial_outcome & option Refresh.outcome)
      (requires Public.valid identity secret r /\ Public.causal r /\
        r.server_config.config_server == Some config /\ Initial.policy net r /\ write_policy r write index)
      (ensures (fun (initial,refresh) ->
        Public.receipt identity secret r initial.kind /\
        Some? initial.startup == PeerStartup.reached r /\
        (match initial.startup with
         | None -> initial.kind == Public.NoClientHello /\ r.final_history == r.history
         | Some startup -> PeerStartup.receipt r startup) /\
        PeerRefresh.receipt r
          (PeerRefresh.decision x p256 r client_packet scheme net initial.startup) refresh /\
        prepared p x p256 r serialize packet family write index initial refresh))
  =
  let initial,refresh = PeerRefresh.actual x p256 identity secret r client_packet config scheme net in
  match refresh with
   | None ->
     assert (prepared p x p256 r serialize packet family write index initial refresh)
       by (FStar.Tactics.norm [delta_only [`%prepared]; iota; zeta]; FStar.Tactics.smt ());
     initial,refresh
   | Some hello ->
     assert (Some? initial.startup);
     let startup = Some?.v initial.startup in
     assert (initial.startup == Some startup);
     if Some? hello.decision then (
       let fuel = if r.server_fuel >= 3 then r.server_fuel-3 else 0 in
       assert (Controller.prepare p x p256 serialize r.client_config
         (ServerTransport.select packet family fuel write index) startup hello == None);
       assert (prepared p x p256 r serialize packet family write index initial refresh)
         by (FStar.Tactics.norm [delta_only [`%prepared]; iota; zeta]; FStar.Tactics.smt ());
       initial,refresh
     )
     else (
       match initial.kind with
       | Public.NoClientHello | Public.EarlyServer _ | Public.ReceiveStopped _ _ -> false_elim ()
       | Public.ClientHelloAccepted draws ->
         let selected = PeerStartup.selected identity secret r draws initial.kind in
         (match r.client_steps with
          | first::_ ->
            LP.append_injective r.history r.history startup.draws selected.draws
          | [] -> false_elim ());
         assert (startup.draws == draws);
         (match r.client_steps, r.server_steps with
          | client_start::client_started::send::client_sent::client_tail,
            server_start::probe::receive::first::server_tail ->
            assert (r.server_fuel >= 3);
            assert (HT.step_draws first.HT.action == [(hello.draw <: RT.event)]);
            (match first.HT.action with
             | HT.Flight status material output ->
               assert (hello.draw.value == Some material);
               Sampled.produced x identity secret r draws
                 client_start client_started send (client_sent::client_tail)
                 server_start probe receive first server_tail status material output;
               let view = PeerServer.actual p x p256 identity secret r serialize packet family write index
                 draws startup hello client_start client_started send client_sent client_tail
                 server_start probe receive first server_tail status material output in
               assert (flight_receipt r family write index
                 (Controller.prepare p x p256 serialize r.client_config
                   (ServerTransport.select packet family (r.server_fuel-3) write index) startup hello))
                 by (FStar.Tactics.norm [delta_only [`%flight_receipt]; iota; zeta]; FStar.Tactics.smt ());
               assert (prepared p x p256 r serialize packet family write index initial refresh)
                 by (FStar.Tactics.norm [delta_only [`%prepared]; iota; zeta]; FStar.Tactics.smt ());
               initial,refresh
             | _ -> false_elim ())
          | _, _ -> false_elim ())
     )
