module Atlas.KeySchedule.PeerHandshakeObservation

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Server.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module KEX = TLS13.KEX
module Public = Atlas.KeySchedule.PeerPublicClientHello
module Pair = Atlas.KeySchedule.PeerClientHello
module InitialPrefix = Atlas.KeySchedule.PeerInitialPrefix
module Initial = Atlas.KeySchedule.PeerClientHelloTransport
module Startup = Atlas.KeySchedule.ClientStartupSampling
module PeerStartup = Atlas.KeySchedule.PeerStartup
module Client = Atlas.KeySchedule.ClientHelloSampling
module Refresh = Atlas.KeySchedule.ServerHelloSampling
module PeerRefresh = Atlas.KeySchedule.PeerRefresh
module Prepare = Atlas.KeySchedule.PeerHandshakePrepare
module ClientTransport = Atlas.KeySchedule.ClientHelloTransport
module ServerTransport = Atlas.KeySchedule.ServerHelloTransport
module Serialize = Atlas.KeySchedule.HelloSerializer
module Sample = Atlas.KeySchedule.HelloSampling
module Controller = Atlas.KeySchedule.HandshakeController
module Handshake = Atlas.KeySchedule.HandshakeSampling
module Prefix = Atlas.KeySchedule.ServerHelloPrefix
module Server = Atlas.KeySchedule.ServerHelloPostHello
module Receive = Atlas.KeySchedule.ServerClientHello
module Flight = Atlas.KeySchedule.ServerFlight
module Signing = Atlas.KeySchedule.Signing
module Write = Atlas.KeySchedule.WriteReplay
module Primitives = Atlas.KeySchedule.Primitives
module X = Atlas.KeySchedule.X25519
module P = TLS.Crypto
module E = Atlas.KeySchedule.Encoding
module RT = TLS13.Crypto.RandomTrace
module ID = FStar.IndefiniteDescription
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let controller (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function) (r:Public.execution{not KEX.client_offers_hybrid})
  (client_packet:Serialize.client_serializer) (serialize:Serialize.serializer)
  (packet:ServerTransport.serializer) (scheme:TLS13.Types.signature_scheme)
  (net:ClientTransport.network) (family:ServerTransport.families) (write:Write.writer) (index:nat)
  : Handshake.controller =
  let fuel = if r.server_fuel >= 3 then r.server_fuel-3 else 0 in
  Controller.controller p x p256 serialize r.client_config (PeerStartup.reached r)
    (ClientTransport.receive client_packet scheme r.client_fuel r.server_fuel (Some? r.server_last) net)
    (ServerTransport.select packet family fuel write index)

let observed (control:Handshake.controller) (startup:option Startup.outcome)
  (refresh:option Refresh.outcome) (sample:option Signing.nonce) : Handshake.outcome =
  match startup with
  | None -> Handshake.NotStarted
  | Some start ->
    (match refresh with
     | None -> Handshake.ClientStopped start
     | Some hello -> Handshake.observed_after_hello control start hello sample)

let startup_draws (startup:option Startup.outcome) : RT.trace =
  match startup with | None -> [] | Some start -> start.draws

private let empty_encoding () : Lemma (E.from_bytes B.empty == []) =
  match E.from_bytes B.empty with | [] -> () | _::_ -> ()

let sent (x:X.functions) (p256:Client.p256_public_function)
  (config:CS.connection_config{not KEX.client_offers_hybrid})
  (packet:ServerTransport.serializer) (write:Write.writer) (index:nat)
  (result:Handshake.outcome) : option TLS.Types.bytes =
  match result with
  | Handshake.NotStarted | Handshake.ClientStopped _ -> Some []
  | Handshake.ServerStopped start hello ->
    if Some? hello.decision then Some []
    else (match Sample.project x p256 config start hello with
      | None -> None
      | Some view -> Some (ServerTransport.run packet view write index).sent)
  | Handshake.ServerFlight _ _ flight -> Some flight.output.sent

private let no_refresh_output (identity secret:B.bytes) (r:Public.execution) (kind:Public.outcome)
  : Lemma
      (requires Public.valid identity secret r /\ Public.causal r /\ not KEX.client_offers_hybrid /\
        Public.receipt identity secret r kind /\ r.server_draws == [])
      (ensures HT.sent B.empty r.server_steps == B.empty)
  =
  match kind with
  | Public.NoClientHello | Public.EarlyServer _ -> ()
  | Public.ReceiveStopped _ _ ->
    (match r.server_steps with
     | first::probe::receive::tail ->
       InitialPrefix.server_silent_frame B.empty first (probe::receive::tail);
       InitialPrefix.server_silent_frame B.empty probe (receive::tail);
       InitialPrefix.stopped_receive_tail receive tail;
       InitialPrefix.server_network_frame B.empty receive tail
     | _ -> false_elim ())
  | Public.ClientHelloAccepted draws ->
    (match r.client_steps, r.server_steps with
     | _::_::send::_, _::_::receive::tail ->
       Pair.accepted r.client_config r.server_config identity secret draws send receive 20000;
       Prefix.extract identity secret receive.HT.after r.server_after tail
         (r.server_fuel-2) (Some?.v r.server_last);
       (match tail with | [] -> () | first::_ -> (match first.HT.action with
        | HT.Flight _ _ _ | HT.StoppedRefresh _ _ -> false_elim ()
        | _ -> false_elim ()))
     | _, _ -> false_elim ())

private let unrefreshed (control:Handshake.controller) (startup:option Startup.outcome)
  : Lemma (
      Handshake.draws (observed control startup None None) == startup_draws startup /\
      not (Handshake.ServerFlight? (observed control startup None None)))
  = match startup with | None -> () | Some _ -> ()

private let stopped_refresh_output (identity secret:B.bytes) (r:Public.execution)
  (kind:Public.outcome) (next:option bool) (hello:Refresh.outcome)
  : Lemma
      (requires Public.receipt identity secret r kind /\
        PeerRefresh.receipt r next (Some hello) /\ Some? hello.decision)
      (ensures HT.sent B.empty r.server_steps == B.empty)
  =
  match kind, r.server_steps with
  | Public.ClientHelloAccepted _, _::_::_::first::tail ->
    assert (tail == []);
    assert (HT.sent B.empty r.server_steps == HT.sent B.empty (first::tail));
    (match first.HT.action with
     | HT.StoppedRefresh _ _ -> ()
     | _ -> false_elim ())
  | _, _ -> false_elim ()

let write_policy (r:Public.execution) (write:Write.writer) (index:nat) : GTot prop =
  Prepare.write_policy r write index /\
  (if r.server_fuel >= 2 then
     match r.server_steps with
     | _::_::_::tail -> Server.write_policy (r.server_fuel-2) tail write index
     | _ -> True
   else True)

[@@"opaque_to_smt"]
let receipt (control:Handshake.controller) (r:Public.execution)
  (initial:Initial.initial_outcome) (refresh:option Refresh.outcome) (result:Handshake.outcome) : prop =
  Some? initial.startup == control.start /\
  (match initial.startup with
   | None -> refresh == None /\ r.final_history == r.history
   | Some start ->
     PeerStartup.receipt r start /\
     (match refresh with
      | None -> not start.successful \/ control.receive start == None
      | Some hello ->
        start.successful /\
        (exists ready. control.receive start == Some ready /\
          hello == Refresh.observed ready hello.draw.value))) /\
  (exists sample. result == observed control initial.startup refresh sample) /\
  Handshake.draws result == L.append (startup_draws initial.startup) r.server_draws /\
  (match result with
   | Handshake.ServerFlight _ _ flight ->
     E.to_bytes flight.output.sent == HT.sent B.empty r.server_steps
   | _ -> True)

let flight_receipt (identity secret:B.bytes) (r:Public.execution) (result:Handshake.outcome) : GTot prop =
  match result with
  | Handshake.ServerFlight start hello _ ->
    Public.receipt identity secret r (Public.ClientHelloAccepted start.draws) /\
    (match r.server_steps with
     | _::_::_::first::_ ->
       (match first.HT.action with
        | HT.Flight BH.ServerFlightOk material _ -> hello.draw.value == Some material
        | _ -> False)
     | _ -> False)
  | _ -> True

let actual (p:P.primitives{Primitives.agrees 16762 p}) (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function{Client.realizes_p256 p256})
  (identity secret:B.bytes) (r:Public.execution{not KEX.client_offers_hybrid})
  (client_packet:Serialize.client_serializer{Serialize.client_agrees r.client_config client_packet})
  (serialize:Serialize.serializer{Serialize.agrees r.client_config serialize})
  (packet:ServerTransport.serializer{forall view. ServerTransport.realizes packet view})
  (config:CS.server_config) (chain:Flight.chain)
  (signer:Signing.functions{Signing.realizes identity secret signer})
  (f:Server.families chain signer)
  (family:ServerTransport.families{forall alg. family alg == f alg})
  (net:ClientTransport.network) (write:Write.writer) (index:nat)
  : Ghost (Initial.initial_outcome & option Refresh.outcome & Handshake.outcome)
      (requires Public.valid identity secret r /\ Public.causal r /\
        r.server_config.config_server == Some config /\ config.server_certificate_chain == chain /\
        config.server_credential_identity == identity /\
        C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        Initial.policy net r /\ write_policy r write index)
      (ensures (fun (initial,refresh,result) ->
        Public.receipt identity secret r initial.kind /\
        Prepare.prepared p x p256 r serialize packet family write index initial refresh /\
        receipt (controller p x p256 r client_packet serialize packet
          TLS13.Types.Ecdsa_secp256r1_sha256 net family write index) r initial refresh result /\
        flight_receipt identity secret r result /\
        sent x p256 r.client_config packet write index result == Some (E.from_bytes (HT.sent B.empty r.server_steps))))
  =
  let scheme = TLS13.Types.Ecdsa_secp256r1_sha256 in
  let control = controller p x p256 r client_packet serialize packet scheme net family write index in
  let initial,refresh = Prepare.actual p x p256 identity secret r client_packet serialize packet
    config scheme net family write index in
  match refresh with
  | None ->
    let result = observed control initial.startup refresh None in
    unrefreshed control initial.startup;
    assert (r.server_draws == []);
    FStar.List.Tot.Properties.append_l_nil (startup_draws initial.startup);
    FStar.Classical.exists_intro
      (fun sample -> result == observed control initial.startup refresh sample) None;
    assert (receipt control r initial refresh result)
      by (FStar.Tactics.norm [delta_only [`%receipt]; iota; zeta]; FStar.Tactics.smt ());
    no_refresh_output identity secret r initial.kind;
    (match initial.startup with | None -> () | Some _ -> ());
    initial,refresh,result
  | Some hello ->
    assert (Some? initial.startup);
    let start = Some?.v initial.startup in
    let next = PeerRefresh.decision x p256 r client_packet scheme net initial.startup in
    assert (Some? next);
    assert (control.receive start == next);
    assert (start.successful);
    assert (hello == Refresh.observed (Some?.v next) hello.draw.value);
    if Some? hello.decision then (
      let result = Handshake.ServerStopped start hello in
      assert (r.server_draws == [(hello.draw <: RT.event)]);
      assert (receipt control r initial refresh result)
        by (FStar.Tactics.norm [delta_only [`%receipt; `%observed; `%startup_draws;
          `%Handshake.draws; `%Handshake.observed_after_hello]; iota; zeta]; FStar.Tactics.smt ());
      stopped_refresh_output identity secret r initial.kind next hello;
      assert (sent x p256 r.client_config packet write index result == Some [])
        by (FStar.Tactics.norm [delta_only [`%sent]; iota; zeta]; FStar.Tactics.smt ());
      empty_encoding ();
      initial,refresh,result
    ) else (
      reveal_opaque (`%Prepare.prepared) Prepare.prepared;
      assert (Prepare.flight_receipt r family write index (control.flight start hello));
      reveal_opaque (`%Prepare.flight_receipt) Prepare.flight_receipt;
      match initial.kind, r.client_steps, r.server_steps with
      | Public.ClientHelloAccepted draws, _::_::send::_, _::_::receive::first::tail ->
        Pair.accepted r.client_config r.server_config identity secret draws send receive 20000;
        Prefix.extract identity secret receive.HT.after r.server_after (first::tail)
          (r.server_fuel-2) (Some?.v r.server_last);
        (match first.HT.action with
         | HT.Flight status material _ ->
           assert (HT.step_draws first.action == [(hello.draw <: RT.event)]);
           assert (hello.draw.value == Some material);
           if status = BH.ServerFlightOk then (
             Server.actual chain identity secret signer config f write index receive.after r.server_after
               (first::tail) (Receive.received receive) (r.server_fuel-2) (Some?.v r.server_last);
             let sample = ID.indefinite_description_ghost (option Signing.nonce)
               (fun sample ->
                 let flight = Server.observed chain signer f (r.server_fuel-3) write (index+1) first.after sample in
                 E.to_bytes flight.output.sent == HT.sent B.empty r.server_steps /\
                 r.server_draws == hello.draw::flight.draws) in
             let flight = Server.observed chain signer f (r.server_fuel-3) write (index+1) first.after sample in
             let result = Handshake.ServerFlight start hello flight in
             let selected = PeerStartup.selected identity secret r draws initial.kind in
             (match r.client_steps with
              | client_first::_ ->
                FStar.List.Tot.Properties.append_injective r.history r.history start.draws selected.draws
              | [] -> false_elim ());
             assert (flight_receipt identity secret r result)
               by (FStar.Tactics.norm [delta_only [`%flight_receipt]; iota; zeta]; FStar.Tactics.smt ());
             assert (result == observed control initial.startup refresh sample);
             assert (r.server_draws == hello.draw::flight.draws);
             assert (Handshake.draws result == L.append start.draws (hello.draw::flight.draws));
             assert (receipt control r initial refresh result)
               by (FStar.Tactics.norm [delta_only [`%receipt; `%startup_draws; `%Handshake.draws];
                 iota; zeta]; FStar.Tactics.smt ());
             E.bytes_roundtrip flight.output.sent;
             initial,refresh,result
           ) else (
             let result = Handshake.ServerStopped start hello in
             assert (r.server_draws == [(hello.draw <: RT.event)]);
             assert (result == observed control initial.startup refresh None);
             assert (receipt control r initial refresh result)
               by (FStar.Tactics.norm [delta_only [`%receipt; `%startup_draws; `%Handshake.draws];
                 iota; zeta]; FStar.Tactics.smt ());
             assert (HT.sent B.empty r.server_steps == HT.step_sent B.empty first.action);
             initial,refresh,result
           )
         | _ -> false_elim ())
      | _, _, _ -> false_elim ()
    )
