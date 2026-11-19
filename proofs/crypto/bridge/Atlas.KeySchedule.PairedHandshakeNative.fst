module Atlas.KeySchedule.PairedHandshakeNative

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CH = TLS13.Impl.Client.HandshakeTrace
module HT = TLS13.Impl.Server.HandshakeTrace
module DS = TLS13.Impl.Client.Driver.State
module RT = TLS13.Crypto.RandomTrace
module Public = Atlas.KeySchedule.PeerPublicClientHello
module Initial = Atlas.KeySchedule.PeerClientHelloTransport
module Startup = Atlas.KeySchedule.PeerStartup
module Refresh = Atlas.KeySchedule.ServerHelloSampling
module Observation = Atlas.KeySchedule.PeerHandshakeObservation
module Native = Atlas.KeySchedule.PeerHandshakeProgram
module Handshake = Atlas.KeySchedule.HandshakeSampling
module Canonical = Atlas.KeySchedule.HandshakeProgram
module Paired = Atlas.KeySchedule.PairedHandshakeProgram
module Plans = Atlas.KeySchedule.PairedHandshakePlans
module Pair = Atlas.KeySchedule.PairedHandshakeFrontend
module Client = Atlas.KeySchedule.ClientStartupHandshake
module Entry = Atlas.KeySchedule.ClientConnectReplay
module Send = Atlas.KeySchedule.ClientHelloSendReplay
module Metadata = Atlas.KeySchedule.ClientHelloSampling
module Controller = Atlas.KeySchedule.HandshakeController
module Sample = Atlas.KeySchedule.HelloSampling
module Transport = Atlas.KeySchedule.ServerHelloTransport
module Serialize = Atlas.KeySchedule.HelloSerializer
module Stop = Atlas.KeySchedule.ClientServerHelloStopReplay
module Read = Atlas.KeySchedule.ReadReplay
module Wire = Atlas.KeySchedule.ClientServerHelloWire
module Signing = Atlas.KeySchedule.Signing
module Write = Atlas.KeySchedule.WriteReplay
module History = Common.TCP.History
module X = Atlas.KeySchedule.X25519
module P = TLS.Crypto
module E = Atlas.KeySchedule.Encoding
module ID = FStar.IndefiniteDescription
module L = FStar.List.Tot
module Seq = FStar.Seq
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module CL = TLS13.ConnectionLog
module Receiving = Atlas.KeySchedule.ClientStartupReceiving
module Flight = Atlas.KeySchedule.ClientFlight
module PeerFlight = Atlas.KeySchedule.ClientFlightPeer
module PeerHello = Atlas.KeySchedule.PeerServerHello
module PeerTransport = Atlas.KeySchedule.PeerServerHelloTransport
module PeerClient = Atlas.KeySchedule.PeerClientHello
module Server = Atlas.KeySchedule.ServerHelloPostHello
module Production = Atlas.KeySchedule.ServerHelloProduction
module ReceiveHello = Atlas.KeySchedule.ServerClientHello
module Stream = Atlas.KeySchedule.ClientFlightStream
module ClientHello = Atlas.KeySchedule.ClientServerHelloPrefix
module Derive = Atlas.KeySchedule.ClientDerivationPrefix
module Material = Atlas.KeySchedule.Derivations
module Primitives = Atlas.KeySchedule.Primitives
module Journal = Atlas.KeySchedule.ClientReceiveJournal
module Completion = Atlas.KeySchedule.ClientFinished
module Output = Atlas.KeySchedule.ClientFinishedOutput
module Run = Atlas.KeySchedule.ClientReceiveController
module Transcript = Atlas.KeySchedule.ClientHelloTranscript
module W = TLS13.Wire.Spec
module M = TLS13.Messages

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let matches (r:Public.execution) (result:option Pair.observation) : prop =
  match result with
  | None -> False
  | Some output ->
    E.to_bytes output.server_sent == HT.sent B.empty r.server_steps /\
    E.to_bytes output.client_sent == CH.sent B.empty r.client_steps /\
    E.to_bytes output.client_received == CH.received B.empty r.client_steps /\
    output.client_status == (match r.client_last with | None -> r.client_status | Some inner -> inner) /\
    (output.client_status <> DS.DriverWorkflowOk ==> output.client_status == r.client_status)

let provenance (control:Handshake.controller) (r:Public.execution)
  (initial:Initial.initial_outcome) (refresh:option Refresh.outcome) (result:Handshake.outcome)
  : Lemma
      (requires Observation.receipt control r initial refresh result /\ control.start == Startup.reached r)
      (ensures Paired.client_sample result == initial.startup /\
        Client.recorded r.history (Paired.client_sample result) r.client_steps /\
        (None? (Paired.client_sample result) <==> None? r.client_last \/ r.client_fuel == 0) /\
        Canonical.receipt control result)
  =
  Native.receipt control r initial refresh result;
  reveal_opaque (`%Observation.receipt) Observation.receipt;
  let sample = ID.indefinite_description_ghost (option Signing.nonce)
    (fun sample -> result == Observation.observed control initial.startup refresh sample) in
  match initial.startup,refresh with
  | None,_ -> ()
  | Some start,None -> ()
  | Some start,Some hello ->
    if Some? hello.Refresh.decision then ()
    else match control.flight start hello with | None -> () | Some _ -> ()

private let unselected (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function) (config:Atlas.KeySchedule.ClientInitialReplay.config)
  (serialize:Serialize.serializer) (next:Controller.selection)
  (start:Atlas.KeySchedule.ClientStartupSampling.outcome) (hello:Refresh.outcome)
  (selected:Sample.public_view)
  : Lemma
      (requires Sample.project x p256 config start hello == Some selected /\
        Controller.prepare p x p256 serialize config next start hello == None)
      (ensures next selected == None)
  =
  assert (start.successful /\ Metadata.metadata_ready config /\ None? hello.decision);
  let material = Refresh.successful_material hello in
  let client,key = Metadata.sampled_start x p256 config start.draws in
  assert (selected == (Sample.public_inputs client key material,key,Sample.server_share x material));
  match next selected with | None -> () | Some _ -> ()

private let empty_prefix (hello:TLS13.Wire.Generated.ServerHello.serverHello{Wire.profile hello})
  : Lemma (History.bytes_exact_prefix (E.to_bytes []) (Wire.packet hello) /\
      B.length (E.to_bytes []) < B.length (Wire.packet hello))
  =
  Atlas.KeySchedule.CleartextWire.framing (TLS13.Messages.ServerHello hello);
  Seq.lemma_eq_intro (E.to_bytes []) (Seq.slice (Wire.packet hello) 0 0)

let stopped_prefix (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function) (config:Atlas.KeySchedule.ClientInitialReplay.config)
  (serialize:Serialize.serializer) (start:bool) (receive:Metadata.receive)
  (fallback:Sample.public_view) (packet:Transport.serializer{forall selected. Transport.realizes packet selected})
  (family:Transport.families) (fuel:nat) (write:Write.writer) (index:nat)
  (result:Handshake.outcome) (sent:TLS.Types.bytes)
  : Lemma
      (requires Canonical.receipt
          (Controller.controller p x p256 serialize config start receive
            (Transport.select packet family fuel write index)) result /\
        not (Handshake.ServerFlight? result) /\
        Observation.sent x p256 config packet write index result == Some sent)
      (ensures (
        let selected = Paired.view x p256 config fallback result in
        let hello = Transport.message selected in
        History.bytes_exact_prefix (E.to_bytes sent) (Wire.packet hello) /\
        B.length (E.to_bytes sent) < B.length (Wire.packet hello)))
  =
  let control = Controller.controller p x p256 serialize config start receive
    (Transport.select packet family fuel write index) in
  let selected = Paired.view x p256 config fallback result in
  let input,_,peer = selected in
  Atlas.KeySchedule.ServerHello.constructed input.server_random peer input.client.random input.suite;
  Atlas.KeySchedule.ServerHello.length input.server_random peer input.client.random input.suite;
  empty_prefix (Transport.message selected);
  match result with
  | Handshake.NotStarted | Handshake.ClientStopped _ -> ()
  | Handshake.ServerFlight _ _ _ -> false_elim ()
  | Handshake.ServerStopped startup hello ->
    if Some? hello.decision then ()
    else (
      let ready,sample = ID.indefinite_description_ghost (bool & option Signing.nonce)
        (fun choice ->
          let ready,sample = choice in
          control.receive startup == Some ready /\ hello == Refresh.observed ready hello.draw.value /\
          result == Handshake.observed_after_hello control startup hello sample) in
      assert (control.flight startup hello == None);
      match Sample.project x p256 config startup hello with
      | None -> false_elim ()
      | Some actual ->
        unselected p x p256 config serialize (Transport.select packet family fuel write index) startup hello actual;
        E.bytes_inverse (Wire.packet (Transport.message actual));
        E.bytes_inverse (Seq.slice (E.to_bytes (packet actual)) 0 (write index [] (packet actual)))
    )

[@@"opaque_to_smt"]
let client_policy (plan:Pair.client_plan) (sent:TLS.Types.bytes)
  (prefix:Send.result) (steps:list CH.step) : GTot prop =
  Send.policy plan.write plan.write_index (snd (L.splitAt 2 steps)) /\
  Stop.initial_policy plan sent steps /\
  (match prefix with
   | Send.Stopped _ _ -> True
   | Send.Sent written remaining ->
     let next = Pair.after_client_hello plan written remaining in
     let reception = Stop.reception next sent in
     (4 <= remaining /\ reception.outcome == Run.Proceed ==>
       (let rest = snd (L.splitAt 8 (snd (L.splitAt 4 steps))) in
        Journal.policy (plan.reader sent) reception.next.read_index reception.next.received rest /\
        Completion.network_room rest /\
        Output.completion_policy plan.write (plan.write_index+1) (snd (Completion.receiving_split rest)))))

private let prepend_empty (bytes:B.bytes) : Lemma (B.append B.empty bytes == bytes) =
  Seq.lemma_eq_intro (B.append B.empty bytes) bytes;
  Seq.lemma_eq_elim (B.append B.empty bytes) bytes

private let encoded_empty () : Lemma (E.from_bytes B.empty == []) =
  match E.from_bytes B.empty with | [] -> () | _::_ -> false_elim ()

private let material_matches (p:P.primitives) (x:X.functions)
  (config:Atlas.KeySchedule.ClientInitialReplay.config) (serialize:Serialize.serializer)
  (sample:Atlas.KeySchedule.ClientStartupSampling.outcome{sample.successful})
  (peer:C.x25519_private) (selected:Sample.public_view) (transcript:TLS.Types.bytes)
  : Lemma
      (requires serialize selected == transcript /\ (let _,_,key = selected in key == x.public peer))
      (ensures Paired.material p x config serialize sample selected ==
        Receiving.keys p x sample peer transcript)
  = reveal_opaque (`%Receiving.keys) Receiving.keys

#push-options "--fuel 1 --ifuel 0"
let protected (p:P.primitives{Primitives.agrees 16762 p}) (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function{Metadata.realizes_p256 p256})
  (identity secret:B.bytes) (r:Public.execution{not TLS13.KEX.client_offers_hybrid})
  (client_serialize:Serialize.client_serializer{Serialize.client_agrees r.client_config client_serialize})
  (serialize:Serialize.serializer{Serialize.agrees r.client_config serialize})
  (fallback:Sample.public_view) (base:Sample.public_view -> Tot Pair.client_plan)
  (packet:Transport.serializer{forall selected. Transport.realizes packet selected})
  (config:CS.server_config) (template:Flight.server_flight)
  (signer:Signing.functions{Signing.realizes identity secret signer})
  (f:Server.families template.certificate_chain signer)
  (family:Transport.families{forall alg. family alg == f alg}) (write:Write.writer) (index:nat)
  (startup:Atlas.KeySchedule.ClientStartupSampling.outcome{startup.successful})
  (refresh:Refresh.outcome{None? refresh.decision}) (output:Atlas.KeySchedule.ServerFlightSampling.outcome)
  : Lemma
      (requires Public.valid identity secret r /\ Public.causal r /\
        Public.receipt identity secret r (Public.ClientHelloAccepted startup.draws) /\
        Client.recorded r.history (Some startup) r.client_steps /\
        r.server_config.config_server == Some config /\ config.server_certificate_chain == template.certificate_chain /\
        C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        C.credential_signature_scheme template.certificate_chain == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        B.length template.certificate_chain <= 16384 /\
        Observation.write_policy r write index /\
        E.to_bytes output.output.sent == HT.sent B.empty r.server_steps /\
        (match r.server_steps with
         | _::_::_::first::_ ->
           (match first.HT.action with
            | HT.Flight BH.ServerFlightOk material _ -> refresh.draw.value == Some material
            | _ -> False)
         | _ -> False) /\
        (let selected = Paired.view x p256 r.client_config fallback (Handshake.ServerFlight startup refresh output) in
         let plan = Plans.with_hello (base selected) packet selected in
         Receiving.realizes r.client_config (Receiving.algorithm (Transport.message selected)) plan /\
         plan.suites == Some r.client_config.config_cipher_suites /\
         client_policy plan output.output.sent
           (Entry.observe x p256 r.client_config client_serialize r.client_fuel plan.write plan.write_index
             (Some? r.client_last) (Some startup)) r.client_steps))
      (ensures matches r (Paired.observe p x p256 r.client_config client_serialize serialize r.client_fuel
        (Some? r.client_last) fallback base packet write index (Handshake.ServerFlight startup refresh output)))
  =
  match r.client_steps,r.server_steps with
  | client_start::client_started::send::drained::client_tail, server_start::probe::receive::first::server_tail ->
    (match first.HT.action with
     | HT.Flight BH.ServerFlightOk material written ->
       assert (r.server_fuel >= 3);
       PeerClient.accepted r.client_config r.server_config identity secret startup.draws send receive 20000;
       let selected = PeerTransport.actual p x p256 identity secret r serialize packet family write index startup.draws
         startup refresh client_start client_started send drained client_tail server_start probe receive first server_tail
         BH.ServerFlightOk material written in
       let plan = Plans.with_hello (base selected) packet selected in
       let hello = Transport.message selected in
       let peer = CL.raw_slice material 32 64 in
       Plans.profile (base selected) packet selected;
       Production.actual identity secret first;
       Production.state first.before first.after material BH.ServerFlightOk;
       let shared,sample = PeerHello.from_client_hello x template identity secret signer config f write index
         r.client_config r.server_config startup.draws send receive first material written r.server_after server_tail
         (ReceiveHello.received receive) (r.server_fuel-2) (Some?.v r.server_last)
         r.client_after send.final_history r.final_history B.empty client_tail (r.client_fuel-2)
         (Some?.v r.client_last) 20000 in
       let boundary = {template with Flight.hello=first.after.cs_model.model_handshake.hs_transcript} in
       let flight = PeerFlight.sampled_flight boundary signer 4096 sample (Server.traffic first.after) in
       reveal_opaque (`%client_policy) client_policy;
       let sampled = Entry.actual x p256 r.client_config client_serialize r.client_after r.history r.final_history
         r.client_fuel r.client_steps r.client_status r.client_last plan.write plan.write_index in
       Client.unique r.history sampled (Some startup) r.client_steps;
       let prefix = Entry.observe x p256 r.client_config client_serialize r.client_fuel
         plan.write plan.write_index (Some? r.client_last) (Some startup) in
       Atlas.KeySchedule.ClientInstallationPrefix.split_pair 0 client_start client_started (send::drained::client_tail);
       assert (L.splitAt 0 (send::drained::client_tail) == ([],send::drained::client_tail))
         by (FStar.Tactics.trefl ());
       assert (Send.startup_tail (Some startup) r.client_steps == send::drained::client_tail);
       let continuation ()
         : Lemma (Client.continuation p x r.client_config peer hello flight plan output.output.sent
             (Some startup) prefix r.client_steps) =
        match prefix with
        | Send.Stopped _ _ ->
          assert (Client.continuation p x r.client_config peer hello flight plan output.output.sent
            (Some startup) prefix r.client_steps)
            by (FStar.Tactics.norm [delta_only [`%Client.continuation]; iota; zeta]; FStar.Tactics.smt ())
        | Send.Sent sent remaining ->
          let start = Receiving.entry r.client_config startup sent remaining send drained client_tail r.client_after
            (Send.startup_history r.history (Some startup)) r.final_history (Some?.v r.client_last) flight in
          let _,own,_ = Metadata.seeds startup.draws in
          assert (x.shared own (x.public peer) == Some shared);
          let actual_shared = Receiving.keys_match p x startup peer (E.from_bytes flight.hello) in
          assert (actual_shared == shared);
          let keys = Receiving.keys p x startup peer (E.from_bytes flight.hello) in
          encoded_empty ();
          Material.decoded_correspondence 16762 p shared flight.hello B.empty keys;
          assert (Receiving.secret keys.server_handshake == Derive.server_traffic shared flight.hello);
          assert (Receiving.algorithm hello ==
            CS.negotiated_aead_alg (ClientHello.entry hello send.after).cs_model.model_handshake);
          let wire = B.append (Wire.packet hello)
            (Stream.wire_prefix flight (Receiving.algorithm hello) (Receiving.secret keys.server_handshake) 4) in
          prepend_empty wire;
          E.bytes_inverse send.after.cs_model.model_handshake.hs_transcript;
          E.bytes_inverse (W.serialize_handshake (M.ServerHello hello));
          assert (flight.hello == B.append (E.to_bytes (Transcript.payload sent))
            (W.serialize_handshake (M.ServerHello hello)));
          assert (Client.continuation p x r.client_config peer hello flight plan output.output.sent
            (Some startup) prefix r.client_steps)
            by (FStar.Tactics.norm [delta_only [`%Client.continuation; `%client_policy]; iota; zeta]; FStar.Tactics.smt ()) in
       continuation ();
       Client.actual p x p256 r.client_config client_serialize plan peer output.output.sent hello flight r.client_after
         r.history r.final_history r.client_fuel r.client_steps r.client_status r.client_last (Some startup);
       let observed = Client.observe p x p256 r.client_config client_serialize r.client_fuel
         (Some? r.client_last) plan peer output.output.sent (Some startup) in
       assert (observed.server_sent == output.output.sent);
       assert (matches r (Some observed))
         by (FStar.Tactics.norm [delta_only [`%matches]; iota; zeta]; FStar.Tactics.smt ());
       let correspondence ()
         : Lemma (Paired.observe p x p256 r.client_config client_serialize serialize r.client_fuel
             (Some? r.client_last) fallback base packet write index (Handshake.ServerFlight startup refresh output) ==
               Some observed) =
        match prefix with
        | Send.Stopped _ _ ->
          assert (Paired.observe p x p256 r.client_config client_serialize serialize r.client_fuel
            (Some? r.client_last) fallback base packet write index (Handshake.ServerFlight startup refresh output) ==
              Some observed)
            by (FStar.Tactics.norm [delta_only [`%Paired.observe; `%Client.observe]; iota; zeta]; FStar.Tactics.smt ())
        | Send.Sent sent _ ->
          E.bytes_inverse flight.hello;
          E.bytes_inverse (W.serialize_handshake (M.ServerHello hello));
          material_matches p x r.client_config serialize startup peer selected (E.from_bytes flight.hello);
          assert (Paired.observe p x p256 r.client_config client_serialize serialize r.client_fuel
            (Some? r.client_last) fallback base packet write index (Handshake.ServerFlight startup refresh output) ==
              Some observed)
            by (FStar.Tactics.norm [delta_only [`%Paired.observe; `%Client.observe]; iota; zeta]; FStar.Tactics.smt ()) in
       correspondence ()
     | _ -> false_elim ())
  | _,_ -> false_elim ()
#pop-options

let stopped (p:P.primitives) (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function{Metadata.realizes_p256 p256})
  (identity secret:B.bytes) (r:Public.execution{not TLS13.KEX.client_offers_hybrid})
  (client_serialize:Serialize.client_serializer{Serialize.client_agrees r.client_config client_serialize})
  (serialize:Serialize.serializer) (fallback:Sample.public_view)
  (base:Sample.public_view -> Tot Pair.client_plan)
  (packet:Transport.serializer{forall selected. Transport.realizes packet selected})
  (receive:Metadata.receive) (family:Transport.families) (fuel:nat) (write:Write.writer) (index:nat)
  (initial:Initial.initial_outcome) (refresh:option Refresh.outcome) (result:Handshake.outcome)
  : Lemma
      (requires Public.valid identity secret r /\ Public.causal r /\
        Observation.receipt
          (Controller.controller p x p256 serialize r.client_config (Startup.reached r) receive
            (Transport.select packet family fuel write index)) r initial refresh result /\
        not (Handshake.ServerFlight? result) /\
        Observation.sent x p256 r.client_config packet write index result ==
          Some (E.from_bytes (HT.sent B.empty r.server_steps)) /\
        (let selected = Paired.view x p256 r.client_config fallback result in
         let plan = Plans.with_hello (base selected) packet selected in
         let sent = E.from_bytes (HT.sent B.empty r.server_steps) in
         Read.realizes plan.more /\ Stop.causal sent (plan.reader sent) /\
         plan.suites == Some r.client_config.config_cipher_suites /\
         Send.policy plan.write plan.write_index (snd (L.splitAt 2 r.client_steps)) /\
         Stop.initial_policy plan sent r.client_steps))
      (ensures matches r (Paired.observe p x p256 r.client_config client_serialize serialize r.client_fuel
        (Some? r.client_last) fallback base packet write index result))
  =
  let control = Controller.controller p x p256 serialize r.client_config (Startup.reached r) receive
    (Transport.select packet family fuel write index) in
  provenance control r initial refresh result;
  let selected = Paired.view x p256 r.client_config fallback result in
  let plan = Plans.with_hello (base selected) packet selected in
  let sent = E.from_bytes (HT.sent B.empty r.server_steps) in
  E.bytes_inverse (HT.sent B.empty r.server_steps);
  Plans.profile (base selected) packet selected;
  stopped_prefix p x p256 r.client_config serialize (Startup.reached r) receive fallback packet
    family fuel write index result sent;
  let sampled = Stop.initial_actual x p256 r.client_config client_serialize plan sent
    (Transport.message selected) (TLS.Secrets.zeros 256) (TLS.Secrets.zeros 256)
    r.client_after r.history r.final_history r.client_fuel r.client_steps r.client_status r.client_last in
  Client.unique r.history sampled (Paired.client_sample result) r.client_steps;
  let prefix = Entry.observe x p256 r.client_config client_serialize r.client_fuel
    plan.write plan.write_index (Some? r.client_last) sampled in
  let output = Pair.observe_prefix plan sent prefix (TLS.Secrets.zeros 256) (TLS.Secrets.zeros 256) in
  assert (output.server_sent == sent);
  assert (matches r (Some output))
    by (FStar.Tactics.norm [delta_only [`%matches]; iota; zeta]; FStar.Tactics.smt ());
  assert (Paired.observe p x p256 r.client_config client_serialize serialize r.client_fuel
    (Some? r.client_last) fallback base packet write index result == Some output)
    by (FStar.Tactics.norm [delta_only [`%Paired.observe]; iota; zeta]; FStar.Tactics.smt ());
  match result with
  | Handshake.NotStarted | Handshake.ClientStopped _ | Handshake.ServerStopped _ _ -> ()
  | Handshake.ServerFlight _ _ _ -> false_elim ()

[@@"opaque_to_smt"]
let local_policy (x:X.functions) (p256:Metadata.p256_public_function)
  (r:Public.execution{not TLS13.KEX.client_offers_hybrid})
  (client_serialize:Serialize.client_serializer) (fallback:Sample.public_view)
  (base:Sample.public_view -> Tot Pair.client_plan) (packet:Transport.serializer)
  (result:Handshake.outcome) : GTot prop =
  let selected = Paired.view x p256 r.client_config fallback result in
  let plan = Plans.with_hello (base selected) packet selected in
  let sent = E.from_bytes (HT.sent B.empty r.server_steps) in
  Receiving.realizes r.client_config (Receiving.algorithm (Transport.message selected)) plan /\
  plan.suites == Some r.client_config.config_cipher_suites /\
  Stop.causal sent (plan.reader sent) /\
  client_policy plan sent
    (Entry.observe x p256 r.client_config client_serialize r.client_fuel plan.write plan.write_index
      (Some? r.client_last) (Paired.client_sample result)) r.client_steps

private let exact_entropy (identity secret:B.bytes) (control:Handshake.controller)
  (r:Public.execution) (initial:Initial.initial_outcome) (refresh:option Refresh.outcome) (result:Handshake.outcome)
  : Lemma
      (requires Public.valid identity secret r /\ Observation.receipt control r initial refresh result /\
        control.start == Startup.reached r)
      (ensures Native.whole_history r (Handshake.draws result))
  =
  provenance control r initial refresh result;
  Atlas.KeySchedule.ClientEntropyPrefix.completed r.client_config r.client_after r.history r.final_history
    r.client_steps r.client_fuel r.client_status r.client_last;
  reveal_opaque (`%Observation.receipt) Observation.receipt;
  match initial.startup with
  | None -> ()
  | Some startup ->
    (match r.client_steps with
     | first::_ -> FStar.List.Tot.Properties.append_assoc r.history startup.draws r.server_draws
     | [] -> false_elim ())

#push-options "--fuel 1 --ifuel 0"
let actual (p:P.primitives{Primitives.agrees 16762 p}) (x:X.functions{X.realizes x})
  (p256:Metadata.p256_public_function{Metadata.realizes_p256 p256})
  (identity secret:B.bytes) (r:Public.execution{not TLS13.KEX.client_offers_hybrid})
  (client_serialize:Serialize.client_serializer{Serialize.client_agrees r.client_config client_serialize})
  (serialize:Serialize.serializer{Serialize.agrees r.client_config serialize})
  (fallback:Sample.public_view) (base:Sample.public_view -> Tot Pair.client_plan)
  (packet:Transport.serializer{forall selected. Transport.realizes packet selected})
  (config:CS.server_config) (template:Flight.server_flight)
  (signer:Signing.functions{Signing.realizes identity secret signer})
  (f:Server.families template.certificate_chain signer)
  (family:Transport.families{forall alg. family alg == f alg})
  (net:Atlas.KeySchedule.ClientHelloTransport.network) (write:Write.writer) (index:nat)
  : Ghost Handshake.outcome
      (requires Public.valid identity secret r /\ Public.causal r /\
        r.server_config.config_server == Some config /\ config.server_certificate_chain == template.certificate_chain /\
        config.server_credential_identity == identity /\
        C.credential_signature_scheme identity == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        C.credential_signature_scheme template.certificate_chain == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        B.length template.certificate_chain <= 16384 /\
        Initial.policy net r /\ Observation.write_policy r write index)
      (ensures (fun result ->
        let receive = Atlas.KeySchedule.ClientHelloTransport.receive client_serialize TLS13.Types.Ecdsa_secp256r1_sha256
          r.client_fuel r.server_fuel (Some? r.server_last) net in
        let select = Transport.select packet family (if r.server_fuel >= 3 then r.server_fuel-3 else 0) write index in
        Native.whole_history r (Handshake.draws result) /\
        Client.recorded r.history (Paired.client_sample result) r.client_steps /\
        (None? (Paired.client_sample result) <==> None? r.client_last \/ r.client_fuel == 0) /\
        Atlas.KeySchedule.EntropyProgram.executes
          (Paired.program p x p256 r.client_config client_serialize serialize r.client_fuel (Some? r.client_last)
            receive fallback base packet select write index)
          (Handshake.draws result)
          (Paired.observe p x p256 r.client_config client_serialize serialize r.client_fuel
            (Some? r.client_last) fallback base packet write index result) /\
        (local_policy x p256 r client_serialize fallback base packet result ==>
          matches r (Paired.observe p x p256 r.client_config client_serialize serialize r.client_fuel
            (Some? r.client_last) fallback base packet write index result))))
  =
  let initial,refresh,result = Observation.actual p x p256 identity secret r client_serialize serialize packet
    config template.certificate_chain signer f family net write index in
  let receive = Atlas.KeySchedule.ClientHelloTransport.receive client_serialize TLS13.Types.Ecdsa_secp256r1_sha256
    r.client_fuel r.server_fuel (Some? r.server_last) net in
  let fuel = if r.server_fuel >= 3 then r.server_fuel-3 else 0 in
  let select = Transport.select packet family fuel write index in
  let control = Observation.controller p x p256 r client_serialize serialize packet
    TLS13.Types.Ecdsa_secp256r1_sha256 net family write index in
  provenance control r initial refresh result;
  exact_entropy identity secret control r initial refresh result;
  Paired.trace p x p256 r.client_config client_serialize serialize r.client_fuel (Some? r.client_last)
    receive fallback base packet select write index result;
  FStar.Classical.impl_intro (fun (policy:local_policy x p256 r client_serialize fallback base packet result) ->
    reveal_opaque (`%local_policy) local_policy;
    reveal_opaque (`%client_policy) client_policy;
    match result with
    | Handshake.NotStarted | Handshake.ClientStopped _ | Handshake.ServerStopped _ _ ->
      stopped p x p256 identity secret r client_serialize serialize fallback base packet receive family fuel write index
        initial refresh result
    | Handshake.ServerFlight startup hello output ->
      reveal_opaque (`%Observation.receipt) Observation.receipt;
      E.bytes_roundtrip output.output.sent;
      protected p x p256 identity secret r client_serialize serialize fallback base packet config template signer f family
        write index startup hello output);
  result
#pop-options
