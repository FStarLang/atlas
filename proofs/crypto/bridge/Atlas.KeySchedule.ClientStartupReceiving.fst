module Atlas.KeySchedule.ClientStartupReceiving

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Client.HandshakeTrace
module RT = TLS13.Crypto.RandomTrace
module DS = TLS13.Impl.Client.Driver.State
module Initial = Atlas.KeySchedule.ClientInitialReplay
module Send = Atlas.KeySchedule.ClientHelloSendReplay
module Sampling = Atlas.KeySchedule.ClientStartupSampling
module Metadata = Atlas.KeySchedule.ClientHelloSampling
module Startup = Atlas.KeySchedule.ClientStartup
module Replay = Atlas.KeySchedule.ClientHandshakeReplay
module Transcript = Atlas.KeySchedule.ClientHelloTranscript
module Round = Atlas.KeySchedule.ClientReceiveRound
module Authentication = Atlas.KeySchedule.ClientFlightAuthentication
module Flight = Atlas.KeySchedule.ClientFlight
module E = Atlas.KeySchedule.Encoding
module Seq = FStar.Seq
module C = TLS13.Crypto.Spec
module CM = TLS13.Impl.ConnectionState.Model
module Pending = Atlas.KeySchedule.ClientServerHelloPrefix
module Wire = Atlas.KeySchedule.ClientServerHelloWire
module Derive = Atlas.KeySchedule.ClientDerivationPrefix
module Install = Atlas.KeySchedule.ClientInstallationPrefix
module Material = Atlas.KeySchedule.Derivations
module Primitives = Atlas.KeySchedule.Primitives
module P = TLS.Crypto
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module KEX = TLS13.KEX
module Pair = Atlas.KeySchedule.PairedHandshakeFrontend
module Read = Atlas.KeySchedule.ReadReplay
module Certificate = Atlas.KeySchedule.ClientCertificate
module Signature = Atlas.KeySchedule.ClientSignature
module Receive = Atlas.KeySchedule.ClientReceive
module Auth = Atlas.KeySchedule.ClientAuthenticationInput
module Finished = Atlas.KeySchedule.Finished
module Output = Atlas.KeySchedule.ClientFinishedOutput
module ReceiveBounds = Atlas.KeySchedule.ClientReceiveBounds
module Journal = Atlas.KeySchedule.ClientReceiveJournal
module Completion = Atlas.KeySchedule.ClientFinished
module Stream = Atlas.KeySchedule.ClientFlightStream
module Hello = Atlas.KeySchedule.ClientServerHelloReplay
module Run = Atlas.KeySchedule.ClientReceiveController
module Stop = Atlas.KeySchedule.ClientServerHelloStopReplay
module History = Common.TCP.History
module Sem = TLS13.Wire.Semantics
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

private let cancel_received (raw suffix:B.bytes)
  : Lemma (requires suffix == B.append raw suffix) (ensures raw == B.empty) =
  Seq.lemma_len_append raw suffix;
  assert (Seq.length raw == 0);
  Seq.lemma_eq_intro raw B.empty;
  Seq.lemma_eq_elim raw B.empty

let entry (config:Initial.config) (sample:Sampling.outcome{sample.successful})
  (sent:TLS.Types.bytes) (remaining:nat) (send drained:HT.step) (tail:list HT.step)
  (after:CS.connection_state) (history final_history:RT.trace) (last:DS.driver_workflow_status)
  (flight:Flight.server_flight)
  : Ghost CS.handshake_start
      (requires Send.source config sample.draws (Send.Sent sent remaining) (send::drained::tail) /\
        Send.configuration config (Send.Sent sent remaining) (send::drained::tail) /\
        Send.receipt (Send.Sent sent remaining) after history final_history (send::drained::tail) last)
      (ensures (fun start ->
        send.after.cs_model.model_handshake.hs_start == Some start /\
        (let _,own,_ = Metadata.seeds sample.draws in start.start_client_key_share_private == Some own) /\
        start.start_cipher_suites == config.config_cipher_suites /\
        send.after.cs_wire_log.raw_received == B.empty /\
        send.after.cs_model.model_handshake.hs_transcript == E.to_bytes (Transcript.payload sent) /\
        Authentication.matches flight send.after))
  =
  Startup.selected_frame (CS.initial config) send.before sample.draws;
  let start = Some?.v send.before.cs_model.model_handshake.hs_start in
  Metadata.seeds_match (CS.initial config) send.before sample.draws start;
  assert (Round.matches (Replay.initial (Transcript.payload sent)) send.after);
  assert (E.to_bytes [] == B.append send.after.cs_wire_log.raw_received (E.to_bytes []));
  cancel_received send.after.cs_wire_log.raw_received (E.to_bytes []);
  E.bytes_inverse send.after.cs_model.model_handshake.hs_transcript;
  Authentication.fresh flight send.after;
  start

let material (limit:nat) (p:P.primitives{Primitives.agrees limit p})
  (origin:CS.connection_state{Pending.pending origin})
  (hello:TLS13.Wire.Generated.ServerHello.serverHello) (shared:C.secret)
  : Lemma
      (requires B.length (B.append origin.cs_model.model_handshake.hs_transcript
        (W.serialize_handshake (M.ServerHello hello))) <= limit)
      (ensures (
        let accepted = CM.received_server_hello_state origin hello (Wire.packet hello) in
        let next = CM.derived_shared_secret_state accepted shared in
        Install.pending next /\
        (let keys = Material.no_psk p (E.encode shared)
          (E.from_bytes accepted.cs_model.model_handshake.hs_transcript) [] in
         (Install.handshake_install next CS.TrafficRead).install_material.traffic_secret ==
           E.decode keys.server_handshake /\
         (Install.handshake_install next CS.TrafficWrite).install_material.traffic_secret ==
           E.decode keys.client_handshake)))
  =
  let accepted = CM.received_server_hello_state origin hello (Wire.packet hello) in
  Derive.derived accepted shared;
  let transcript = accepted.cs_model.model_handshake.hs_transcript in
  let keys = Material.no_psk p (E.encode shared) (E.from_bytes transcript) [] in
  Material.decoded_correspondence limit p shared transcript B.empty keys

let algorithm (hello:TLS13.Wire.Generated.ServerHello.serverHello) : C.aead_alg =
  match Sem.serverHello_cipher_suite hello with
  | Some suite -> CS.aead_alg_of_cipher_suite suite
  | None -> C.AEAD_CHACHA20_POLY1305

[@@"opaque_to_smt"]
let keys (p:P.primitives) (x:X.functions)
  (sample:Sampling.outcome{sample.successful /\ not KEX.client_offers_hybrid})
  (peer:C.x25519_private) (transcript:TLS.Types.bytes) : Material.material =
  let _,own,_ = Metadata.seeds sample.draws in
  Material.no_psk p (DH.shared x (DH.encode own) (DH.encode (x.public peer))) transcript []

let keys_match (p:P.primitives) (x:X.functions{X.realizes x})
  (sample:Sampling.outcome{sample.successful /\ not KEX.client_offers_hybrid})
  (peer:C.x25519_private) (transcript:TLS.Types.bytes)
  : Ghost C.secret
      (requires True)
      (ensures (fun shared ->
        (let _,own,_ = Metadata.seeds sample.draws in x.shared own (x.public peer) == Some shared) /\
        keys p x sample peer transcript == Material.no_psk p (E.encode shared) transcript []))
  =
  let _,own,_ = Metadata.seeds sample.draws in
  X.accepts x own peer;
  DH.honest_shared x own peer;
  DH.x25519_entry x own (x.public peer);
  reveal_opaque (`%keys) keys;
  Some?.v (x.shared own (x.public peer))

private let empty_prefix (bytes:B.bytes)
  : Lemma (B.append B.empty bytes == bytes /\ E.to_bytes [] == B.empty)
  =
  Seq.lemma_eq_intro (B.append B.empty bytes) bytes;
  Seq.lemma_eq_elim (B.append B.empty bytes) bytes;
  Seq.lemma_eq_intro (E.to_bytes []) B.empty;
  Seq.lemma_eq_elim (E.to_bytes []) B.empty

private let secret_roundtrip (word:SSProve.Word.word 256)
  : Lemma (E.encode (E.decode word) == word)
  = E.encode_decode word

let secret (word:SSProve.Word.word 256) : C.secret = E.decode word

let realizes (config:Initial.config) (alg:C.aead_alg) (plan:Pair.client_plan) : prop =
  Read.realizes plan.more /\
  plan.hostname == config.config_server_name /\
  Certificate.realizes Certificate.wire_bound Certificate.wire_bound
    config.config_server_name config.config_trust_store.TLS13.X509.Spec.anchors
    config.config_validation_time.TLS13.X509.Spec.seconds_since_epoch 16384 plan.certificate /\
  Signature.realizes 16384 130 72 plan.signature /\
  Receive.realizes_family ReceiveBounds.input_limit alg plan.decoders /\
  Finished.realizes ReceiveBounds.transcript_limit plan.finished /\
  Auth.realizes ReceiveBounds.transcript_limit plan.authenticate /\
  Output.realizes ReceiveBounds.transcript_limit alg 0 plan.output

private let rec checks_suffix (count:nat) (steps:list HT.step)
  : Lemma
      (requires HT.certificate_checks 16384 steps)
      (ensures HT.certificate_checks 16384 (snd (L.splitAt count steps)))
      (decreases count)
  =
  if count = 0 then (
    assert (L.splitAt 0 steps == ([],steps)) by (FStar.Tactics.trefl ())
  ) else match steps with
  | [] -> ()
  | _::rest -> checks_suffix (count-1) rest

let replay (config:Initial.config) (p:P.primitives{Primitives.agrees 16762 p}) (x:X.functions{X.realizes x})
  (sample:Sampling.outcome{sample.successful})
  (peer:C.x25519_private) (hello:TLS13.Wire.Generated.ServerHello.serverHello{Wire.profile hello})
  (flight:Flight.server_flight) (plan:Pair.client_plan) (server_sent sent:TLS.Types.bytes) (remaining:nat)
  (send drained:HT.step) (tail:list HT.step)
  (after:CS.connection_state) (history final_history:RT.trace) (last:DS.driver_workflow_status)
  : Lemma
      (requires realizes config (algorithm hello) plan /\
        CS.server_hello_kex hello == Some (| C.KexX25519, x.public peer |) /\
        plan.packet == E.from_bytes (Wire.packet hello) /\
        plan.fragment == E.from_bytes (W.serialize_handshake (M.ServerHello hello)) /\
        plan.suites == Some config.config_cipher_suites /\
        flight.hello == B.append (E.to_bytes (Transcript.payload sent)) (W.serialize_handshake (M.ServerHello hello)) /\
        B.length flight.hello <= 16762 /\ B.length flight.certificate_chain <= 16384 /\
        C.credential_signature_scheme flight.certificate_chain == TLS13.Types.Ecdsa_secp256r1_sha256 /\
        Send.source config sample.draws (Send.Sent sent remaining) (send::drained::tail) /\
        Send.configuration config (Send.Sent sent remaining) (send::drained::tail) /\
        Send.receipt (Send.Sent sent remaining) after history final_history (send::drained::tail) last /\
        HT.reads_from B.empty tail /\ HT.certificate_checks 16384 tail /\
        (let next = Pair.after_client_hello plan sent remaining in
         let material = keys p x sample peer (E.from_bytes flight.hello) in
         History.bytes_exact_prefix (HT.received B.empty tail)
           (B.append (Wire.packet hello) (Stream.wire_prefix flight (algorithm hello) (secret material.server_handshake) 4)) /\
         Stop.policy next server_sent tail /\
         (let reception = Stop.reception next server_sent in
          4 <= remaining /\ reception.outcome == Run.Proceed ==>
            (let rest = snd (L.splitAt 8 tail) in
             Journal.policy (plan.reader server_sent) reception.next.read_index reception.next.received rest /\
             Completion.network_room rest /\
             Output.completion_policy plan.write (plan.write_index+1) (snd (Completion.receiving_split rest))))))
      (ensures (
        let material = keys p x sample peer (E.from_bytes flight.hello) in
        let result = Pair.observe_prefix plan server_sent (Send.Sent sent remaining)
          material.client_handshake material.server_handshake in
        result.client_status == last /\
        E.to_bytes result.client_sent == HT.sent B.empty (send::drained::tail) /\
        E.to_bytes result.client_received == HT.received B.empty tail /\ final_history == history))
  =
  let start = entry config sample sent remaining send drained tail after history final_history last flight in
  let _,own,_ = Metadata.seeds sample.draws in
  let shared = keys_match p x sample peer (E.from_bytes flight.hello) in
  material 16762 p send.after hello shared;
  let material = keys p x sample peer (E.from_bytes flight.hello) in
  Pair.prefix_entry plan sent remaining after history final_history (send::drained::tail) last;
  let next = Pair.after_client_hello plan sent remaining in
  checks_suffix 8 tail;
  E.bytes_inverse flight.hello;
  secret_roundtrip material.client_handshake;
  secret_roundtrip material.server_handshake;
  let wire = B.append (Wire.packet hello)
    (Stream.wire_prefix flight (algorithm hello) (secret material.server_handshake) 4) in
  empty_prefix wire;
  Replay.hello_stream_actual flight remaining (algorithm hello)
    config.config_server_name config.config_trust_store.TLS13.X509.Spec.anchors
    config.config_validation_time.TLS13.X509.Spec.seconds_since_epoch 16384 plan.certificate
    16384 130 72 plan.signature plan.more (plan.reader server_sent) plan.decoders plan.finished
    plan.authenticate plan.output plan.write (plan.write_index+1) sent next.before next.packet next.fragment
    next.seen next.suites (secret material.client_handshake) (secret material.server_handshake)
    send.after x start hello own peer shared after history final_history tail last

(* ---- Both builds: [entry] and [keys] over [Metadata.offer_seeds]. ---- *)

let offer_entry (config:CS.connection_config{config.config_role == CS.ClientEndpoint})
  (sample:Sampling.outcome{sample.successful})
  (sent:TLS.Types.bytes) (remaining:nat) (send drained:HT.step) (tail:list HT.step)
  (after:CS.connection_state) (history final_history:RT.trace) (last:DS.driver_workflow_status)
  (flight:Flight.server_flight)
  : Ghost CS.handshake_start
      (requires Send.source config sample.draws (Send.Sent sent remaining) (send::drained::tail) /\
        Send.configuration config (Send.Sent sent remaining) (send::drained::tail) /\
        Send.receipt (Send.Sent sent remaining) after history final_history (send::drained::tail) last)
      (ensures (fun start ->
        send.after.cs_model.model_handshake.hs_start == Some start /\
        (let _,own,_,hybrid = Metadata.offer_seeds sample.draws in
         start.start_client_key_share_private == Some own /\
         start.start_client_hybrid_private == hybrid) /\
        start.start_cipher_suites == config.config_cipher_suites /\
        send.after.cs_wire_log.raw_received == B.empty /\
        send.after.cs_model.model_handshake.hs_transcript == E.to_bytes (Transcript.payload sent) /\
        Authentication.matches flight send.after))
  =
  Startup.selected_frame (CS.initial config) send.before sample.draws;
  let start = Some?.v send.before.cs_model.model_handshake.hs_start in
  Metadata.offer_seeds_match (CS.initial config) send.before sample.draws start;
  assert (Round.matches (Replay.initial (Transcript.payload sent)) send.after);
  assert (E.to_bytes [] == B.append send.after.cs_wire_log.raw_received (E.to_bytes []));
  cancel_received send.after.cs_wire_log.raw_received (E.to_bytes []);
  E.bytes_inverse send.after.cs_model.model_handshake.hs_transcript;
  Authentication.fresh flight send.after;
  start

(* The classical-server keys (X25519 share selected) in both builds. *)
[@@"opaque_to_smt"]
let offer_keys (p:P.primitives) (x:X.functions)
  (sample:Sampling.outcome{sample.successful})
  (peer:C.x25519_private) (transcript:TLS.Types.bytes) : Material.material =
  let _,own,_,_ = Metadata.offer_seeds sample.draws in
  Material.no_psk p (DH.shared x (DH.encode own) (DH.encode (x.public peer))) transcript []

let offer_keys_classical (p:P.primitives) (x:X.functions)
  (sample:Sampling.outcome{sample.successful /\ not KEX.client_offers_hybrid})
  (peer:C.x25519_private) (transcript:TLS.Types.bytes)
  : Lemma (offer_keys p x sample peer transcript == keys p x sample peer transcript)
  =
  Metadata.offer_seeds_classical sample.draws;
  reveal_opaque (`%keys) keys;
  reveal_opaque (`%offer_keys) offer_keys

let offer_keys_match (p:P.primitives) (x:X.functions{X.realizes x})
  (sample:Sampling.outcome{sample.successful})
  (peer:C.x25519_private) (transcript:TLS.Types.bytes)
  : Ghost C.secret
      (requires True)
      (ensures (fun shared ->
        (let _,own,_,_ = Metadata.offer_seeds sample.draws in x.shared own (x.public peer) == Some shared) /\
        offer_keys p x sample peer transcript == Material.no_psk p (E.encode shared) transcript []))
  =
  let _,own,_,_ = Metadata.offer_seeds sample.draws in
  X.accepts x own peer;
  DH.honest_shared x own peer;
  DH.x25519_entry x own (x.public peer);
  reveal_opaque (`%offer_keys) offer_keys;
  Some?.v (x.shared own (x.public peer))
