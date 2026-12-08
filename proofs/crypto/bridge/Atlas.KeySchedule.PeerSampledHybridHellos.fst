module Atlas.KeySchedule.PeerSampledHybridHellos

(* [PeerSampledHellos.produced] for the generic client offer.  The client may
   offer X25519MLKEM768 (KEX.client_offers_hybrid); the server then runs the
   hybrid flight iff [BH.uses_hybrid_flight], and the classical X25519 flight
   otherwise.  In both cases an honest peer's flight succeeds (Ok or a
   transport failure); on the hybrid path its server share and secret are
   those of Core's Generate(30 + client) for the client's sampled hybrid key
   ([HybridServerFlight.core_facts]).  [offer_produced_classical] recovers
   [PeerSampledHellos.produced]. *)

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module CH = TLS13.Impl.Client.HandshakeTrace
module HT = TLS13.Impl.Server.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module RT = TLS13.Crypto.RandomTrace
module KEX = TLS13.KEX
module HS = TLS13.Crypto.Hybrid.Spec
module Startup = Atlas.KeySchedule.ClientStartup
module Production = Atlas.KeySchedule.ClientHelloProduction
module Pair = Atlas.KeySchedule.PeerClientHello
module Public = Atlas.KeySchedule.PeerPublicClientHello
module Sampled = Atlas.KeySchedule.PeerSampledHellos
module Share = Atlas.KeySchedule.HybridServerShare
module Flight = Atlas.KeySchedule.HybridServerFlight
module HybridHello = Atlas.KeySchedule.ClientHelloHybridShare
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module CL = TLS13.ConnectionLog
module ID = FStar.IndefiniteDescription
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* The started ClientHello of an accepted execution: its hybrid share, when
   offered, is the honest public of the start's hybrid key. *)
let start_hybrid (before after:CS.connection_state) (draws:RT.trace) (start:CS.handshake_start)
  : Lemma
      (requires Startup.selected before after draws /\ after.cs_model.model_handshake.hs_start == Some start)
      (ensures
        Some? start.start_client_hybrid_private == KEX.client_offers_hybrid /\
        (match start.start_client_hybrid_private with
         | Some sk -> start.start_client_hybrid_public == HS.x25519mlkem768_client_public sk
         | None -> True))
  =
  reveal_opaque (`%Startup.selected) Startup.selected;
  assert (CM.can_start_handshake before start /\ draws == CLH.start_draws start /\
    Some? start.start_client_hybrid_private == KEX.client_offers_hybrid);
  match start.start_client_hybrid_private with
  | Some sk -> Seq.lemma_eq_elim start.start_client_hybrid_public (HS.x25519mlkem768_client_public sk)
  | None -> ()

let hybrid_produced (f:X.functions{X.realizes f}) (identity secret:B.bytes)
  (r:Public.execution) (draws:RT.trace)
  (client_start client_started send:CH.step) (client_tail:list CH.step)
  (server_start probe receive first:HT.step) (server_tail:list HT.step)
  (result:BH.server_flight_result) (material:B.bytes_of_len 128) (output:BH.flight_output)
  : Lemma
      (requires Public.valid identity secret r /\ Public.causal r /\
        Public.receipt identity secret r (Public.ClientHelloAccepted draws) /\
        r.client_steps == client_start::client_started::send::client_tail /\
        r.server_steps == server_start::probe::receive::first::server_tail /\
        first.action == HT.Flight result material output /\
        BH.uses_hybrid_flight first.before)
      (ensures (result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed) /\
        KEX.client_offers_hybrid /\
        (exists (csk:K.client_private).
          Flight.honest_hello f first.before csk /\
          Flight.core_facts f (Share.seed material) (f.X.kem.K.client_public csk)))
  =
  Pair.accepted r.client_config r.server_config identity secret draws send receive 20000;
  Pair.offer_accepted r.client_config r.server_config identity secret draws send receive 20000;
  let start = Some?.v send.after.cs_model.model_handshake.hs_start in
  assert (first.before == receive.after);
  Startup.selected_frame (CS.initial r.client_config) send.before draws;
  Atlas.KeySchedule.ClientInitialPrefix.initial r.client_config;
  Atlas.KeySchedule.ClientInitialPrefix.selected_pending (CS.initial r.client_config) send.before draws 20000;
  Production.actual send 20000;
  assert (send.before.cs_model.model_handshake.hs_start == Some start);
  start_hybrid (CS.initial r.client_config) send.before draws start;
  match start.start_client_hybrid_private with
  | None -> Production.classical start
  | Some sk ->
    HybridHello.hybrid start;
    assert (Flight.honest_hello f first.before sk);
    Flight.honest_step f identity secret first sk

(* The classical X25519 flight answering the generic offer. *)
let classical_produced (x:X.functions{X.realizes x}) (identity secret:B.bytes)
  (r:Public.execution) (draws:RT.trace)
  (client_start client_started send:CH.step) (client_tail:list CH.step)
  (server_start probe receive first:HT.step) (server_tail:list HT.step)
  (result:BH.server_flight_result) (material:B.bytes_of_len 128) (output:BH.flight_output)
  : Lemma
      (requires Public.valid identity secret r /\ Public.causal r /\
        Public.receipt identity secret r (Public.ClientHelloAccepted draws) /\
        r.client_steps == client_start::client_started::send::client_tail /\
        r.server_steps == server_start::probe::receive::first::server_tail /\
        first.action == HT.Flight result material output /\
        ~(BH.uses_hybrid_flight first.before))
      (ensures result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed)
  =
  Pair.accepted r.client_config r.server_config identity secret draws send receive 20000;
  Pair.offer_accepted r.client_config r.server_config identity secret draws send receive 20000;
  assert (first.before == receive.after);
  let own = ID.indefinite_description_ghost C.x25519_private
    (fun own ->
      match receive.after.cs_model.model_handshake.hs_client_hello with
      | Some ch -> CS.client_hello_kex ch C.KexX25519 == Some (C.x25519_public_from_private own)
      | None -> False) in
  let seed = CL.raw_slice material 32 64 in
  X.accepts x seed own;
  assert (x.public own == C.x25519_public_from_private own);
  assert (x.shared seed (x.public own) == C.x25519_shared seed (x.public own));
  assert (CLH.server_dh_derivable first.before seed);
  assert (BH.classical_flight_correct first.before first.after material result)

(* Both flights. *)
let offer_produced (f:X.functions{X.realizes f}) (identity secret:B.bytes)
  (r:Public.execution) (draws:RT.trace)
  (client_start client_started send:CH.step) (client_tail:list CH.step)
  (server_start probe receive first:HT.step) (server_tail:list HT.step)
  (result:BH.server_flight_result) (material:B.bytes_of_len 128) (output:BH.flight_output)
  : Lemma
      (requires Public.valid identity secret r /\ Public.causal r /\
        Public.receipt identity secret r (Public.ClientHelloAccepted draws) /\
        r.client_steps == client_start::client_started::send::client_tail /\
        r.server_steps == server_start::probe::receive::first::server_tail /\
        first.action == HT.Flight result material output)
      (ensures (result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed) /\
        (BH.uses_hybrid_flight first.before ==>
          KEX.client_offers_hybrid /\
          (exists (csk:K.client_private).
            Flight.honest_hello f first.before csk /\
            Flight.core_facts f (Share.seed material) (f.X.kem.K.client_public csk))))
  =
  if BH.uses_hybrid_flight first.before then
    hybrid_produced f identity secret r draws client_start client_started send client_tail
      server_start probe receive first server_tail result material output
  else
    classical_produced f identity secret r draws client_start client_started send client_tail
      server_start probe receive first server_tail result material output

(* Under the classical profile the hybrid flight never runs, and
   [offer_produced] is [PeerSampledHellos.produced]. *)
let offer_produced_classical (f:X.functions{X.realizes f}) (identity secret:B.bytes)
  (r:Public.execution) (draws:RT.trace)
  (client_start client_started send:CH.step) (client_tail:list CH.step)
  (server_start probe receive first:HT.step) (server_tail:list HT.step)
  (result:BH.server_flight_result) (material:B.bytes_of_len 128) (output:BH.flight_output)
  : Lemma
      (requires Public.valid identity secret r /\ Public.causal r /\ not KEX.client_offers_hybrid /\
        Public.receipt identity secret r (Public.ClientHelloAccepted draws) /\
        r.client_steps == client_start::client_started::send::client_tail /\
        r.server_steps == server_start::probe::receive::first::server_tail /\
        first.action == HT.Flight result material output)
      (ensures ~(BH.uses_hybrid_flight first.before) /\
        (result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed))
  =
  offer_produced f identity secret r draws client_start client_started send client_tail
    server_start probe receive first server_tail result material output;
  Sampled.produced f identity secret r draws client_start client_started send client_tail
    server_start probe receive first server_tail result material output

private let prepend_empty (raw:B.bytes)
  : Lemma (B.append B.empty raw == raw)
  =
  Seq.lemma_eq_intro (B.append B.empty raw) raw;
  Seq.lemma_eq_elim (B.append B.empty raw) raw

(* The state after the hybrid flight: the transcript is the ClientHello and
   the hybrid ServerHello, the shared secret is the wire hybrid secret of the
   client's sampled key and the server's 64 payload bytes, and both are the
   values of Core's responder generation. *)
let hybrid_accepted (f:X.functions{X.realizes f}) (identity secret:B.bytes)
  (r:Public.execution) (draws:RT.trace)
  (client_start client_started send:CH.step) (client_tail:list CH.step)
  (server_start probe receive first:HT.step) (server_tail:list HT.step)
  (result:BH.server_flight_result) (material:B.bytes_of_len 128) (output:BH.flight_output)
  : Lemma
      (requires Public.valid identity secret r /\ Public.causal r /\
        Public.receipt identity secret r (Public.ClientHelloAccepted draws) /\
        r.client_steps == client_start::client_started::send::client_tail /\
        r.server_steps == server_start::probe::receive::first::server_tail /\
        first.action == HT.Flight result material output /\
        BH.uses_hybrid_flight first.before)
      (ensures KEX.client_offers_hybrid /\
        (result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed) /\
        (exists (start:CS.handshake_start) (csk:K.client_private)
                (sh:TLS13.Wire.Generated.ServerHello.serverHello).
          send.after.cs_model.model_handshake.hs_start == Some start /\
          start.start_client_hybrid_private == Some csk /\
          start.start_client_hybrid_public == f.X.kem.K.client_public csk /\
          first.before.cs_model.model_handshake.hs_client_hello == Some (CM.client_hello_of_start start) /\
          Flight.core_facts f (Share.seed material) (f.X.kem.K.client_public csk) /\
          first.after.cs_model.model_handshake.hs_server_hello == Some sh /\
          Atlas.KeySchedule.ServerHelloOffer.hybrid_raw first.before material ==
            CS.serialized_cleartext_tls_message (TLS13.Messages.TlsHandshake (TLS13.Messages.ServerHello sh)) /\
          first.after.cs_model.model_handshake.hs_transcript ==
            TLS13.Transcript.append
              (TLS13.Wire.Spec.serialize_handshake (TLS13.Messages.ClientHello (CM.client_hello_of_start start)))
              (TLS13.Wire.Spec.serialize_handshake (TLS13.Messages.ServerHello sh)) /\
          first.after.cs_model.model_handshake.hs_keys.ks_shared_secret ==
            TLS13.Crypto.Kex.Spec.kex_server_shared C.KexX25519MLKEM768 (Share.seed material)
              (f.X.kem.K.client_public csk)))
  =
  Pair.accepted r.client_config r.server_config identity secret draws send receive 20000;
  Pair.offer_accepted r.client_config r.server_config identity secret draws send receive 20000;
  let start = Some?.v send.after.cs_model.model_handshake.hs_start in
  assert (first.before == receive.after);
  let before = CS.initial r.client_config in
  Startup.selected_frame before send.before draws;
  Atlas.KeySchedule.ClientInitialPrefix.initial r.client_config;
  Atlas.KeySchedule.ClientInitialPrefix.selected_pending before send.before draws 20000;
  Production.actual send 20000;
  assert (send.before.cs_model.model_handshake.hs_start == Some start);
  start_hybrid before send.before draws start;
  Production.state send.before send.after start;
  let raw = TLS13.Wire.Spec.serialize_handshake (TLS13.Messages.ClientHello (CM.client_hello_of_start start)) in
  prepend_empty raw;
  match start.start_client_hybrid_private with
  | None -> Production.classical start
  | Some sk ->
    HybridHello.hybrid start;
    assert (Flight.honest_hello f first.before sk);
    Flight.honest_step f identity secret first sk
