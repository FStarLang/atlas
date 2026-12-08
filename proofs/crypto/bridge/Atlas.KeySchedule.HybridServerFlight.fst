module Atlas.KeySchedule.HybridServerFlight

(* The server's X25519MLKEM768 flight answering an honest client share, and
   its Core counterpart.

   [ActiveHybridFlight.flight] is the exact effect of the driver's hybrid
   flight step.  When the ClientHello carries an honest hybrid share
   (the [K.client_public] of a 96-byte client key), the flight cannot fail to
   derive: the share passes the ML-KEM modulus check and its X25519 half is a
   valid public.  Its server share is then exactly the share Core publishes for
   Generate(30 + client) at exponent [encode (slice payload 64 128)], in
   both [DH.completion f] and [DH.pq_completion f]
   ([HybridServerShare.core_generate]) and its shared secret is the two halves
   of Core's responder secret ([HybridServerShare.core_shared]). *)

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module C = TLS13.Crypto.Spec
module KX = TLS13.Crypto.Kex.Spec
module HS = TLS13.Crypto.Hybrid.Spec
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module Bounds = TLS13.Impl.ConnectionState.Bounds
module Core = TLS.Core
module E = Atlas.KeySchedule.Encoding
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module DH = Atlas.KeySchedule.DH
module Share = Atlas.KeySchedule.HybridServerShare
module Flight = Atlas.KeySchedule.ActiveHybridFlight
module L = FStar.List.Tot
module Seq = FStar.Seq

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

(* The client's hybrid share in the stored ClientHello. *)
let peer (before:CS.connection_state{Flight.enabled before}) : GTot B.bytes =
  let Some ch = before.cs_model.model_handshake.hs_client_hello in
  Some?.v (CS.client_hello_hybrid_key_share ch)

(* The ClientHello carries the honest share of client key [csk]. *)
let honest (f:X.functions) (before:CS.connection_state{Flight.enabled before}) (csk:K.client_private) : prop =
  peer before == f.X.kem.K.client_public csk

let room (before:CS.connection_state) : prop =
  None? before.cs_model.model_handshake.hs_server_hello /\
  B.length before.cs_model.model_handshake.hs_transcript + 1210 <= Bounds.max_transcript_len

(* An honest hybrid client share is accepted, and the server secret exists. *)
let honest_accepted (f:X.functions{X.realizes f}) (csk:K.client_private) (ssk:K.server_private)
  : Lemma (let cs = f.X.kem.K.client_public csk in
      HS.x25519mlkem768_client_share_ok cs /\
      Some? (f.X.kem.K.respond ssk cs) /\
      Some? (f.X.kem.K.server_shared ssk cs))
  = let ek = HS.mlkem768_keygen_ek (HS.client_d csk) (HS.client_z csk) in
    let cx = C.x25519_public_from_private (HS.client_x csk) in
    let cs = f.X.kem.K.client_public csk in
    assert (Seq.equal (Seq.slice (Seq.append ek cx) 0 1184) ek);
    assert (Seq.equal (Seq.slice (Seq.append ek cx) 1184 1216) cx);
    assert (HS.share_mlkem cs 1184 == ek);
    assert (HS.share_x25519 cs 1184 == cx);
    HS.lemma_mlkem768_keygen_ek_valid (HS.client_d csk) (HS.client_z csk);
    C.lemma_x25519_shared_accepts (HS.server_x ssk) (HS.client_x csk)

(* The responder generation's Core facts, in the analysis [pq] of the record. *)
let core_facts_at (f:X.functions) (pq:bool) (ssk:K.server_private) (client:K.client_share) : prop =
  let d = Atlas.KeySchedule.HybridStartShare.record f pq in
  let g = Share.responder client in
  DH.initiator_ok f (DH.encode_bytes client) /\
  (exists (server:K.server_share) (ss:K.shared_secret).
    KX.kex_server_share C.KexX25519MLKEM768 ssk client == Some server /\
    KX.kex_server_shared C.KexX25519MLKEM768 ssk client == C.widen_secret (Some ss) /\
    d.Core.public_share g (DH.encode_bytes ssk) == DH.response_encode client server /\
    d.Core.group (DH.response_encode client server) == g /\
    d.Core.origin (DH.response_encode client server) == g /\
    d.Core.shared (DH.encode_bytes ssk) (DH.encode_bytes client) ==
      L.append (E.encode (Seq.slice ss 0 32)) (E.encode (Seq.slice ss 32 64)))

(* ... in both analyses: [DH.completion f] and [DH.pq_completion f]. *)
let core_facts (f:X.functions) (ssk:K.server_private) (client:K.client_share) : prop =
  core_facts_at f false ssk client /\ core_facts_at f true ssk client

(* The flight against an honest client share. *)
let honest_flight (f:X.functions{X.realizes f}) (before:CS.connection_state{Flight.enabled before})
  (payload:Flight.material) (cap:nat) (csk:K.client_private)
  : Lemma
      (requires honest f before csk /\ room before)
      (ensures (
        let result,_,_ = Flight.flight before payload cap in
        let client = f.X.kem.K.client_public csk in
        let ssk = Share.seed payload in
        (result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed) /\
        core_facts f ssk client))
  = let client = f.X.kem.K.client_public csk in
    let ssk = Share.seed payload in
    assert (ssk == CL.raw_slice payload 64 128);
    honest_accepted f csk ssk;
    Share.honest_initiator f csk;
    Share.core_generate f false ssk client;
    Share.core_shared f false ssk client;
    Share.core_generate f true ssk client;
    Share.core_shared f true ssk client;
    Share.kex_shared f.X.kem ssk client;
    Share.kex_share f.X.kem ssk client

(* The state after a successful hybrid flight: the hybrid ServerHello is
   stored and appended to the transcript, and the shared secret is the wire
   secret of the hybrid key exchange. *)
let flight_state (before:CS.connection_state{Flight.enabled before}) (payload:Flight.material) (cap:nat)
  : Lemma (
      let result,t,raw = Flight.flight before payload cap in
      (result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed) ==>
      (exists (sh:TLS13.Wire.Generated.ServerHello.serverHello).
        t.cs_model.model_handshake.hs_server_hello == Some sh /\
        raw == CS.serialized_cleartext_tls_message (TLS13.Messages.TlsHandshake (TLS13.Messages.ServerHello sh)) /\
        t.cs_model.model_handshake.hs_transcript ==
          TLS13.Transcript.append before.cs_model.model_handshake.hs_transcript
            (TLS13.Wire.Spec.serialize_handshake (TLS13.Messages.ServerHello sh)) /\
        t.cs_model.model_handshake.hs_keys.ks_shared_secret ==
          KX.kex_server_shared C.KexX25519MLKEM768 (Share.seed payload) (peer before)))
  = assert (Share.seed payload == CL.raw_slice payload 64 128)

(* ---------------------------------------------------------------------- *)
(* The driver step.                                                         *)

let honest_hello (f:X.functions) (st:CS.connection_state) (csk:K.client_private) : prop =
  match st.cs_model.model_handshake.hs_client_hello with
  | Some ch -> CS.client_hello_hybrid_key_share ch == Some (f.X.kem.K.client_public csk)
  | None -> False

let honest_step (f:X.functions{X.realizes f}) (identity secret:B.bytes)
  (step:TLS13.Impl.Server.HandshakeTrace.step) (csk:K.client_private)
  : Lemma
      (requires TLS13.Impl.Server.HandshakeTrace.valid identity secret step /\
        BH.uses_hybrid_flight step.before /\
        TLS13.Impl.Server.HandshakeTrace.Flight? step.action /\
        honest_hello f step.before csk /\ room step.before)
      (ensures (
        match step.action with
        | TLS13.Impl.Server.HandshakeTrace.Flight result payload output ->
          let client = f.X.kem.K.client_public csk in
          (result == BH.ServerFlightOk \/ result == BH.ServerFlightTransportFailed) /\
          Atlas.KeySchedule.ServerHelloOffer.hybrid_produced step /\
          core_facts f (Share.seed payload) client /\
          (exists (sh:TLS13.Wire.Generated.ServerHello.serverHello).
            step.after.cs_model.model_handshake.hs_server_hello == Some sh /\
            Atlas.KeySchedule.ServerHelloOffer.hybrid_raw step.before payload ==
              CS.serialized_cleartext_tls_message (TLS13.Messages.TlsHandshake (TLS13.Messages.ServerHello sh)) /\
            step.after.cs_model.model_handshake.hs_transcript ==
              TLS13.Transcript.append step.before.cs_model.model_handshake.hs_transcript
                (TLS13.Wire.Spec.serialize_handshake (TLS13.Messages.ServerHello sh)) /\
            step.after.cs_model.model_handshake.hs_keys.ks_shared_secret ==
              KX.kex_server_shared C.KexX25519MLKEM768 (Share.seed payload) client)
        | _ -> False))
  = match step.action with
    | TLS13.Impl.Server.HandshakeTrace.Flight result payload output ->
      Atlas.KeySchedule.ServerHelloOffer.hybrid_actual identity secret step;
      let cap = FStar.SizeT.v output.written in
      honest_flight f step.before payload cap csk;
      flight_state step.before payload cap
