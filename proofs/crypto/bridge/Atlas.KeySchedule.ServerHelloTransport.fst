module Atlas.KeySchedule.ServerHelloTransport

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Server.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module CPI = Common.ProtocolImplementation
module Sample = Atlas.KeySchedule.HelloSampling
module Hello = Atlas.KeySchedule.ServerHello
module Wire = Atlas.KeySchedule.ClientServerHelloWire
module Production = Atlas.KeySchedule.ServerHelloProduction
module Server = Atlas.KeySchedule.ServerHelloPostHello
module Flight = Atlas.KeySchedule.ServerFlightSampling
module RawFlight = Atlas.KeySchedule.ServerFlight
module Signing = Atlas.KeySchedule.Signing
module Controller = Atlas.KeySchedule.HandshakeController
module Records = Atlas.KeySchedule.Records
module Write = Atlas.KeySchedule.WriteReplay
module E = Atlas.KeySchedule.Encoding
module Finite = Atlas.KeySchedule.Finite
module Suite = TLS13.Wire.Generated.CipherSuite
module Seq = FStar.Seq
module SZ = FStar.SizeT
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let message (view:Sample.public_view) =
  let input,_,server = view in
  Hello.message input.server_random server input.client.random input.suite

type serializer = Sample.public_view -> TLS.Types.bytes

let realizes (serialize:serializer) (view:Sample.public_view) : prop =
  serialize view == E.from_bytes (Wire.packet (message view))

private let specification (suite:Suite.cipherSuite) (random key session:TLS.Types.bytes)
  : GTot TLS.Types.bytes =
  E.from_bytes (Wire.packet (Hello.message (E.to_bytes random) (E.to_bytes key) (E.to_bytes session) suite))

let concrete () : GTot (serialize:serializer{forall view. realizes serialize view}) =
  let aes = Finite.tabulate3 32 32 32 (specification Suite.TLS_AES_128_GCM_SHA256) [] in
  let chacha = Finite.tabulate3 32 32 32 (specification Suite.TLS_CHACHA20_POLY1305_SHA256) [] in
  let serialize (view:Sample.public_view) : TLS.Types.bytes =
    let input,_,server = view in
    let table = if input.suite = Suite.TLS_AES_128_GCM_SHA256 then aes else chacha in
    table (E.from_bytes input.server_random) (E.from_bytes server) (E.from_bytes input.client.random) in
  let law (view:Sample.public_view) : Lemma (realizes serialize view) =
    let input,_,server = view in
    E.bytes_inverse input.server_random;
    E.bytes_inverse server;
    E.bytes_inverse input.client.random in
  FStar.Classical.forall_intro law;
  serialize

type families = C.aead_alg -> Flight.family

let total_families (chain:RawFlight.chain) (signer:Signing.functions) (f:Server.families chain signer)
  : GTot (result:families{forall alg. result alg == f alg}) =
  let aes = f C.AEAD_AES128_GCM in
  let chacha = f C.AEAD_CHACHA20_POLY1305 in
  fun alg -> match alg with | C.AEAD_AES128_GCM -> aes | C.AEAD_CHACHA20_POLY1305 -> chacha

let aead (view:Sample.public_view) : C.aead_alg =
  let input,_,_ = view in
  CS.aead_alg_of_cipher_suite input.suite

let run (serialize:serializer) (view:Sample.public_view) (write:Write.writer) (index:nat)
  : Records.write_observation =
  let wire = serialize view in
  Records.observe_write wire (write index [] wire)

let select (serialize:serializer) (family:families) (fuel:nat) (write:Write.writer) (index:nat)
  : Controller.selection =
  fun view ->
    let output = run serialize view write index in
    if output.complete then
      Some {Controller.family=family (aead view); Controller.fuel=fuel; Controller.write=write;
        Controller.index=index+1; Controller.initial=output.sent}
    else None

let policy (write:Write.writer) (index:nat) (step:HT.step) : prop =
  match step.action with
  | HT.Flight _ _ output ->
    write index [] (E.from_bytes (CPI.output_prefix output.network output.requested)) == SZ.v output.written
  | _ -> True

private let prepend_empty (raw:B.bytes) : Lemma (B.append B.empty raw == raw) =
  Seq.lemma_eq_intro (B.append B.empty raw) raw;
  Seq.lemma_eq_elim (B.append B.empty raw) raw

let actual (identity secret:B.bytes) (step:HT.step{Production.profile step.before})
  (serialize:serializer) (view:Sample.public_view{realizes serialize view})
  (family:families) (fuel:nat) (write:Write.writer) (index:nat)
  (status:BH.server_flight_result{status == BH.ServerFlightOk \/ status == BH.ServerFlightTransportFailed})
  (material:B.bytes_of_len 128) (output:BH.flight_output)
  : Lemma
      (requires HT.valid identity secret step /\ step.action == HT.Flight status material output /\
        step.before.cs_wire_log.raw_sent == B.empty /\
        step.after.cs_model.model_handshake.hs_server_hello == Some (message view) /\ policy write index step)
      (ensures
        (run serialize view write index).sent == E.from_bytes (HT.step_sent B.empty step.action) /\
        ((run serialize view write index).complete <==> status == BH.ServerFlightOk) /\
        aead view == CS.negotiated_aead_alg step.after.cs_model.model_handshake /\
        select serialize family fuel write index view ==
          (if status = BH.ServerFlightOk then
             Some {Controller.family=family (CS.negotiated_aead_alg step.after.cs_model.model_handshake);
               Controller.fuel=fuel; Controller.write=write; Controller.index=index+1;
               Controller.initial=E.from_bytes step.after.cs_wire_log.raw_sent}
           else None))
  =
  Production.actual identity secret step;
  Production.state step.before step.after material status;
  let packet = Wire.packet (message view) in
  E.bytes_inverse packet;
  Records.write_correspondence (serialize view) output.network output.requested output.written;
  prepend_empty (CPI.output_prefix output.network output.written);
  E.bytes_inverse (CPI.output_prefix output.network output.written);
  (if status = BH.ServerFlightOk then HT.step_sent_complete identity secret step);
  let input,_,server = view in
  Hello.constructed input.server_random server input.client.random input.suite
