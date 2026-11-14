module Atlas.KeySchedule.Records

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module K = TLS13.Keys
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module R = TLS13.Record.Spec
module Rec = TLS13.Record
module Canon = TLS13.Spec.StateMachine.Canonical
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module T = TLS13.Types
module Seq = FStar.Seq
module SZ = FStar.SizeT
module U8 = FStar.UInt8
module Ser = TLS13.Impl.Serializer
module Reveal = TLS13.Wire.Spec.RevealDecode
module WireRecord = TLS13.Wire.Spec.Reveal.Record
module ID = FStar.IndefiniteDescription
module CS = TLS13.Spec.StateMachine
module KM = TLS13.Spec.StateMachine.KeyMaterial
module Reachable = Atlas.KeySchedule.Reachable
module D = Atlas.KeySchedule.Derivations
module ST = TLS13.Impl.Server.Types
module CT = TLS13.Impl.Client.Types
module CL = TLS13.ConnectionLog
module CPI = Common.ProtocolImplementation
module History = Common.TCP.History
module L = FStar.List.Tot

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

let concrete limit alg sequence =
  let table = F.tabulate2 limit 32
    (fun fragment traffic -> E.from_bytes
      (packet alg sequence (E.to_bytes traffic) (E.to_bytes fragment))) [] in
  let f (fragment:TLS.Types.bytes) (traffic:TLS.Secrets.secret) : TLS.Types.bytes =
    table fragment (E.unbits traffic) in
  let law (fragment:TLS.Types.bytes) (traffic:SSProve.Word.word 256)
    : Lemma (FStar.List.Tot.length fragment <= limit ==>
        E.to_bytes (f fragment traffic) ==
          packet alg sequence (E.decode traffic) (E.to_bytes fragment)) =
    if FStar.List.Tot.length fragment <= limit then
      E.bytes_inverse (packet alg sequence (E.decode traffic) (E.to_bytes fragment)) in
  FStar.Classical.forall_intro (fun fragment -> FStar.Classical.forall_intro (law fragment));
  f

let correspondence limit alg sequence f fragment traffic =
  E.bytes_inverse fragment;
  E.decode_encode traffic

private let seal_defined (epoch:R.epoch) (alg:C.aead_alg) (sequence:nat)
  (traffic:C.secret) (msg:M.handshake_msg)
  : Lemma (Some? (R.seal (traffic_state epoch alg sequence traffic)
      (Canon.application_data_record_header (B.length (W.serialize_handshake msg) + 17))
      { R.content_type=T.Application_data;
        R.fragment=Canon.sent_tls_inner_plaintext_fragment (M.TlsHandshake msg) }))
= ()

let serialized_correspondence epoch alg sequence traffic msg raw =
  let state = traffic_state epoch alg sequence traffic in
  let ciphertext = ID.indefinite_description_ghost B.bytes
    (fun ciphertext ->
      Seq.equal raw (W.serialize_record T.Application_data ciphertext) /\
      Seq.equal (Canon.record_header_aad raw)
        (Canon.application_data_record_header (B.length (W.serialize_handshake msg) + 17)) /\
      R.seal state (Canon.record_header_aad raw)
        { R.content_type=T.Application_data;
          R.fragment=Canon.sent_tls_inner_plaintext_fragment (M.TlsHandshake msg) } ==
        Some (ciphertext, R.next_seq state)) in
  Seq.lemma_eq_elim raw (W.serialize_record T.Application_data ciphertext);
  Seq.lemma_eq_elim (Canon.record_header_aad raw)
    (Canon.application_data_record_header (B.length (W.serialize_handshake msg) + 17));
  Reveal.lemma_serialize_tls_message_handshake msg

let sealed_serialized state msg raw =
  let ciphertext = ID.indefinite_description_ghost B.bytes
    (fun ciphertext ->
      W.parse_record raw == Some (T.Application_data, ciphertext, B.length raw) /\
      R.seal state (Canon.record_header_aad raw)
        { R.content_type=T.Application_data;
          R.fragment=Canon.sent_tls_inner_plaintext_fragment (M.TlsHandshake msg) } ==
        Some (ciphertext, R.next_seq state)) in
  W.lemma_parse_record_serializes raw;
  W.lemma_parse_record_fragment_bound raw;
  Seq.lemma_eq_intro (Seq.slice raw 0 (B.length raw)) raw;
  Seq.lemma_eq_elim (W.serialize_record T.Application_data ciphertext)
    (Seq.slice raw 0 (B.length raw));
  Reveal.lemma_serialize_tls_message_handshake msg;
  WireRecord.lemma_serialize_plaintext_reveal
    { M.content_type=T.Handshake; M.fragment=W.serialize_handshake msg };
  (match state.R.key, state.R.static_iv with
   | Some key, Some iv ->
     assert (B.length ciphertext == B.length (W.serialize_handshake msg) + 17)
   | _, _ -> assert False);
  WireRecord.lemma_application_data_record_aad ciphertext;
  assert (Seq.equal (Canon.record_header_aad raw)
    (Canon.application_data_record_header (B.length (W.serialize_handshake msg) + 17)))

let sealed_correspondence epoch alg sequence traffic msg raw =
  sealed_serialized (traffic_state epoch alg sequence traffic) msg raw;
  serialized_correspondence epoch alg sequence traffic msg raw

let server_response limit f epoch alg sequence traffic before after response kind msg
    payload raw_sent raw_received network application =
  assert (Canon.sent_event_seal_projection before.CS.cs_model
    (CS.ConnNetworkEvent { CL.message_direction=CL.Sent; CL.message_value=M.TlsHandshake msg })
    raw_sent);
  assert (Canon.sent_single_protected_message_seal_from
    (traffic_state epoch alg sequence traffic) (M.TlsHandshake msg) raw_sent);
  sealed_serialized (traffic_state epoch alg sequence traffic) msg raw_sent;
  serialized_correspondence epoch alg sequence traffic msg raw_sent;
  correspondence limit alg sequence f (W.serialize_handshake msg) traffic;
  Seq.lemma_eq_elim (ST.response_network_out response network) raw_sent

private let installed (alg:C.aead_alg) (traffic:C.secret) (state:R.direction_state)
  : Lemma
      (requires CS.traffic_material_matches_record_direction
        (CS.traffic_key_material_for_secret alg traffic) state)
      (ensures state == traffic_state state.R.epoch alg state.R.seq traffic)
= ()

let handshake_write_state role st material =
  let state = st.CS.cs_model.CS.model_record.CS.record_write in
  let hs = st.CS.cs_model.CS.model_handshake in
  let slot = CS.traffic_material_for_label hs.CS.hs_keys CS.TrafficHandshake
    (CS.traffic_label_for_endpoint_direction role CS.TrafficWrite) in
  let actual = ID.indefinite_description_ghost CS.traffic_key_material
    (fun actual -> slot == Some actual /\
      CS.traffic_material_matches_record_direction actual state) in
  (match role with
   | CS.ClientEndpoint ->
     assert (Reachable.slot_matches (CS.negotiated_aead_alg hs)
       material.D.client_handshake slot)
   | CS.ServerEndpoint ->
     assert (Reachable.slot_matches (CS.negotiated_aead_alg hs)
       material.D.server_handshake slot));
  assert (actual == CS.traffic_key_material_for_secret (CS.negotiated_aead_alg hs)
    (handshake_traffic role material));
  installed (CS.negotiated_aead_alg hs) (handshake_traffic role material) state

noextract
fn serialize
  (#limit:nat)
  (#f:erased encoder)
  (#epoch:erased R.epoch)
  (#alg:erased C.aead_alg)
  (#sequence:erased nat)
  (#traffic:erased C.secret)
  (#msg:erased M.handshake_msg)
  (write_state:Rec.record_state)
  (handshake:array U8.t)
  (handshake_len:SZ.t)
  (network_out:array U8.t)
  (network_out_len:SZ.t)
  requires Rec.is_record_state write_state (traffic_state epoch alg sequence traffic) **
    pts_to handshake 'fragment ** pts_to network_out 'old **
    pure (realizes limit alg sequence f /\
      B.length 'fragment == SZ.v handshake_len /\ B.length 'fragment <= limit /\
      'fragment == W.serialize_handshake msg /\
      B.length 'old == SZ.v network_out_len /\
      SZ.v handshake_len + 17 <= 16640 /\ SZ.v handshake_len + 22 <= SZ.v network_out_len)
  returns written:SZ.t
  ensures exists* output.
    Rec.is_record_state write_state (traffic_state epoch alg sequence traffic) **
    pts_to handshake 'fragment ** pts_to network_out output **
    pure (B.length output == SZ.v network_out_len /\
      SZ.v written == SZ.v handshake_len + 22 /\ SZ.v written <= SZ.v network_out_len /\
      Seq.slice output 0 (SZ.v written) ==
        E.to_bytes ((Ghost.reveal f) (E.from_bytes 'fragment) (E.encode traffic)))
{
  seal_defined epoch alg sequence traffic msg;
  let written = Ser.serialize_protected_handshake_record #msg write_state handshake
    handshake_len network_out network_out_len;
  with output. assert (pts_to network_out output);
  serialized_correspondence epoch alg sequence traffic msg
    (Seq.slice output 0 (SZ.v written));
  correspondence limit alg sequence f 'fragment traffic;
  written
}

let write_correspondence wire network requested written =
  let observed = observe_write wire (SZ.v written) in
  let produced = E.to_bytes wire in
  E.bytes_inverse (Seq.slice produced 0 (SZ.v written));
  Seq.lemma_eq_intro (Seq.slice produced 0 (SZ.v written))
    (CPI.output_prefix network written);
  Seq.lemma_eq_elim (Seq.slice produced 0 (SZ.v written))
    (CPI.output_prefix network written)

let server_write limit f epoch alg sequence traffic before after response kind msg
    payload raw_sent raw_received network application written =
  server_response limit f epoch alg sequence traffic before after response kind msg
    payload raw_sent raw_received network application;
  let wire = f (E.from_bytes (W.serialize_handshake msg)) (E.encode traffic) in
  write_correspondence wire network response.ST.network_out_len written;
  Seq.lemma_eq_elim (ST.response_network_out response network) raw_sent

let client_response limit f epoch alg sequence traffic before after response kind msg
    payload raw_sent raw_received network application =
  assert (Canon.sent_single_protected_message_seal_from
    (traffic_state epoch alg sequence traffic) (M.TlsHandshake msg) raw_sent);
  sealed_serialized (traffic_state epoch alg sequence traffic) msg raw_sent;
  serialized_correspondence epoch alg sequence traffic msg raw_sent;
  correspondence limit alg sequence f (W.serialize_handshake msg) traffic;
  Seq.lemma_eq_elim (CT.response_network_out response network) raw_sent

let client_write limit f epoch alg sequence traffic before after response kind msg
    payload raw_sent raw_received network application written =
  client_response limit f epoch alg sequence traffic before after response kind msg
    payload raw_sent raw_received network application;
  let wire = f (E.from_bytes (W.serialize_handshake msg)) (E.encode traffic) in
  write_correspondence wire network response.CT.network_out_len written;
  Seq.lemma_eq_elim (CT.response_network_out response network) raw_sent
