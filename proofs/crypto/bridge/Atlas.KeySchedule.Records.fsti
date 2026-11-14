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
module T = TLS13.Types
module Seq = FStar.Seq
module SZ = FStar.SizeT
module U8 = FStar.UInt8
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

let traffic_state (epoch:R.epoch) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret)
  : GTot R.direction_state =
  { R.epoch=epoch; R.alg=alg; R.seq=sequence;
    R.key=Some (K.derive_aead_key alg traffic);
    R.static_iv=Some (K.derive_aead_iv traffic) }

let packet (alg:C.aead_alg) (sequence:nat) (traffic:B.bytes) (fragment:B.bytes)
  : GTot B.bytes =
  let aad = Canon.application_data_record_header (B.length fragment + 17) in
  let plaintext = W.serialize_plaintext { M.content_type=T.Handshake; M.fragment=fragment } in
  let ciphertext = C.aead_seal alg (K.derive_aead_key alg traffic)
    (C.tls13_record_nonce (K.derive_aead_iv traffic) sequence) aad plaintext in
  W.serialize_record T.Application_data ciphertext

type encoder = TLS.Types.bytes -> TLS.Secrets.secret -> TLS.Types.bytes

type write_observation = {
  sent: TLS.Types.bytes;
  complete: bool;
}

let observe_write (wire:TLS.Types.bytes) (written:nat{written <= L.length wire})
  : write_observation =
  { sent=E.from_bytes (Seq.slice (E.to_bytes wire) 0 written);
    complete=(written = L.length wire) }

let realizes (limit:nat) (alg:C.aead_alg) (sequence:nat) (f:encoder) : prop =
  forall (fragment:TLS.Types.bytes) (traffic:SSProve.Word.word 256).
    FStar.List.Tot.length fragment <= limit ==>
      E.to_bytes (f fragment traffic) == packet alg sequence (E.decode traffic) (E.to_bytes fragment)

val concrete (limit:nat) (alg:C.aead_alg) (sequence:nat)
  : GTot (f:encoder{realizes limit alg sequence f})

val correspondence (limit:nat) (alg:C.aead_alg) (sequence:nat)
  (f:encoder{realizes limit alg sequence f})
  (fragment:B.bytes{B.length fragment <= limit}) (traffic:C.secret)
  : Lemma (E.to_bytes (f (E.from_bytes fragment) (E.encode traffic)) ==
      packet alg sequence traffic fragment)

let serialized (state:R.direction_state) (msg:M.handshake_msg) (raw:B.bytes) : prop =
  exists ciphertext.
    Seq.equal raw (W.serialize_record T.Application_data ciphertext) /\
    Seq.equal (Canon.record_header_aad raw)
      (Canon.application_data_record_header (B.length (W.serialize_handshake msg) + 17)) /\
    R.seal state (Canon.record_header_aad raw)
      { R.content_type=T.Application_data;
        R.fragment=Canon.sent_tls_inner_plaintext_fragment (M.TlsHandshake msg) } ==
      Some (ciphertext, R.next_seq state)

val serialized_correspondence (epoch:R.epoch) (alg:C.aead_alg) (sequence:nat)
  (traffic:C.secret) (msg:M.handshake_msg) (raw:B.bytes)
  : Lemma
      (requires serialized (traffic_state epoch alg sequence traffic) msg raw)
      (ensures raw == packet alg sequence traffic (W.serialize_handshake msg))

val sealed_serialized (state:R.direction_state) (msg:M.handshake_msg) (raw:B.bytes)
  : Lemma
      (requires Canon.sent_single_protected_message_seal_from state (M.TlsHandshake msg) raw)
      (ensures serialized state msg raw /\ B.length (W.serialize_handshake msg) + 17 <= 16640)

val sealed_correspondence (epoch:R.epoch) (alg:C.aead_alg) (sequence:nat)
  (traffic:C.secret) (msg:M.handshake_msg) (raw:B.bytes)
  : Lemma
      (requires Canon.sent_single_protected_message_seal_from
        (traffic_state epoch alg sequence traffic) (M.TlsHandshake msg) raw)
      (ensures raw == packet alg sequence traffic (W.serialize_handshake msg))

val server_response (limit:nat) (f:encoder) (epoch:R.epoch) (alg:C.aead_alg)
  (sequence:nat) (traffic:C.secret)
  (before after:CS.connection_state) (response:ST.server_response)
  (kind:ST.local_event_kind) (msg:M.handshake_msg)
  (payload raw_sent raw_received network application:B.bytes)
  : Lemma
      (requires 16640 <= limit /\ realizes limit alg sequence f /\
        before.CS.cs_model.CS.model_record.CS.record_write ==
          traffic_state epoch alg sequence traffic /\
        not (CS.network_message_is_cleartext CL.Sent (M.TlsHandshake msg)) /\
        ST.legal_local_response before after response kind payload
          (CS.ConnNetworkEvent { CL.message_direction=CL.Sent; CL.message_value=M.TlsHandshake msg })
          raw_sent raw_received network application)
      (ensures ST.response_network_out response network ==
        E.to_bytes (f (E.from_bytes (W.serialize_handshake msg)) (E.encode traffic)))

let handshake_traffic (role:CS.endpoint_role) (material:D.material) : C.secret =
  E.decode (match role with
    | CS.ClientEndpoint -> material.D.client_handshake
    | CS.ServerEndpoint -> material.D.server_handshake)

val handshake_write_state (role:CS.endpoint_role) (st:CS.connection_state) (material:D.material)
  : Lemma
      (requires Reachable.matches st material /\
        st.CS.cs_model.CS.model_config.CS.config_role == role /\
        not (CS.ControlFailed? st.CS.cs_model.CS.model_control) /\
        st.CS.cs_model.CS.model_record.CS.record_write.R.epoch == R.Handshake /\
        KM.record_write_key_schedule_projection_for_role role st.CS.cs_model)
      (ensures st.CS.cs_model.CS.model_record.CS.record_write ==
        traffic_state R.Handshake
          (CS.negotiated_aead_alg st.CS.cs_model.CS.model_handshake)
          st.CS.cs_model.CS.model_record.CS.record_write.R.seq
          (handshake_traffic role material))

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

val write_correspondence
  (wire:TLS.Types.bytes) (network:B.bytes) (requested written:SZ.t)
  : Lemma
      (requires SZ.v written <= SZ.v requested /\ SZ.v requested <= B.length network /\
        Seq.slice network 0 (SZ.v requested) == E.to_bytes wire)
      (ensures
        SZ.v written <= L.length wire /\
        (let observed = observe_write wire (SZ.v written) in
         E.to_bytes observed.sent == CPI.output_prefix network written /\
         L.length observed.sent == SZ.v written /\
         observed.complete == SZ.eq written requested /\
         History.bytes_exact_prefix (E.to_bytes observed.sent) (E.to_bytes wire)))

val server_write
  (limit:nat) (f:encoder) (epoch:R.epoch) (alg:C.aead_alg)
  (sequence:nat) (traffic:C.secret)
  (before after:CS.connection_state) (response:ST.server_response)
  (kind:ST.local_event_kind) (msg:M.handshake_msg)
  (payload raw_sent raw_received network application:B.bytes) (written:SZ.t)
  : Lemma
      (requires 16640 <= limit /\ realizes limit alg sequence f /\
        before.CS.cs_model.CS.model_record.CS.record_write ==
          traffic_state epoch alg sequence traffic /\
        not (CS.network_message_is_cleartext CL.Sent (M.TlsHandshake msg)) /\
        ST.legal_local_response before after response kind payload
          (CS.ConnNetworkEvent { CL.message_direction=CL.Sent; CL.message_value=M.TlsHandshake msg })
          raw_sent raw_received network application /\
        SZ.v written <= SZ.v response.ST.network_out_len)
      (ensures
        (let wire = f (E.from_bytes (W.serialize_handshake msg)) (E.encode traffic) in
         SZ.v written <= L.length wire /\
         (let observed = observe_write wire (SZ.v written) in
          E.to_bytes observed.sent == CPI.output_prefix network written /\
          L.length observed.sent == SZ.v written /\
          observed.complete == SZ.eq written response.ST.network_out_len /\
          History.bytes_exact_prefix (E.to_bytes observed.sent) raw_sent)))

val client_response (limit:nat) (f:encoder) (epoch:R.epoch) (alg:C.aead_alg)
  (sequence:nat) (traffic:C.secret)
  (before after:CS.connection_state) (response:CT.client_response)
  (kind:CT.local_event_kind) (msg:M.handshake_msg)
  (payload raw_sent raw_received network application:B.bytes)
  : Lemma
      (requires 16640 <= limit /\ realizes limit alg sequence f /\
        before.CS.cs_model.CS.model_record.CS.record_write ==
          traffic_state epoch alg sequence traffic /\
        not (CS.network_message_is_cleartext CL.Sent (M.TlsHandshake msg)) /\
        CT.legal_local_response before after response kind payload
          (CS.ConnNetworkEvent { CL.message_direction=CL.Sent; CL.message_value=M.TlsHandshake msg })
          raw_sent raw_received network application)
      (ensures CT.response_network_out response network ==
        E.to_bytes (f (E.from_bytes (W.serialize_handshake msg)) (E.encode traffic)))

val client_write
  (limit:nat) (f:encoder) (epoch:R.epoch) (alg:C.aead_alg)
  (sequence:nat) (traffic:C.secret)
  (before after:CS.connection_state) (response:CT.client_response)
  (kind:CT.local_event_kind) (msg:M.handshake_msg)
  (payload raw_sent raw_received network application:B.bytes) (written:SZ.t)
  : Lemma
      (requires 16640 <= limit /\ realizes limit alg sequence f /\
        before.CS.cs_model.CS.model_record.CS.record_write ==
          traffic_state epoch alg sequence traffic /\
        not (CS.network_message_is_cleartext CL.Sent (M.TlsHandshake msg)) /\
        CT.legal_local_response before after response kind payload
          (CS.ConnNetworkEvent { CL.message_direction=CL.Sent; CL.message_value=M.TlsHandshake msg })
          raw_sent raw_received network application /\
        SZ.v written <= SZ.v response.CT.network_out_len)
      (ensures
        (let wire = f (E.from_bytes (W.serialize_handshake msg)) (E.encode traffic) in
         SZ.v written <= L.length wire /\
         (let observed = observe_write wire (SZ.v written) in
          E.to_bytes observed.sent == CPI.output_prefix network written /\
          L.length observed.sent == SZ.v written /\
          observed.complete == SZ.eq written response.CT.network_out_len /\
          History.bytes_exact_prefix (E.to_bytes observed.sent) raw_sent)))
