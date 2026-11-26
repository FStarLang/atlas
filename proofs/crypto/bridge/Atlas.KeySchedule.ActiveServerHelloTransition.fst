module Atlas.KeySchedule.ActiveServerHelloTransition

module Hello = Atlas.KeySchedule.ActiveServerHelloRead
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module CM = TLS13.Impl.ConnectionState.Model
module SN = TLS13.Impl.Server.Network
module ST = TLS13.Impl.Server.Types
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module B = TLS13.Bytes
module E = Atlas.KeySchedule.Encoding
module Fin = Atlas.KeySchedule.Finite
module R = TLS13.Record.Spec
module DW = TLS13.Impl.Parser.DecoderWF

// The parser supplies the canonical transcript encoding, not the TLS
// record header or the whole FIFO (which may contain a second record).
type encoding = TLS.Types.bytes -> Tot B.bytes
let encoded (wire:B.bytes) : GTot B.bytes =
  match DW.buffered_message R.initial_direction_state wire with
  | Some (_,M.TlsHandshake (M.ClientHello ch)) -> W.serialize_handshake (M.ClientHello ch)
  | _ -> B.empty

let realizes (e:encoding) = forall v. FStar.List.Tot.length v <= Hello.capacity ==> e v == encoded (E.to_bytes v)
let concrete () : GTot (e:encoding{realizes e}) =
  Fin.tabulate Hello.capacity (fun v -> encoded (E.to_bytes v)) B.empty

let received (st:CS.connection_state) (ch:TLS13.Wire.Generated.ClientHello.clientHello) (raw transcript:B.bytes) =
  let hs = st.cs_model.model_handshake in
  let hs = {hs with CS.hs_client_hello=Some ch;hs_buffers={hs.hs_buffers with CS.hb_client_hello_bytes=transcript};
    hs_transcript=B.append hs.hs_transcript transcript} in
  {CS.cs_model=CS.with_handshake_stage st.cs_model hs CS.HsClientHelloReceived;
   cs_wire_log={CL.raw_sent=B.append st.cs_wire_log.raw_sent B.empty;raw_received=B.append st.cs_wire_log.raw_received raw};
   cs_event_log=st.cs_event_log @ [CS.ConnNetworkEvent {CL.message_direction=CL.Received;message_value=M.TlsHandshake (M.ClientHello ch)}]}

let step (d:Hello.decoder) (e:encoding) (st:CS.connection_state) (wire:B.bytes) =
  let v = E.from_bytes wire in let status,n,msg = Hello.dispatch d (Hello.ready st) v in
  let after = if status = ST.DecodeError then CM.local_fail_state st CM.tls_decode_error else
    if n > B.length wire then st else
    let raw = FStar.Seq.slice wire 0 n in
    match status,msg with
    | ST.StepOk,Some (M.TlsHandshake (M.ClientHello ch)) -> received st ch raw (e v)
    | ST.StepOk,Some M.TlsChangeCipherSpec -> CM.received_change_cipher_spec_state st raw
    | ST.ConnectionFailed,Some (M.TlsAlert a) -> CM.received_alert_failure_state st a raw
    | _ -> st in
  status,n,after

let exact (d:Hello.decoder{Hello.realizes d}) (e:encoding{realizes e})
  (st:CS.connection_state{st.cs_model.model_record.record_read == R.initial_direction_state})
  (wire:B.bytes{B.length wire <= Hello.capacity}) :
  Lemma (step d e st wire == SN.awaiting_hello_result st wire) =
  Hello.exact st wire d; E.bytes_inverse wire;
  let v = E.from_bytes wire in assert (d v == Hello.parse wire /\ e v == encoded wire);
  match DW.buffered_message R.initial_direction_state wire with
  | Some (_,M.TlsHandshake (M.ClientHello ch)) ->
    assert (forall raw. received st ch raw (e v) == CM.received_client_hello_state st ch raw)
  | _ -> ()
