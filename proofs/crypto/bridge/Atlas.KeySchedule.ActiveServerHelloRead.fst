module Atlas.KeySchedule.ActiveServerHelloRead

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module M = TLS13.Messages
module T = TLS13.Types
module W = TLS13.Wire.Spec
module R = TLS13.Record.Spec
module ST = TLS13.Impl.Server.Types
module SN = TLS13.Impl.Server.Network
module CM = TLS13.Impl.ConnectionState.Model
module DW = TLS13.Impl.Parser.DecoderWF
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BS = Common.BufferedStream
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module FIFO = Atlas.KeySchedule.ActiveIngress
module Read = Atlas.KeySchedule.ReadReplay
module SZ = FStar.SizeT
module S = FStar.Seq
module L = FStar.List.Tot

let capacity = Atlas.KeySchedule.ActiveServerInput.capacity
type decoded = nat & M.tls_message & nat
type decoder = TLS.Types.bytes -> Tot (option decoded)

let parse (input:B.bytes) : GTot (option decoded) =
  match DW.buffered_message R.initial_direction_state input with
  | None -> None
  | Some (n,msg) -> Some (n,msg,(match msg with
    | M.TlsHandshake (M.ClientHello ch) -> B.length (W.serialize_handshake (M.ClientHello ch))
    | _ -> 0))

let realizes (d:decoder) = forall x. L.length x <= capacity ==> d x == parse (E.to_bytes x)
let concrete () : GTot (d:decoder{realizes d}) = F.tabulate capacity (fun x -> parse (E.to_bytes x)) None

let ready = SN.hello_ready

let dispatch (d:decoder) (ok:nat -> bool) (wire:TLS.Types.bytes) : ST.server_status & nat & option M.tls_message =
  if Read.record_more wire then ST.NeedMoreInput,0,None else
  match d wire with
  | None -> ST.DecodeError,0,None
  | Some (n,msg,len) ->
    let s = if n > L.length wire then ST.IllegalTransition else match msg with
      | M.TlsHandshake (M.ClientHello _) -> if ok len then ST.StepOk else ST.IllegalTransition
      | M.TlsChangeCipherSpec -> ST.StepOk
      | M.TlsAlert a -> if a = T.Close_notify then ST.IllegalTransition else ST.ConnectionFailed
      | _ -> ST.IllegalTransition in
    (s,(if s = ST.IllegalTransition then 0 else n),Some msg)

let advance (st:CS.connection_state) (input:B.bytes) (r:ST.server_status & nat & option M.tls_message)
  : GTot CS.connection_state =
  let s,n,msg = r in
  if s = ST.DecodeError then CM.local_fail_state st CM.tls_decode_error else
  if n > B.length input then st else
  let raw = S.slice input 0 n in
  match s,msg with
  | ST.StepOk,Some (M.TlsHandshake (M.ClientHello ch)) -> CM.received_client_hello_state st ch raw
  | ST.StepOk,Some M.TlsChangeCipherSpec -> CM.received_change_cipher_spec_state st raw
  | ST.ConnectionFailed,Some (M.TlsAlert a) -> CM.received_alert_failure_state st a raw
  | _ -> st

let exact (st:CS.connection_state) (input:B.bytes{B.length input <= capacity}) (d:decoder{realizes d})
  : Lemma (requires st.cs_model.model_record.record_read == R.initial_direction_state)
    (ensures (let res = dispatch d (ready st) (E.from_bytes input) in let s,n,_ = res in
      (s,n,advance st input res) == SN.awaiting_hello_result st input)) =
  E.bytes_inverse input; Read.record_more_realizes ();
  assert (d (E.from_bytes input) == parse input);
  match DW.buffered_message R.initial_direction_state input with
  | Some (_,M.TlsHandshake h) -> (match h with | M.ClientHello _ -> () | _ -> ())
  | Some (_,M.TlsAlert _) | Some (_,M.TlsChangeCipherSpec) | Some _ | None -> ()

let native (before after:CS.connection_state) (d:decoder{realizes d}) (offered:B.bytes)
  (pending:B.bytes{B.length pending <= capacity}) (oldnet net oldapp app:B.bytes) (op:BN.completed_drive)
  : Lemma (requires (let chunks = Ghost.reveal op.completed_drive_read_chunks in
      before.cs_model.model_control == CS.ControlHandshaking CS.HsAwaitingClientHello /\
      before.cs_model.model_record.record_read == R.initial_direction_state /\
      BN.completed_drive_correct before after oldnet net oldapp app op /\ BN.completed_drive_input pending op /\
      B.length (BS.received_after pending chunks) <= capacity /\
      (exists tail. offered == B.append (BS.received_after B.empty chunks) tail)))
    (ensures (let chunks = Ghost.reveal op.completed_drive_read_chunks in
      let bytes = FIFO.receive offered (Ghost.reveal op.completed_drive_read_start) pending capacity
        (FIFO.widths chunks) (SZ.v (Ghost.reveal op.completed_drive_read_fuel)) in
      bytes.chunks == L.map E.from_bytes chunks /\
      (match op.completed_drive_outcome with
       | BS.DriveExhausted -> bytes.status == Read.ReadExhausted /\ after == before
       | BS.DriveYield r _ _ _ | BS.DriveReject r _ _ ->
         let resp = r.BN.buffered_network_read.network_read_buffer_resp in
         let res = dispatch d (ready before) bytes.pending in let s,n,_ = res in
         bytes.status == Read.InputReady /\ E.to_bytes bytes.pending == BN.result_input r /\
         resp.response.status == s /\ SZ.v resp.consumed_len == n /\ after == advance before (E.to_bytes bytes.pending) res
       | _ -> False))) =
  let chunks = Ghost.reveal op.completed_drive_read_chunks in
  (match op.completed_drive_outcome with
   | BS.DriveExhausted -> ()
   | BS.DriveYield r _ _ _ | BS.DriveReject r _ _ ->
     S.lemma_eq_elim (BN.result_input r) (BS.received_after pending chunks);
     reveal_opaque (`%SN.decoded_input_result) SN.decoded_input_result;
     exact before (BN.result_input r) d
   | _ -> false_elim ());
  E.bytes_inverse (BS.received_after pending chunks);
  FIFO.native offered (Ghost.reveal op.completed_drive_read_start) pending capacity chunks
    (SZ.v (Ghost.reveal op.completed_drive_read_fuel)) (SZ.v (BS.drive_fuel_left op.completed_drive_outcome))
