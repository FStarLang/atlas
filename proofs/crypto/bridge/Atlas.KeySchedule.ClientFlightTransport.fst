module Atlas.KeySchedule.ClientFlightTransport

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module R = TLS13.Record.Spec
module HT = TLS13.Impl.Client.HandshakeTrace
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module History = Common.TCP.History
module Read = Atlas.KeySchedule.ReadReplay
module Write = Atlas.KeySchedule.WriteReplay
module Flight = Atlas.KeySchedule.ClientFlight
module Wire = Atlas.KeySchedule.ClientFlightWire
module F = Atlas.KeySchedule.ClientFinished
module Records = Atlas.KeySchedule.Records
module E = Atlas.KeySchedule.Encoding
module LT = TLS13.Impl.Server.LocalTrace
module Seq = FStar.Seq
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let prefix_transitive (first middle full:B.bytes)
  : Lemma
      (requires History.bytes_exact_prefix first middle /\ History.bytes_exact_prefix middle full)
      (ensures History.bytes_exact_prefix first full)
  = Seq.lemma_eq_intro first (Seq.slice full 0 (B.length first))

let prefix_cancel (prefix first full:B.bytes)
  : Lemma
      (requires History.bytes_exact_prefix (B.append prefix first) (B.append prefix full))
      (ensures History.bytes_exact_prefix first full)
  =
  let point (i:nat{i < B.length first})
    : Lemma (Seq.index first i == Seq.index full i) =
    assert (Seq.index (B.append prefix first) (B.length prefix+i) ==
      Seq.index (B.append prefix full) (B.length prefix+i)) in
  FStar.Classical.forall_intro point;
  Seq.lemma_eq_intro first (Seq.slice full 0 (B.length first))

let prefix_prepend (prefix first full:B.bytes)
  : Lemma
      (requires History.bytes_exact_prefix first full)
      (ensures History.bytes_exact_prefix (B.append prefix first) (B.append prefix full))
  =
  Seq.lemma_eq_intro (B.append prefix first)
    (Seq.slice (B.append prefix full) 0 (B.length prefix+B.length first))

let read_extends (initial:B.bytes) (chunks:list B.bytes)
  : Lemma (History.bytes_exact_prefix initial (BS.received_after initial chunks))
  =
  Seq.lemma_eq_intro (B.append initial B.empty) initial;
  Seq.lemma_eq_elim (B.append initial B.empty) initial;
  Read.received_append initial B.empty chunks;
  Seq.lemma_eq_intro initial (Seq.slice (BS.received_after initial chunks) 0 (B.length initial))

let rec journal_extends (initial:B.bytes) (steps:list HT.step)
  : Lemma (History.bytes_exact_prefix initial (HT.received initial steps)) (decreases steps)
  =
  match steps with
  | [] -> Seq.lemma_eq_intro initial (Seq.slice initial 0 (B.length initial))
  | first::rest ->
    (match first.action with
     | HT.Network _ _ _ _ result -> read_extends initial (Ghost.reveal result.completed_drive_read_chunks)
     | _ -> Seq.lemma_eq_intro initial (Seq.slice initial 0 (B.length initial)));
    let next = HT.step_received initial first.action in
    journal_extends next rest;
    prefix_transitive initial next (HT.received next rest)

let received (step:HT.step) : GTot B.bytes =
  match step.action with
  | HT.Network _ _ _ _ result ->
    BS.received_after (Ghost.reveal result.completed_drive_read_start)
      (Ghost.reveal result.completed_drive_read_chunks)
  | _ -> step.before.cs_wire_log.raw_received

let input_history (step:HT.step)
  : Lemma
      (requires HT.valid step /\ HT.Network? step.action /\
        TLS13.Impl.Client.Types.connection_control_not_failed step.before)
      (ensures (match step.action with
        | HT.Network _ _ _ _ result ->
          (match result.completed_drive_outcome with
           | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
             received step == B.append step.before.cs_wire_log.raw_received (BN.result_input input)
           | _ -> True)
        | _ -> False))
  =
  match step.action with
  | HT.Network _ _ _ _ result ->
    let pending = ID.indefinite_description_ghost B.bytes (fun pending ->
      Seq.equal (Ghost.reveal result.completed_drive_read_start)
        (B.append step.before.cs_wire_log.raw_received pending) /\
      BN.completed_drive_input pending result) in
    Seq.lemma_eq_elim (Ghost.reveal result.completed_drive_read_start)
      (B.append step.before.cs_wire_log.raw_received pending);
    let chunks = Ghost.reveal result.completed_drive_read_chunks in
    Read.received_append step.before.cs_wire_log.raw_received pending chunks;
    (match result.completed_drive_outcome with
     | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
       let bytes = BN.result_input input in
       Seq.lemma_eq_elim bytes (BS.received_after pending chunks)
     | BS.DriveExhausted -> ()
     | _ -> false_elim ())
  | _ -> false_elim ()

let input_prefix (step:HT.step) (source:B.bytes)
  : Lemma
      (requires HT.valid step /\ HT.Network? step.action /\
        TLS13.Impl.Client.Types.connection_control_not_failed step.before /\
        History.bytes_exact_prefix (received step)
          (B.append step.before.cs_wire_log.raw_received source))
      (ensures (match step.action with
         | HT.Network _ _ _ _ result ->
           (match result.completed_drive_outcome with
            | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
              History.bytes_exact_prefix (BN.result_input input) source
            | _ -> True)
         | _ -> False))
  =
  input_history step;
  match step.action with
  | HT.Network _ _ _ _ result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
       prefix_cancel step.before.cs_wire_log.raw_received (BN.result_input input) source
     | _ -> ())
  | _ -> false_elim ()

let network_from_stream (flight:Flight.server_flight) (msg:M.handshake_msg) (step:HT.step)
  (epoch:R.epoch) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (tail:B.bytes)
  : Lemma
      (requires HT.valid step /\ HT.Network? step.action /\ F.receiving_control step.before /\
        Flight.message flight msg /\
        step.before.cs_model.model_record.record_read == Records.traffic_state epoch alg sequence traffic /\
        History.bytes_exact_prefix (received step)
          (B.append step.before.cs_wire_log.raw_received
            (B.append (Records.packet alg sequence traffic (W.serialize_handshake msg)) tail)))
      (ensures Flight.flight_network flight step)
  =
  let source = B.append (Records.packet alg sequence traffic (W.serialize_handshake msg)) tail in
  input_prefix step source;
  match step.action with
  | HT.Network _ _ _ _ result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield input _ _ _ | BS.DriveReject input _ _ ->
       let bytes = BN.result_input input in
       Seq.lemma_eq_elim bytes (Seq.slice source 0 (B.length bytes));
       Wire.flight_input flight msg step.before epoch alg sequence traffic tail (B.length bytes)
     | BS.DriveExhausted -> ()
     | _ -> false_elim ())
  | _ -> false_elim ()

let network_from_peer (flight:Flight.server_flight) (msg:M.handshake_msg) (step:HT.step)
  (epoch:R.epoch) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (tail peer_sent:B.bytes)
  : Lemma
      (requires HT.valid step /\ HT.Network? step.action /\ F.receiving_control step.before /\
        Flight.message flight msg /\
        step.before.cs_model.model_record.record_read == Records.traffic_state epoch alg sequence traffic /\
        History.bytes_exact_prefix (received step) peer_sent /\
        History.bytes_exact_prefix peer_sent
          (B.append step.before.cs_wire_log.raw_received
            (B.append (Records.packet alg sequence traffic (W.serialize_handshake msg)) tail)))
      (ensures Flight.flight_network flight step)
  =
  prefix_transitive (received step) peer_sent
    (B.append step.before.cs_wire_log.raw_received
      (B.append (Records.packet alg sequence traffic (W.serialize_handshake msg)) tail));
  network_from_stream flight msg step epoch alg sequence traffic tail

let server_prefix (fuel:nat) (ready:Write.gate) (write:Write.writer) (index:nat)
  (initial:TLS.Types.bytes) (commands:list Write.command) (steps:list LT.step) (terminal:Write.status)
  : Lemma
      (requires Write.server_checked_commands fuel ready write index initial commands steps terminal)
      (ensures History.bytes_exact_prefix (LT.sent (E.to_bytes initial) steps)
        (B.append (E.to_bytes initial) (Write.wire commands)))
  =
  Write.server_checked_journal fuel ready write index initial commands steps terminal;
  Write.written_prefix fuel ready write index initial commands

let network_from_server (flight:Flight.server_flight) (msg:M.handshake_msg) (step:HT.step)
  (epoch:R.epoch) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (tail:B.bytes)
  (fuel:nat) (ready:Write.gate) (write:Write.writer) (index:nat)
  (initial:TLS.Types.bytes) (commands:list Write.command) (steps:list LT.step) (terminal:Write.status)
  : Lemma
      (requires HT.valid step /\ HT.Network? step.action /\ F.receiving_control step.before /\
        Flight.message flight msg /\
        step.before.cs_model.model_record.record_read == Records.traffic_state epoch alg sequence traffic /\
        Write.server_checked_commands fuel ready write index initial commands steps terminal /\
        History.bytes_exact_prefix (received step) (LT.sent (E.to_bytes initial) steps) /\
        B.append (E.to_bytes initial) (Write.wire commands) ==
          B.append step.before.cs_wire_log.raw_received
            (B.append (Records.packet alg sequence traffic (W.serialize_handshake msg)) tail))
      (ensures Flight.flight_network flight step)
  =
  server_prefix fuel ready write index initial commands steps terminal;
  network_from_peer flight msg step epoch alg sequence traffic tail (LT.sent (E.to_bytes initial) steps)
