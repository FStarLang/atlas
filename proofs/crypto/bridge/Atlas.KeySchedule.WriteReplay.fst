module Atlas.KeySchedule.WriteReplay

module B = TLS13.Bytes
module E = Atlas.KeySchedule.Encoding
module R = Atlas.KeySchedule.Records
module L = FStar.List.Tot
module SZ = FStar.SizeT
module LT = TLS13.Impl.Server.LocalTrace
module ST = TLS13.Impl.Server.Types
module CPI = Common.ProtocolImplementation
module W = TLS13.Wire.Spec
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let rec bounded write index initial commands =
  match commands with
  | [] -> ()
  | command::rest ->
    let observed = R.observe_write command.wire (write index initial command.wire) in
    if observed.R.complete && command.successful then
      bounded write (index+1) (extend initial observed.R.sent) rest

let rec prefix_length fuel commands =
  match commands with
  | [] -> ()
  | _::rest -> if fuel > 0 then prefix_length (fuel-1) rest

let prefix_cons fuel head tail = ()

let fuel_bound fuel write index initial commands =
  prefix_length fuel commands;
  bounded write index initial (prefix fuel commands)

let rec checked_bound fuel ready write index initial commands =
  match commands with
  | [] -> ()
  | command::rest ->
    if fuel > 0 && ready index then (
      let observed = R.observe_write command.wire (write index initial command.wire) in
      if observed.R.complete && command.successful then
        checked_bound (fuel-1) ready write (index+1) (extend initial observed.R.sent) rest
    )

let rec written_prefix fuel ready write index initial commands =
  let full = B.append (E.to_bytes initial) (wire commands) in
  match commands with
  | [] -> Seq.append_empty_r (E.to_bytes initial)
  | command::rest ->
    if fuel = 0 || not (ready index) then
      Seq.lemma_eq_intro (E.to_bytes initial) (Seq.slice full 0 (L.length initial))
    else (
      let written = write index initial command.wire in
      let packet = E.to_bytes command.wire in
      let observed = R.observe_write command.wire written in
      E.bytes_inverse (Seq.slice packet 0 written);
      let next = extend initial observed.R.sent in
      E.bytes_inverse (B.append (E.to_bytes initial) (Seq.slice packet 0 written));
      if observed.R.complete && command.successful then (
        Seq.lemma_eq_intro (Seq.slice packet 0 written) packet;
        Seq.append_assoc (E.to_bytes initial) packet (wire rest);
        written_prefix (fuel-1) ready write (index+1) next rest
      ) else
        Seq.lemma_eq_intro (E.to_bytes next) (Seq.slice full 0 (L.length next))
    )

let rec checked_split fuel ready write index initial left right =
  match left with
  | [] -> ()
  | command::tail ->
    if fuel > 0 && ready index then (
      let observed = R.observe_write command.wire (write index initial command.wire) in
      if observed.R.complete && command.successful then (
        let next = extend initial observed.R.sent in
        checked_bound (fuel-1) ready write (index+1) next tail;
        checked_split (fuel-1) ready write (index+1) next tail right
      )
    )

let rec checked_finished fuel ready write index initial commands =
  match commands with
  | [] -> ()
  | command::tail ->
    if fuel > 0 && ready index then (
      let observed = R.observe_write command.wire (write index initial command.wire) in
      if observed.R.complete && command.successful then
        checked_finished (fuel-1) ready write (index+1) (extend initial observed.R.sent) tail
    )

let rec checked_exhausted fuel ready write index initial commands =
  match commands with
  | [] -> ()
  | command::tail ->
    if fuel > 0 && ready index then (
      let observed = R.observe_write command.wire (write index initial command.wire) in
      if observed.R.complete && command.successful then
        checked_exhausted (fuel-1) ready write (index+1) (extend initial observed.R.sent) tail
    )

let rec checked_gates fuel left right write index initial commands =
  match commands with
  | [] -> ()
  | command::tail ->
    if fuel > 0 && left index then (
      let observed = R.observe_write command.wire (write index initial command.wire) in
      if observed.R.complete && command.successful then
        checked_gates (fuel-1) left right write (index+1) (extend initial observed.R.sent) tail
    )

let packets_cons head step commands steps = ()

let rec packets_length commands steps =
  match commands, steps with
  | _::tail, _::rest -> packets_length tail rest
  | _, _ -> ()

let prefix_packets_nil commands = ()

let prefix_packets_cons head step commands steps =
  prefix_cons (L.length steps+1) head commands;
  packets_cons head step (prefix (L.length steps) commands) steps

let rec couple write index initial commands steps =
  match commands, steps with
  | [], [] -> ()
  | command::tail, step::rest ->
    E.bytes_roundtrip command.wire;
    assert (E.from_bytes (ST.response_network_out step.LT.response step.LT.network) == command.wire);
    if step.LT.response.ST.status = ST.StepOk &&
        SZ.eq step.LT.written step.LT.response.ST.network_out_len then
      couple write (index+1)
        (E.from_bytes (B.append (E.to_bytes initial)
          (CPI.output_prefix step.LT.network step.LT.written))) tail rest
  | _, _ -> ()

let rec couple_prefix fuel write index initial commands steps =
  match commands, steps with
  | _, [] -> ()
  | command::tail, step::rest ->
    prefix_cons fuel command tail;
    prefix_cons (L.length steps) command tail;
    E.bytes_roundtrip command.wire;
    assert (E.from_bytes (ST.response_network_out step.LT.response step.LT.network) == command.wire);
    if step.LT.response.ST.status = ST.StepOk &&
        SZ.eq step.LT.written step.LT.response.ST.network_out_len then
      couple_prefix (fuel-1) write (index+1)
        (E.from_bytes (B.append (E.to_bytes initial)
          (CPI.output_prefix step.LT.network step.LT.written))) tail rest
  | _, _ -> ()

let rec server_journal write index initial commands steps =
  match steps, commands with
  | [], [] -> ()
  | step::rest, command::tail ->
    R.write_correspondence command.wire step.LT.network
      step.LT.response.ST.network_out_len step.LT.written;
    let observed = R.observe_write command.wire (write index initial command.wire) in
    let next = E.from_bytes (B.append (E.to_bytes initial)
      (CPI.output_prefix step.LT.network step.LT.written)) in
    E.bytes_inverse (B.append (E.to_bytes initial)
      (CPI.output_prefix step.LT.network step.LT.written));
    assert (extend initial observed.R.sent == next);
    if observed.R.complete && command.successful then
      server_journal write (index+1) next tail rest
    else assert (rest == [])
  | _, _ -> ()

let server_bounded_journal fuel write index initial commands steps =
  server_journal write index initial (prefix fuel commands) steps;
  bounded write index initial (prefix fuel commands);
  fuel_bound fuel write index initial commands

let rec couple_checked fuel ready write index initial commands steps terminal =
  match commands, steps with
  | _, [] -> ()
  | command::tail, step::rest ->
    prefix_cons (L.length steps) command tail;
    E.bytes_roundtrip command.wire;
    assert (E.from_bytes (ST.response_network_out step.LT.response step.LT.network) == command.wire);
    if step.LT.response.ST.status = ST.StepOk &&
        SZ.eq step.LT.written step.LT.response.ST.network_out_len then
      couple_checked (fuel-1) ready write (index+1)
        (E.from_bytes (B.append (E.to_bytes initial)
          (CPI.output_prefix step.LT.network step.LT.written))) tail rest terminal
    else assert (rest == [])
  | _, _ -> ()

let rec server_checked_journal fuel ready write index initial commands steps terminal =
  checked_bound fuel ready write index initial commands;
  match commands, steps with
  | [], [] -> ()
  | _::_, [] -> ()
  | command::tail, step::rest ->
    R.write_correspondence command.wire step.LT.network
      step.LT.response.ST.network_out_len step.LT.written;
    let observed = R.observe_write command.wire (write index initial command.wire) in
    let next = E.from_bytes (B.append (E.to_bytes initial)
      (CPI.output_prefix step.LT.network step.LT.written)) in
    E.bytes_inverse (B.append (E.to_bytes initial)
      (CPI.output_prefix step.LT.network step.LT.written));
    assert (extend initial observed.R.sent == next);
    if observed.R.complete && command.successful then
      server_checked_journal (fuel-1) ready write (index+1) next tail rest terminal
    else assert (rest == [])
  | _, _ -> ()

let protected_command limit f epoch alg sequence traffic step msg raw_sent raw_received =
  R.server_response limit f epoch alg sequence traffic
    step.LT.before step.LT.after step.LT.response step.LT.kind msg B.empty
    raw_sent raw_received step.LT.network step.LT.application

let packet_matches epoch alg sequence traffic step msg raw_sent raw_received =
  R.sealed_serialized (R.traffic_state epoch alg sequence traffic) msg raw_sent;
  let f = R.concrete 16640 alg sequence in
  protected_command 16640 f epoch alg sequence traffic step msg raw_sent raw_received;
  R.correspondence 16640 alg sequence f (W.serialize_handshake msg) traffic;
  E.bytes_inverse (R.packet alg sequence traffic (W.serialize_handshake msg))

let empty_matches step =
  Seq.lemma_eq_intro (E.to_bytes []) (Seq.slice step.LT.network 0 0);
  Seq.lemma_eq_elim (E.to_bytes []) (Seq.slice step.LT.network 0 0)
