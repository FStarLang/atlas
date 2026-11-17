module Atlas.KeySchedule.WriteReplay

module B = TLS13.Bytes
module E = Atlas.KeySchedule.Encoding
module R = Atlas.KeySchedule.Records
module L = FStar.List.Tot
module S = FStar.Seq
module SZ = FStar.SizeT
module LT = TLS13.Impl.Server.LocalTrace
module ST = TLS13.Impl.Server.Types
module CPI = Common.ProtocolImplementation
module C = TLS13.Crypto.Spec
module Record = TLS13.Record.Spec
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module History = Common.TCP.History

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type command = {
  wire:TLS.Types.bytes;
  successful:bool
}

type writer = nat -> TLS.Types.bytes -> wire:TLS.Types.bytes ->
  Tot (written:nat{written <= L.length wire})

type status = | Finished | ProtocolFailed | TransportFailed | FuelExhausted | NotReady

type gate = nat -> bool

type result = {
  sent:TLS.Types.bytes;
  attempted:nat;
  status:status
}

let extend (initial chunk:TLS.Types.bytes) : TLS.Types.bytes =
  E.from_bytes (B.append (E.to_bytes initial) (E.to_bytes chunk))

let rec run (write:writer) (index:nat) (initial:TLS.Types.bytes)
  (commands:list command) : Tot result (decreases commands) =
  match commands with
  | [] -> {sent=initial; attempted=0; status=Finished}
  | command::rest ->
    let observed = R.observe_write command.wire (write index initial command.wire) in
    let next = extend initial observed.R.sent in
    if not observed.R.complete then
      {sent=next; attempted=1; status=TransportFailed}
    else if not command.successful then
      {sent=next; attempted=1; status=ProtocolFailed}
    else
      let result = run write (index+1) next rest in
      {result with attempted=result.attempted+1}

val bounded (write:writer) (index:nat) (initial:TLS.Types.bytes) (commands:list command)
  : Lemma ((run write index initial commands).attempted <= L.length commands /\
      (run write index initial commands).status <> FuelExhausted)
      (decreases commands)

let prefix (fuel:nat) (commands:list command) : list command =
  fst (L.splitAt fuel commands)

val prefix_length (fuel:nat) (commands:list command)
  : Lemma
      (L.length (prefix fuel commands) == (if fuel < L.length commands then fuel else L.length commands) /\
       (L.length commands <= fuel ==> prefix fuel commands == commands))
      (decreases commands)

val prefix_cons (fuel:pos) (head:command) (tail:list command)
  : Lemma (prefix fuel (head::tail) == head :: prefix (fuel-1) tail)

let run_bounded (fuel:nat) (write:writer) (index:nat) (initial:TLS.Types.bytes)
  (commands:list command) : result =
  let result = run write index initial (prefix fuel commands) in
  if result.status = Finished && fuel < L.length commands
  then {result with status=FuelExhausted}
  else result

val fuel_bound (fuel:nat) (write:writer) (index:nat) (initial:TLS.Types.bytes)
  (commands:list command)
  : Lemma
      ((run_bounded fuel write index initial commands).attempted <= fuel /\
       (run_bounded fuel write index initial commands).attempted <= L.length commands /\
       (L.length commands <= fuel ==>
         run_bounded fuel write index initial commands == run write index initial commands))

let rec run_checked (fuel:nat) (ready:gate) (write:writer) (index:nat)
  (initial:TLS.Types.bytes) (commands:list command) : Tot result (decreases fuel) =
  match commands with
  | [] -> {sent=initial; attempted=0; status=Finished}
  | command::rest ->
    if fuel = 0 then {sent=initial; attempted=0; status=FuelExhausted}
    else if not (ready index) then {sent=initial; attempted=0; status=NotReady}
    else
      let observed = R.observe_write command.wire (write index initial command.wire) in
      let next = extend initial observed.R.sent in
      if not observed.R.complete then
        {sent=next; attempted=1; status=TransportFailed}
      else if not command.successful then
        {sent=next; attempted=1; status=ProtocolFailed}
      else
        let result = run_checked (fuel-1) ready write (index+1) next rest in
        {result with attempted=result.attempted+1}

val checked_bound (fuel:nat) (ready:gate) (write:writer) (index:nat)
  (initial:TLS.Types.bytes) (commands:list command)
  : Lemma
      ((run_checked fuel ready write index initial commands).attempted <= fuel /\
       (run_checked fuel ready write index initial commands).attempted <= L.length commands)
      (decreases fuel)

let rec wire (commands:list command) : B.bytes =
  match commands with
  | [] -> B.empty
  | command::rest -> B.append (E.to_bytes command.wire) (wire rest)

val written_prefix (fuel:nat) (ready:gate) (write:writer) (index:nat)
  (initial:TLS.Types.bytes) (commands:list command)
  : Lemma
      (History.bytes_exact_prefix
        (E.to_bytes (run_checked fuel ready write index initial commands).sent)
        (B.append (E.to_bytes initial) (wire commands)))
      (decreases fuel)

let split_checked (fuel:nat) (ready:gate) (write:writer) (index:nat)
  (initial:TLS.Types.bytes) (left right:list command) : result =
  let first = run_checked fuel ready write index initial left in
  checked_bound fuel ready write index initial left;
  if first.status <> Finished then first
  else
    let rest = run_checked (fuel-first.attempted) ready write
      (index+first.attempted) first.sent right in
    {rest with attempted=first.attempted+rest.attempted}

val checked_split (fuel:nat) (ready:gate) (write:writer) (index:nat)
  (initial:TLS.Types.bytes) (left right:list command)
  : Lemma (run_checked fuel ready write index initial (L.append left right) ==
      split_checked fuel ready write index initial left right)
      (decreases left)

val checked_finished (fuel:nat) (ready:gate) (write:writer) (index:nat)
  (initial:TLS.Types.bytes) (commands:list command)
  : Lemma ((run_checked fuel ready write index initial commands).status == Finished ==>
      (run_checked fuel ready write index initial commands).attempted == L.length commands)
      (decreases commands)

val checked_exhausted (fuel:nat) (ready:gate) (write:writer) (index:nat)
  (initial:TLS.Types.bytes) (commands:list command)
  : Lemma ((run_checked fuel ready write index initial commands).status == FuelExhausted ==>
      fuel < L.length commands /\ (run_checked fuel ready write index initial commands).attempted == fuel)
      (decreases fuel)

val checked_gates (fuel:nat) (left right:gate) (write:writer) (index:nat)
  (initial:TLS.Types.bytes) (commands:list command)
  : Lemma
      (requires forall i. index <= i /\ i < index + L.length commands ==> left i == right i)
      (ensures run_checked fuel left write index initial commands ==
        run_checked fuel right write index initial commands)
      (decreases commands)

let server_command (command:command) (step:LT.step) : prop =
  SZ.v step.response.ST.network_out_len <= B.length step.network /\
  E.to_bytes command.wire ==
    S.slice step.network 0 (SZ.v step.response.ST.network_out_len) /\
  command.successful == (step.response.ST.status = ST.StepOk)

let rec server_packets (commands:list command) (steps:list LT.step)
  : Tot prop (decreases steps) =
  match commands, steps with
  | [], [] -> True
  | command::tail, step::rest -> server_command command step /\ server_packets tail rest
  | _, _ -> False

val packets_cons (head:command) (step:LT.step) (commands:list command) (steps:list LT.step)
  : Lemma
      (requires server_command head step /\ server_packets commands steps)
      (ensures server_packets (head::commands) (step::steps))

val packets_length (commands:list command) (steps:list LT.step)
  : Lemma
      (requires server_packets commands steps)
      (ensures L.length commands == L.length steps)
      (decreases steps)

val prefix_packets_nil (commands:list command)
  : Lemma (server_packets (prefix 0 commands) [])

val prefix_packets_cons (head:command) (step:LT.step) (commands:list command) (steps:list LT.step)
  : Lemma
      (requires server_command head step /\ server_packets (prefix (L.length steps) commands) steps)
      (ensures server_packets (prefix (L.length (step::steps)) (head::commands)) (step::steps))

let rec server_policy (write:writer) (index:nat) (initial:TLS.Types.bytes) (steps:list LT.step)
  : Tot prop (decreases steps) =
  match steps with
  | [] -> True
  | step::rest ->
    SZ.v step.LT.written ==
      write index initial (E.from_bytes (ST.response_network_out step.LT.response step.LT.network)) /\
    server_policy write (index+1)
      (E.from_bytes (B.append (E.to_bytes initial)
        (CPI.output_prefix step.LT.network step.LT.written))) rest

// Local obligations, not a hypothesis equating whole executions.
let rec server_commands (write:writer) (index:nat) (initial:TLS.Types.bytes)
  (commands:list command) (steps:list LT.step) : Tot prop (decreases steps) =
  match steps, commands with
  | [], [] -> True
  | step::rest, command::tail ->
    server_command command step /\
    SZ.v step.LT.written == write index initial command.wire /\
    (if step.LT.response.ST.status = ST.StepOk &&
        SZ.eq step.LT.written step.LT.response.ST.network_out_len
     then server_commands write (index+1)
       (E.from_bytes (B.append (E.to_bytes initial)
         (CPI.output_prefix step.LT.network step.LT.written))) tail rest
     else rest == [])
  | _, _ -> False

val couple (write:writer) (index:nat) (initial:TLS.Types.bytes)
  (commands:list command) (steps:list LT.step)
  : Lemma
      (requires server_packets commands steps /\ server_policy write index initial steps /\
        LT.ordered steps)
      (ensures server_commands write index initial commands steps)
      (decreases steps)

val couple_prefix (fuel:nat) (write:writer) (index:nat) (initial:TLS.Types.bytes)
  (commands:list command) (steps:list LT.step)
  : Lemma
      (requires server_packets (prefix (L.length steps) commands) steps /\
        server_policy write index initial steps /\ LT.ordered steps /\
        L.length steps <= fuel /\
        (L.length steps == fuel \/ L.length steps == L.length commands \/ not (LT.successful steps)))
      (ensures server_commands write index initial (prefix fuel commands) steps)
      (decreases steps)

val server_journal (write:writer) (index:nat) (initial:TLS.Types.bytes)
  (commands:list command) (steps:list LT.step)
  : Lemma
      (requires server_commands write index initial commands steps)
      (ensures
        E.to_bytes (run write index initial commands).sent ==
          LT.sent (E.to_bytes initial) steps /\
        (run write index initial commands).attempted == L.length steps /\
        ((run write index initial commands).status == TransportFailed <==>
          not (LT.complete steps)) /\
        ((run write index initial commands).status == ProtocolFailed <==>
          LT.complete steps /\ not (LT.successful steps)) /\
        ((run write index initial commands).status == Finished <==>
          LT.successful steps))
      (decreases steps)

val server_bounded_journal (fuel:nat) (write:writer) (index:nat) (initial:TLS.Types.bytes)
  (commands:list command) (steps:list LT.step)
  : Lemma
      (requires server_commands write index initial (prefix fuel commands) steps)
      (ensures
        E.to_bytes (run_bounded fuel write index initial commands).sent ==
          LT.sent (E.to_bytes initial) steps /\
        (run_bounded fuel write index initial commands).attempted == L.length steps /\
        L.length steps <= fuel /\
        ((run_bounded fuel write index initial commands).status == TransportFailed <==>
          not (LT.complete steps)) /\
        ((run_bounded fuel write index initial commands).status == ProtocolFailed <==>
          LT.complete steps /\ not (LT.successful steps)) /\
        ((run_bounded fuel write index initial commands).status == Finished <==>
          LT.successful steps /\ L.length commands <= fuel) /\
        ((run_bounded fuel write index initial commands).status == FuelExhausted <==>
          LT.successful steps /\ fuel < L.length commands))

let rec server_checked_commands (fuel:nat) (ready:gate) (write:writer) (index:nat)
  (initial:TLS.Types.bytes) (commands:list command) (steps:list LT.step) (terminal:status)
  : Tot prop (decreases steps) =
  match commands, steps with
  | [], [] -> terminal == Finished
  | _::_, [] ->
    if fuel = 0 then terminal == FuelExhausted
    else not (ready index) /\ terminal == NotReady
  | command::tail, step::rest ->
    fuel > 0 /\ ready index /\ server_command command step /\
    SZ.v step.LT.written == write index initial command.wire /\
    (if SZ.eq step.LT.written step.LT.response.ST.network_out_len then
       if step.LT.response.ST.status = ST.StepOk then
         server_checked_commands (fuel-1) ready write (index+1)
           (E.from_bytes (B.append (E.to_bytes initial)
             (CPI.output_prefix step.LT.network step.LT.written))) tail rest terminal
       else rest == [] /\ terminal == ProtocolFailed
     else rest == [] /\ terminal == TransportFailed)
  | _, _ -> False

let rec server_gates (ready:gate) (index:nat) (steps:list LT.step) : Tot prop (decreases steps) =
  match steps with
  | [] -> True
  | _::rest -> ready index /\ server_gates ready (index+1) rest

let checked_stop (fuel:nat) (ready:gate) (index:nat)
  (commands:list command) (steps:list LT.step) (terminal:status) : prop =
  (terminal == TransportFailed /\ not (LT.complete steps)) \/
  (terminal == ProtocolFailed /\ LT.complete steps /\ not (LT.successful steps)) \/
  (LT.successful steps /\
    ((L.length steps == L.length commands /\ terminal == Finished) \/
     (L.length steps < L.length commands /\
       ((L.length steps == fuel /\ terminal == FuelExhausted) \/
        (L.length steps < fuel /\ not (ready (index + L.length steps)) /\ terminal == NotReady)))))

val couple_checked (fuel:nat) (ready:gate) (write:writer) (index:nat)
  (initial:TLS.Types.bytes) (commands:list command) (steps:list LT.step) (terminal:status)
  : Lemma
      (requires server_packets (prefix (L.length steps) commands) steps /\
        server_policy write index initial steps /\ server_gates ready index steps /\
        LT.ordered steps /\ L.length steps <= fuel /\
        checked_stop fuel ready index commands steps terminal)
      (ensures server_checked_commands fuel ready write index initial commands steps terminal)
      (decreases steps)

val server_checked_journal (fuel:nat) (ready:gate) (write:writer) (index:nat)
  (initial:TLS.Types.bytes) (commands:list command) (steps:list LT.step) (terminal:status)
  : Lemma
      (requires server_checked_commands fuel ready write index initial commands steps terminal)
      (ensures
        E.to_bytes (run_checked fuel ready write index initial commands).sent ==
          LT.sent (E.to_bytes initial) steps /\
        (run_checked fuel ready write index initial commands).attempted == L.length steps /\
        (run_checked fuel ready write index initial commands).status == terminal /\
        L.length steps <= fuel /\
        (terminal == TransportFailed <==> not (LT.complete steps)) /\
        (terminal == ProtocolFailed <==> LT.complete steps /\ not (LT.successful steps)))
      (decreases steps)

val protected_command (limit:nat) (f:R.encoder) (epoch:Record.epoch)
  (alg:C.aead_alg) (sequence:nat) (traffic:C.secret)
  (step:LT.step) (msg:M.handshake_msg) (raw_sent raw_received:B.bytes)
  : Lemma
      (requires 16640 <= limit /\ R.realizes limit alg sequence f /\
        step.before.CS.cs_model.CS.model_record.CS.record_write ==
          R.traffic_state epoch alg sequence traffic /\
        not (CS.network_message_is_cleartext CL.Sent (M.TlsHandshake msg)) /\
        ST.legal_local_response step.before step.after step.response step.kind B.empty
          (CS.ConnNetworkEvent {CL.message_direction=CL.Sent; CL.message_value=M.TlsHandshake msg})
          raw_sent raw_received step.network step.application)
      (ensures server_command
        {wire=f (E.from_bytes (W.serialize_handshake msg)) (E.encode traffic); successful=true}
        step)

let packet_command (alg:C.aead_alg) (sequence:nat) (traffic:C.secret)
  (msg:M.handshake_msg) : GTot command =
  {wire=E.from_bytes (R.packet alg sequence traffic (W.serialize_handshake msg)); successful=true}

val packet_matches (epoch:Record.epoch) (alg:C.aead_alg) (sequence:nat)
  (traffic:C.secret) (step:LT.step) (msg:M.handshake_msg) (raw_sent raw_received:B.bytes)
  : Lemma
      (requires
        step.before.CS.cs_model.CS.model_record.CS.record_write ==
          R.traffic_state epoch alg sequence traffic /\
        not (CS.network_message_is_cleartext CL.Sent (M.TlsHandshake msg)) /\
        ST.legal_local_response step.before step.after step.response step.kind B.empty
          (CS.ConnNetworkEvent {CL.message_direction=CL.Sent; CL.message_value=M.TlsHandshake msg})
          raw_sent raw_received step.network step.application)
      (ensures server_command (packet_command alg sequence traffic msg) step)

val empty_matches (step:LT.step)
  : Lemma
      (requires step.response.ST.network_out_len == 0sz)
      (ensures server_command
        {wire=[]; successful=(step.response.ST.status = ST.StepOk)} step)
