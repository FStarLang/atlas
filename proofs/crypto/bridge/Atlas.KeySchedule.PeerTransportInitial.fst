module Atlas.KeySchedule.PeerTransportInitial

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CH = TLS13.Impl.Client.HandshakeTrace
module HT = TLS13.Impl.Server.HandshakeTrace
module RT = TLS13.Crypto.RandomTrace
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module Public = Atlas.KeySchedule.PeerPublicClientHello
module Transport = Atlas.KeySchedule.PeerTransport
module Prefix = Atlas.KeySchedule.ClientFlightTransport
module Client = Atlas.KeySchedule.ClientInitialPrefix
module Server = Atlas.KeySchedule.ServerInitialPrefix
module Startup = Atlas.KeySchedule.ClientStartup
module Hello = Atlas.KeySchedule.ClientHelloPrefix
module Waiting = Atlas.KeySchedule.ClientServerHelloPrefix
module Frames = Atlas.KeySchedule.PeerInitialPrefix
module Receive = Atlas.KeySchedule.ServerClientHello
module History = Common.TCP.History
module ID = FStar.IndefiniteDescription
module L = FStar.List.Tot
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

private let empty_prefix (bytes:B.bytes) : Lemma (History.bytes_exact_prefix B.empty bytes) =
  Seq.lemma_eq_intro B.empty (Seq.slice bytes 0 0)

private let nonempty_fuel (fuel:nat) (after:CS.connection_state) (first:HT.step) (rest:list HT.step)
  (last:Workflow.handshake_status)
  : Lemma
      (requires Workflow.replay_status fuel after (first::rest) == Some last)
      (ensures fuel > 0)
  = ()

private let server_receive_fuel (identity secret:B.bytes) (r:Public.execution)
  (first probe receive:HT.step) (tail:list HT.step)
  : Lemma
      (requires Public.valid identity secret r /\ r.server_steps == first::probe::receive::tail)
      (ensures 2 <= r.server_fuel /\ Some? r.server_last)
  =
  match r.server_last with
  | None -> false_elim ()
  | Some last ->
    if r.server_fuel = 0 then false_elim ()
    else (
      Server.extract_startup identity secret (CS.initial r.server_config) r.server_after
        r.server_steps r.server_fuel last;
      nonempty_fuel (r.server_fuel-1) r.server_after probe (receive::tail) last
    )

private let client_cut_shape (first started send:CH.step) (tail left right:list CH.step)
  : Lemma
      (requires first::started::send::tail == L.append left right)
      (ensures (match left with
        | [] -> True
        | [_] -> left == [first]
        | [_;_] -> left == [first;started]
        | _::_::_::prefix -> left == first::started::send::prefix /\ tail == L.append prefix right))
  =
  match left with
  | [] | [_] | [_;_] -> ()
  | one::two::three::prefix ->
    assert (L.append (one::two::three::prefix) right == one::two::three::L.append prefix right)
      by (FStar.Tactics.trefl ())

private let silent_sends (first second:CH.step) (tail:list CH.step)
  : Lemma
      (requires CH.step_sent B.empty first.action == B.empty /\ CH.step_sent B.empty second.action == B.empty)
      (ensures CH.sent B.empty (first::second::tail) == CH.sent B.empty tail)
  =
  assert (CH.sent B.empty (first::second::tail) ==
    CH.sent (CH.step_sent (CH.step_sent B.empty first.action) second.action) tail)
    by (FStar.Tactics.trefl ())

private let client_prefix_bound (identity secret:B.bytes) (r:Public.execution)
  (first started send:CH.step) (tail left right:list CH.step)
  : Lemma
      (requires Public.valid identity secret r /\ not (Client.no_client_hello r.client_steps) /\
        r.client_steps == first::started::send::tail /\ r.client_steps == L.append left right /\
        CH.reads_from B.empty left /\ CH.received B.empty left == B.empty)
      (ensures History.bytes_exact_prefix (CH.sent B.empty left)
        (CH.step_sent send.before.cs_wire_log.raw_sent send.action))
  =
  client_cut_shape first started send tail left right;
  Client.public_hello_shape r.client_config r.client_after r.history r.final_history
    r.client_steps r.client_fuel r.client_status r.client_last;
  let remaining : pos = r.client_fuel-1 in
  let last = Some?.v r.client_last in
  Client.public_initial r.client_config r.client_after r.history r.final_history
    r.client_steps r.client_fuel r.client_status r.client_last;
  let draws = ID.indefinite_description_ghost RT.trace
    (Startup.outcome (CS.initial r.client_config) r.client_after r.history r.final_history
      first (started::send::tail) r.client_fuel last) in
  assert (Startup.selected (CS.initial r.client_config) send.before draws);
  Startup.selected_frame (CS.initial r.client_config) send.before draws;
  assert (CH.step_sent B.empty first.action == B.empty /\ CH.step_sent B.empty started.action == B.empty);
  assert (Hello.receipt 20000 send.before r.client_after send.history r.final_history
    (send::tail) remaining last);
  let sent = CH.step_sent B.empty send.action in
  match left with
  | [] -> empty_prefix sent
  | [_] -> empty_prefix sent
  | [_;_] ->
    silent_sends first started [];
    empty_prefix sent
  | _::_::_::prefix ->
    assert (left == first::started::send::prefix);
    let middle,midway = Transport.client_follows_split send.after r.client_after
      send.final_history r.final_history prefix right in
    Frames.client_read_frame B.empty first (started::send::prefix);
    Frames.client_read_frame B.empty started (send::prefix);
    Frames.client_read_frame B.empty send prefix;
    assert (Waiting.pending send.after /\ send.after.cs_wire_log.raw_received == B.empty);
    empty_prefix B.empty;
    Waiting.empty_prefix send.after middle send.final_history midway B.empty sent prefix;
    silent_sends first started (send::prefix);
    Transport.client_writes_extend sent []

let causal (identity secret:B.bytes) (r:Public.execution) (turns:list Transport.turn)
  : Lemma
      (requires Public.valid identity secret r /\
        r.client_steps == Transport.client_steps turns /\ r.server_steps == Transport.server_steps turns /\
        Transport.admissible B.empty B.empty B.empty B.empty turns)
      (ensures Public.causal r)
  =
  Transport.public_streams r turns;
  match r.client_steps, r.server_steps with
  | first::started::send::tail, server_start::probe::receive::server_tail ->
    assert (L.append [server_start;probe] (receive::server_tail) == server_start::probe::receive::server_tail)
      by (FStar.Tactics.trefl ());
    server_receive_fuel identity secret r server_start probe receive server_tail;
    Server.public_receive_shape r.server_config identity secret r.server_after r.server_steps r.server_draws
      r.server_fuel r.server_status r.server_last;
    let left,right = Transport.server_cut turns [server_start;probe] receive server_tail in
    Transport.projections_append left (Transport.Server receive::right);
    Transport.prefix B.empty B.empty B.empty B.empty left (Transport.Server receive::right);
    empty_prefix B.empty;
    Transport.streams B.empty B.empty B.empty B.empty left;
    Transport.server_read_cut left right receive;
    Frames.server_silent_frame B.empty server_start [probe];
    Frames.server_silent_frame B.empty probe [];
    assert (HT.sent B.empty (Transport.server_steps left) == B.empty);
    assert (CH.received B.empty (Transport.client_steps left) == B.empty);
    if Client.no_client_hello r.client_steps then (
      Client.public_no_hello r.client_config r.client_after r.history r.final_history
        r.client_steps r.client_fuel r.client_status r.client_last;
      CH.sent_append B.empty (Transport.client_steps left) (Transport.client_steps right);
      Transport.client_writes_extend (CH.sent B.empty (Transport.client_steps left)) (Transport.client_steps right);
      Prefix.prefix_transitive (Receive.received receive) (CH.sent B.empty (Transport.client_steps left)) B.empty;
      empty_prefix (CH.step_sent send.CH.before.cs_wire_log.raw_sent send.CH.action);
      Prefix.prefix_transitive (Receive.received receive) B.empty
        (CH.step_sent send.CH.before.cs_wire_log.raw_sent send.CH.action)
    ) else (
      client_prefix_bound identity secret r first started send tail
        (Transport.client_steps left) (Transport.client_steps right);
      Prefix.prefix_transitive (Receive.received receive) (CH.sent B.empty (Transport.client_steps left))
        (CH.step_sent send.CH.before.cs_wire_log.raw_sent send.CH.action)
    )
  | _, _ -> ()
