module Atlas.KeySchedule.PeerTransport

module B = TLS13.Bytes
module CH = TLS13.Impl.Client.HandshakeTrace
module HT = TLS13.Impl.Server.HandshakeTrace
module LT = TLS13.Impl.Server.LocalTrace
module CPI = Common.ProtocolImplementation
module History = Common.TCP.History
module Prefix = Atlas.KeySchedule.ClientFlightTransport
module Receive = Atlas.KeySchedule.ServerClientHello
module Public = Atlas.KeySchedule.PeerPublicClientHello
module L = FStar.List.Tot
module Seq = FStar.Seq
module CS = TLS13.Spec.StateMachine
module RT = TLS13.Crypto.RandomTrace

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

noeq type turn =
  | Client: step:CH.step -> turn
  | Server: step:HT.step -> turn

let rec client_steps (turns:list turn) : Tot (list CH.step) (decreases turns) =
  match turns with
  | [] -> []
  | Client step::rest -> step::client_steps rest
  | Server _::rest -> client_steps rest

let rec server_steps (turns:list turn) : Tot (list HT.step) (decreases turns) =
  match turns with
  | [] -> []
  | Client _::rest -> server_steps rest
  | Server step::rest -> step::server_steps rest

let rec admissible (client_sent server_sent client_received server_received:B.bytes)
  (turns:list turn) : GTot prop (decreases turns) =
  match turns with
  | [] -> True
  | Client step::rest ->
    CH.step_reads_from client_received step.action /\
    History.bytes_exact_prefix (CH.step_received client_received step.action) server_sent /\
    admissible (CH.step_sent client_sent step.action) server_sent
      (CH.step_received client_received step.action) server_received rest
  | Server step::rest ->
    HT.step_reads_from server_received step.action /\
    History.bytes_exact_prefix (HT.step_received server_received step.action) client_sent /\
    admissible client_sent (HT.step_sent server_sent step.action)
      client_received (HT.step_received server_received step.action) rest

private let reflexive (bytes:B.bytes) : Lemma (History.bytes_exact_prefix bytes bytes) =
  Seq.lemma_eq_intro bytes (Seq.slice bytes 0 (B.length bytes))

private let append_extends (initial extra:B.bytes)
  : Lemma (History.bytes_exact_prefix initial (B.append initial extra)) =
  Seq.lemma_eq_intro initial (Seq.slice (B.append initial extra) 0 (B.length initial))

private let client_write_extends (initial:B.bytes) (action:CH.action)
  : Lemma (History.bytes_exact_prefix initial (CH.step_sent initial action)) =
  match action with
  | CH.Local result network _ ->
    if result.ready_local_processed then append_extends initial (CPI.output_prefix network result.ready_local_written)
    else reflexive initial
  | _ -> reflexive initial

private let rec local_write_extends (initial:B.bytes) (steps:list LT.step)
  : Lemma (ensures History.bytes_exact_prefix initial (LT.sent initial steps)) (decreases steps) =
  match steps with
  | [] -> reflexive initial
  | step::rest ->
    let next = B.append initial (CPI.output_prefix step.network step.written) in
    append_extends initial (CPI.output_prefix step.network step.written);
    local_write_extends next rest;
    Prefix.prefix_transitive initial next (LT.sent next rest)

private let server_write_extends (initial:B.bytes) (action:HT.action)
  : Lemma (History.bytes_exact_prefix initial (HT.step_sent initial action)) =
  match action with
  | HT.Local _ steps -> local_write_extends initial steps
  | HT.Flight _ _ output -> append_extends initial (CPI.output_prefix output.network output.written)
  | _ -> reflexive initial

let rec streams (client_sent server_sent client_received server_received:B.bytes) (turns:list turn)
  : Lemma
      (requires admissible client_sent server_sent client_received server_received turns /\
        History.bytes_exact_prefix client_received server_sent /\
        History.bytes_exact_prefix server_received client_sent)
      (ensures
        CH.reads_from client_received (client_steps turns) /\
        HT.reads_from server_received (server_steps turns) /\
        History.bytes_exact_prefix (CH.received client_received (client_steps turns))
          (HT.sent server_sent (server_steps turns)) /\
        History.bytes_exact_prefix (HT.received server_received (server_steps turns))
          (CH.sent client_sent (client_steps turns)))
      (decreases turns)
  =
  match turns with
  | [] -> ()
  | Client step::rest ->
    client_write_extends client_sent step.action;
    Prefix.prefix_transitive server_received client_sent (CH.step_sent client_sent step.action);
    streams (CH.step_sent client_sent step.action) server_sent
      (CH.step_received client_received step.action) server_received rest
  | Server step::rest ->
    server_write_extends server_sent step.action;
    Prefix.prefix_transitive client_received server_sent (HT.step_sent server_sent step.action);
    streams client_sent (HT.step_sent server_sent step.action)
      client_received (HT.step_received server_received step.action) rest

let public_streams (r:Public.execution) (turns:list turn)
  : Lemma
      (requires r.client_steps == client_steps turns /\ r.server_steps == server_steps turns /\
        admissible B.empty B.empty B.empty B.empty turns)
      (ensures CH.reads_from B.empty r.client_steps /\ HT.reads_from B.empty r.server_steps /\
        History.bytes_exact_prefix (CH.received B.empty r.client_steps) (HT.sent B.empty r.server_steps) /\
        History.bytes_exact_prefix (HT.received B.empty r.server_steps) (CH.sent B.empty r.client_steps))
  =
  reflexive B.empty;
  streams B.empty B.empty B.empty B.empty turns

let rec suffix (client_sent server_sent client_received server_received:B.bytes)
  (left right:list turn)
  : Lemma
      (requires admissible client_sent server_sent client_received server_received (L.append left right))
      (ensures admissible
        (CH.sent client_sent (client_steps left)) (HT.sent server_sent (server_steps left))
        (CH.received client_received (client_steps left)) (HT.received server_received (server_steps left)) right)
      (decreases left)
  =
  match left with
  | [] -> ()
  | Client step::rest ->
    suffix (CH.step_sent client_sent step.action) server_sent
      (CH.step_received client_received step.action) server_received rest right
  | Server step::rest ->
    suffix client_sent (HT.step_sent server_sent step.action)
      client_received (HT.step_received server_received step.action) rest right

let server_read_cut (left right:list turn) (step:HT.step)
  : Lemma
      (requires admissible B.empty B.empty B.empty B.empty (L.append left (Server step::right)) /\
        HT.Network? step.action)
      (ensures History.bytes_exact_prefix (Receive.received step) (CH.sent B.empty (client_steps left)))
  =
  suffix B.empty B.empty B.empty B.empty left (Server step::right);
  match step.action with
  | HT.Network _ _ _ _ _ -> ()
  | _ -> false_elim ()

let rec projections_append (left right:list turn)
  : Lemma
      (ensures
        client_steps (L.append left right) == L.append (client_steps left) (client_steps right) /\
        server_steps (L.append left right) == L.append (server_steps left) (server_steps right))
      (decreases left)
  =
  match left with
  | [] -> ()
  | _::rest -> projections_append rest right

let rec prefix (client_sent server_sent client_received server_received:B.bytes)
  (left right:list turn)
  : Lemma
      (requires admissible client_sent server_sent client_received server_received (L.append left right))
      (ensures admissible client_sent server_sent client_received server_received left)
      (decreases left)
  =
  match left with
  | [] -> ()
  | Client step::rest ->
    prefix (CH.step_sent client_sent step.action) server_sent
      (CH.step_received client_received step.action) server_received rest right
  | Server step::rest ->
    prefix client_sent (HT.step_sent server_sent step.action)
      client_received (HT.step_received server_received step.action) rest right

let rec client_writes_extend (initial:B.bytes) (steps:list CH.step)
  : Lemma (ensures History.bytes_exact_prefix initial (CH.sent initial steps)) (decreases steps)
  =
  match steps with
  | [] -> reflexive initial
  | step::rest ->
    let next = CH.step_sent initial step.action in
    client_write_extends initial step.action;
    client_writes_extend next rest;
    Prefix.prefix_transitive initial next (CH.sent next rest)

let rec server_cut (turns:list turn) (before:list HT.step) (step:HT.step) (after:list HT.step)
  : Ghost (list turn & list turn)
      (requires server_steps turns == L.append before (step::after))
      (ensures (fun (left,right) -> turns == L.append left (Server step::right) /\
        server_steps left == before /\ server_steps right == after))
      (decreases turns)
  =
  match turns with
  | [] -> false_elim ()
  | Client current::rest ->
    let left,right = server_cut rest before step after in
    Client current::left,right
  | Server current::rest ->
    (match before with
     | [] -> [],rest
     | _::tail ->
       let left,right = server_cut rest tail step after in
       Server current::left,right)

let rec client_follows_split (before after:CS.connection_state) (history final_history:RT.trace)
  (left right:list CH.step)
  : Ghost (CS.connection_state & RT.trace)
      (requires CH.follows before after history final_history (L.append left right))
      (ensures (fun (middle,midway) ->
        CH.follows before middle history midway left /\ CH.follows middle after midway final_history right))
      (decreases left)
  =
  match left with
  | [] -> before,history
  | first::rest ->
    client_follows_split first.after after first.final_history final_history rest right
