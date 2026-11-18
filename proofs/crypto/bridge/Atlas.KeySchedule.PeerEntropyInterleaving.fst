module Atlas.KeySchedule.PeerEntropyInterleaving

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CH = TLS13.Impl.Client.HandshakeTrace
module HT = TLS13.Impl.Server.HandshakeTrace
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BS = Common.BufferedStream
module RT = TLS13.Crypto.RandomTrace
module W = TLS13.Wire.Spec
module Public = Atlas.KeySchedule.PeerPublicClientHello
module Transport = Atlas.KeySchedule.PeerTransport
module Causal = Atlas.KeySchedule.PeerTransportInitial
module Entropy = Atlas.KeySchedule.ClientEntropyPrefix
module Initial = Atlas.KeySchedule.ServerInitialPrefix
module ClientTransport = Atlas.KeySchedule.ClientHelloTransport
module Receive = Atlas.KeySchedule.ServerClientHello
module Peer = Atlas.KeySchedule.PeerHandshakeProgram
module History = Common.TCP.History
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

private let rec suffix (prefix extra:RT.trace)
  : Lemma (ensures snd (L.splitAt (L.length prefix) (L.append prefix extra)) == extra) (decreases prefix)
  = match prefix with | [] -> () | _::rest -> suffix rest extra

private let rec silent (steps:list CH.step)
  : Lemma (requires Entropy.silent steps) (ensures client_draws steps == []) (decreases steps)
  =
  match steps with
  | [] -> ()
  | first::rest ->
    LP.append_l_nil first.history;
    suffix first.history [];
    silent rest

private let rec silent_suffix (left right:list CH.step)
  : Lemma (requires Entropy.silent (L.append left right)) (ensures Entropy.silent right) (decreases left)
  = match left with | [] -> () | _::rest -> silent_suffix rest right

private let empty_append (left right:RT.trace)
  : Lemma (requires L.append left right == []) (ensures left == [] /\ right == [])
  = match left with | [] -> () | _::_ -> false_elim ()

private let rec server_only (turns:list Transport.turn)
  : Lemma
      (requires Entropy.silent (Transport.client_steps turns))
      (ensures draws turns == HT.draws (Transport.server_steps turns))
      (decreases turns)
  =
  match turns with
  | [] -> ()
  | Transport.Client first::rest ->
    LP.append_l_nil first.history;
    suffix first.history [];
    server_only rest
  | Transport.Server _::rest -> server_only rest

private let rec client_only (turns:list Transport.turn)
  : Lemma
      (requires HT.draws (Transport.server_steps turns) == [])
      (ensures draws turns == client_draws (Transport.client_steps turns))
      (decreases turns)
  =
  match turns with
  | [] -> ()
  | Transport.Client _::rest -> client_only rest
  | Transport.Server first::rest ->
    empty_append (HT.step_draws first.action) (HT.draws (Transport.server_steps rest));
    client_only rest

private let rec client_append (left right:list CH.step)
  : Lemma
      (ensures client_draws (L.append left right) == L.append (client_draws left) (client_draws right))
      (decreases left)
  =
  match left with
  | [] -> ()
  | first::rest ->
    client_append rest right;
    LP.append_assoc (client_step first) (client_draws rest) (client_draws right)

private let rec append (left right:list Transport.turn)
  : Lemma (ensures draws (L.append left right) == L.append (draws left) (draws right)) (decreases left)
  =
  match left with
  | [] -> ()
  | Transport.Client first::rest ->
    append rest right;
    LP.append_assoc (client_step first) (draws rest) (draws right)
  | Transport.Server first::rest ->
    append rest right;
    LP.append_assoc (HT.step_draws first.action) (draws rest) (draws right)

private let client_complete (identity secret:B.bytes) (r:Public.execution)
  : Lemma
      (requires Public.valid identity secret r)
      (ensures r.final_history == L.append r.history (client_draws r.client_steps) /\
        (match r.client_steps with | [] -> True | _::rest -> Entropy.silent rest))
  =
  let startup = Entropy.actual identity secret r in
  match startup with
  | None -> LP.append_l_nil r.history
  | Some start ->
    (match r.client_steps with
     | first::rest ->
       suffix r.history start.draws;
       silent rest;
       LP.append_l_nil start.draws
     | [] -> false_elim ())

private let received_nonempty (identity secret:B.bytes)
  (config:CS.connection_config{config.config_role == CS.ServerEndpoint}) (step:HT.step)
  : Lemma
      (requires HT.valid identity secret step /\ step.before == CM.started_server_state (CS.initial config) /\
        (match step.action with | HT.Network _ _ _ _ result -> BS.DriveYield? result.completed_drive_outcome | _ -> False))
      (ensures B.length (Receive.received step) > 0)
  =
  ClientTransport.started_initial config;
  Receive.input_history identity secret step;
  match step.action with
  | HT.Network _ _ _ _ result ->
    (match result.completed_drive_outcome with
     | BS.DriveYield input _ _ _ ->
       if B.length (Receive.received step) = 0 then (
         assert (B.length (BN.result_input input) == 0);
         assert (W.record_prefix_incomplete (BN.result_input input));
         false_elim ()
       )
     | _ -> false_elim ())
  | _ -> false_elim ()

private let accepted (identity secret:B.bytes) (r:Public.execution) (turns:list Transport.turn) (startup:RT.trace)
  : Lemma
      (requires Public.valid identity secret r /\ Public.receipt identity secret r (Public.ClientHelloAccepted startup) /\
        r.client_steps == Transport.client_steps turns /\ r.server_steps == Transport.server_steps turns /\
        Transport.admissible B.empty B.empty B.empty B.empty turns /\
        (match r.client_steps with | [] -> False | _::rest -> Entropy.silent rest))
      (ensures draws turns == L.append (client_draws r.client_steps) r.server_draws)
  =
  Initial.public_receive_shape r.server_config identity secret r.server_after r.server_steps r.server_draws
    r.server_fuel r.server_status r.server_last;
  match r.server_steps with
  | start::probe::receive::tail ->
    assert (L.append [start;probe] (receive::tail) == start::probe::receive::tail)
      by (FStar.Tactics.trefl ());
    let left,right = Transport.server_cut turns [start;probe] receive tail in
    Transport.projections_append left (Transport.Server receive::right);
    Transport.server_read_cut left right receive;
    received_nonempty identity secret r.server_config receive;
    assert (~(Transport.client_steps left == []));
    (match Transport.client_steps left, r.client_steps with
     | first::prefix, _::rest ->
       assert (rest == L.append prefix (Transport.client_steps right));
       silent_suffix prefix (Transport.client_steps right)
     | _,_ -> false_elim ());
    assert (HT.step_draws start.action == [] /\ HT.step_draws probe.action == []);
    assert (HT.draws [start;probe] == [])
      by (FStar.Tactics.norm [delta_only [`%HT.draws; `%L.append]; iota; zeta]; FStar.Tactics.smt ());
    client_only left;
    server_only right;
    silent (Transport.client_steps right);
    client_append (Transport.client_steps left) (Transport.client_steps right);
    LP.append_l_nil (client_draws (Transport.client_steps left));
    append left (Transport.Server receive::right)
  | _ -> false_elim ()

let actual identity secret r turns =
  Causal.causal identity secret r turns;
  client_complete identity secret r;
  let kind = Public.classify identity secret r in
  (match kind with
   | Public.ClientHelloAccepted startup -> accepted identity secret r turns startup
   | _ ->
     assert (r.server_draws == [] /\ HT.draws r.server_steps == []);
     client_only turns;
     LP.append_l_nil (client_draws r.client_steps));
  LP.append_assoc r.history (client_draws r.client_steps) r.server_draws;
  Peer.whole_history_recorded identity secret r (draws turns)
