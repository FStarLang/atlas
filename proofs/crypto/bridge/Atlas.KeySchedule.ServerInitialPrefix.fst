module Atlas.KeySchedule.ServerInitialPrefix

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module HT = TLS13.Impl.Server.HandshakeTrace
module RT = TLS13.Crypto.RandomTrace
module Workflow = TLS13.Impl.Server.Driver.BufferedWorkflow
module Accept = TLS13.Impl.Server.Driver.BufferedAccept
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module Hello = Atlas.KeySchedule.ServerClientHelloPrefix
module Clear = Atlas.KeySchedule.CleartextWire
module History = Common.TCP.History
module CH = TLS13.Wire.Generated.ClientHello
module M = TLS13.Messages
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let initial (config:CS.connection_config{
    config.config_role == CS.ServerEndpoint /\ Some? config.config_server})
  : Lemma (CM.can_start_server (CS.initial config))
  = ()

let startup (identity secret:B.bytes) (before after:CS.connection_state)
  (steps:list HT.step) (fuel:nat) (last:Workflow.handshake_status) : GTot prop =
  if fuel = 0 then steps == [] /\ after == before /\ last == Workflow.HandshakeExhausted
  else match steps with
  | first::rest ->
    first.before == before /\ first.action == HT.StartServer /\
    first.after == CM.started_server_state before /\
    Hello.pending first.after /\ HT.step_draws first.action == [] /\
    HT.draws steps == HT.draws rest /\
    HT.follows identity secret first.after after rest /\
    (if fuel > 0 then Workflow.replay_status (fuel-1) after rest == Some last else False)
  | [] -> False

let extract_startup (identity secret:B.bytes) (before after:CS.connection_state)
  (steps:list HT.step) (fuel:nat) (last:Workflow.handshake_status)
  : Lemma
      (requires HT.follows identity secret before after steps /\
        Workflow.startup_shape fuel steps /\ Workflow.replay_status fuel after steps == Some last)
      (ensures startup identity secret before after steps fuel last)
  =
  if fuel = 0 then ()
  else match steps with
  | first::rest ->
    assert (HT.valid identity secret first);
    assert (CM.can_start_server before)
  | [] -> false_elim ()

let receipt (hello:CH.clientHello) (identity secret:B.bytes)
  (before after:CS.connection_state) (steps:list HT.step)
  (fuel:nat) (last:Workflow.handshake_status) : GTot prop =
  startup identity secret before after steps fuel last /\
  (if fuel = 0 then True
   else match steps with
   | first::rest -> Hello.receipt hello identity secret first.after after rest (fuel-1) last
   | [] -> False)

let extract (hello:CH.clientHello{Clear.profile (M.ClientHello hello)}) (identity secret:B.bytes)
  (before after:CS.connection_state) (steps:list HT.step) (received:B.bytes)
  (fuel:nat) (last:Workflow.handshake_status) (tail:B.bytes)
  : Lemma
      (requires HT.follows identity secret before after steps /\ HT.reads_from received steps /\
        Workflow.startup_shape fuel steps /\ Workflow.replay_status fuel after steps == Some last /\
        History.bytes_exact_prefix (HT.received received steps)
          (B.append (CM.started_server_state before).cs_wire_log.raw_received
            (B.append (Clear.packet (M.ClientHello hello)) tail)))
      (ensures receipt hello identity secret before after steps fuel last)
  =
  if fuel = 0 then extract_startup identity secret before after steps fuel last
  else
  let remaining : nat = fuel-1 in
  extract_startup identity secret before after steps fuel last;
  match steps with
  | first::rest ->
    Hello.extract hello identity secret first.after after rest received remaining last tail
  | [] -> false_elim ()

let public_initial (config:CS.connection_config{
    config.config_role == CS.ServerEndpoint /\ Some? config.config_server})
  (hello:CH.clientHello{Clear.profile (M.ClientHello hello)}) (identity secret:B.bytes)
  (after:CS.connection_state) (steps:list HT.step) (draws:RT.trace)
  (fuel:nat) (status:Accept.accept_status) (last:option Workflow.handshake_status) (tail:B.bytes)
  : Lemma
      (requires Accept.execution (CS.initial config) after identity secret fuel status last steps draws /\
        HT.reads_from B.empty steps /\
        History.bytes_exact_prefix (HT.received B.empty steps)
          (B.append (CM.started_server_state (CS.initial config)).cs_wire_log.raw_received
            (B.append (Clear.packet (M.ClientHello hello)) tail)))
      (ensures
        (match last with
         | None -> steps == [] /\ draws == [] /\ after == CS.initial config /\
             (status == Accept.BufferedAcceptListenFailed \/ status == Accept.BufferedAcceptTransportFailed)
         | Some inner ->
           status == Accept.handshake_status inner /\
           receipt hello identity secret (CS.initial config) after steps fuel inner))
  =
  initial config;
  match last with
  | None -> ()
  | Some inner -> extract hello identity secret (CS.initial config) after steps B.empty fuel inner tail

let public_empty (config:CS.connection_config{config.config_role == CS.ServerEndpoint})
  (identity secret:B.bytes) (after:CS.connection_state) (steps:list HT.step) (draws:RT.trace)
  (fuel:nat) (status:Accept.accept_status) (last:option Workflow.handshake_status)
  : Lemma
      (requires Accept.execution (CS.initial config) after identity secret fuel status last steps draws /\
        HT.reads_from B.empty steps /\ History.bytes_exact_prefix (HT.received B.empty steps) B.empty)
      (ensures draws == [] /\ HT.sent B.empty steps == B.empty /\
        (match last with
         | None -> steps == [] /\ after == CS.initial config /\
             (status == Accept.BufferedAcceptListenFailed \/ status == Accept.BufferedAcceptTransportFailed)
         | Some inner -> inner == Workflow.HandshakeExhausted /\ status == Accept.BufferedAcceptExhausted /\
             (if fuel = 0 then steps == [] /\ after == CS.initial config
              else after == CM.started_server_state (CS.initial config))))
  =
  match last with
  | None -> ()
  | Some inner ->
    if fuel = 0 then ()
    else
    let remaining : nat = fuel-1 in
    extract_startup identity secret (CS.initial config) after steps fuel inner;
    match steps with
    | first::rest ->
      Seq.lemma_eq_intro (B.append B.empty B.empty) B.empty;
      Seq.lemma_eq_elim (B.append B.empty B.empty) B.empty;
      assert (first.after.cs_wire_log.raw_sent == B.empty /\ first.after.cs_wire_log.raw_received == B.empty);
      Hello.empty_stream identity secret first.after after rest B.empty remaining inner
    | [] -> false_elim ()

let public_early (config:CS.connection_config{config.config_role == CS.ServerEndpoint})
  (identity secret:B.bytes) (after:CS.connection_state) (steps:list HT.step) (draws:RT.trace)
  (fuel:nat) (status:Accept.accept_status) (last:option Workflow.handshake_status)
  : Lemma
      (requires Accept.execution (CS.initial config) after identity secret fuel status last steps draws /\
        (last == None \/ fuel <= 1))
      (ensures draws == [] /\ HT.sent B.empty steps == B.empty /\
        HT.received B.empty steps == B.empty /\
        (match last with
         | None -> steps == [] /\ after == CS.initial config /\
             (status == Accept.BufferedAcceptListenFailed \/ status == Accept.BufferedAcceptTransportFailed)
         | Some inner -> inner == Workflow.HandshakeExhausted /\ status == Accept.BufferedAcceptExhausted /\
             (if fuel = 0 then steps == [] /\ after == CS.initial config
              else after == CM.started_server_state (CS.initial config))))
  =
  (match last with
   | None -> ()
   | Some inner ->
     if fuel = 0 then assert (steps == [])
     else match steps with
     | first::rest ->
       assert (first.action == HT.StartServer);
       assert (rest == [])
     | [] -> false_elim ());
  assert (HT.reads_from B.empty steps /\ HT.received B.empty steps == B.empty);
  Seq.lemma_eq_intro B.empty (Seq.slice B.empty 0 0);
  public_empty config identity secret after steps draws fuel status last

let receive_shape (steps:list HT.step) : prop =
  match steps with
  | first::probe::network::_ ->
    first.action == HT.StartServer /\ probe.action == HT.Local BL.LocalNotReady [] /\ HT.Network? network.action
  | _ -> False

let public_receive_shape (config:CS.connection_config{config.config_role == CS.ServerEndpoint})
  (identity secret:B.bytes) (after:CS.connection_state) (steps:list HT.step) (draws:RT.trace)
  (fuel:nat{2 <= fuel}) (status:Accept.accept_status) (last:option Workflow.handshake_status)
  : Lemma
      (requires Accept.execution (CS.initial config) after identity secret fuel status last steps draws /\ Some? last)
      (ensures receive_shape steps)
  =
  let remaining : pos = fuel-1 in
  let inner = Some?.v last in
  extract_startup identity secret (CS.initial config) after steps fuel inner;
  match steps with
  | first::rest ->
    (match rest with
     | probe::tail ->
       Hello.first_probe identity secret first.after after probe tail remaining inner;
       (match tail with
        | network::_ -> assert (HT.Network? network.action)
        | [] -> false_elim ())
     | [] -> false_elim ())
  | [] -> false_elim ()
