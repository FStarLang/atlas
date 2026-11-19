module Atlas.KeySchedule.ClientHelloOnlyReplay

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module DS = TLS13.Impl.Client.Driver.State
module Pair = Atlas.KeySchedule.PairedHandshakeFrontend
module Stop = Atlas.KeySchedule.ClientServerHelloStopReplay
module Empty = Atlas.KeySchedule.ClientEmptyServerReplay
module Client = Atlas.KeySchedule.ClientHandshakeReplay
module Run = Atlas.KeySchedule.ClientReceiveController
module Read = Atlas.KeySchedule.ReadReplay
module Write = Atlas.KeySchedule.WriteReplay
module E = Atlas.KeySchedule.Encoding
module History = Common.TCP.History
module Seq = FStar.Seq
module L = FStar.List.Tot
module Wire = Atlas.KeySchedule.ClientServerHelloWire
module Prefix = Atlas.KeySchedule.ClientHelloSendReplay
module R = TLS13.Record.Spec

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let exhausted_source (sent:TLS.Types.bytes) (read:Read.reader)
  : Lemma
      (requires Stop.causal sent read)
      (ensures forall index pending. read index sent pending == [])
  =
  Seq.lemma_eq_intro (E.to_bytes sent) (Seq.slice (E.to_bytes sent) 0 (L.length sent));
  let one (index:nat) (pending:TLS.Types.bytes)
    : Lemma (read index sent pending == []) =
    assert (History.bytes_exact_prefix (E.to_bytes (Write.extend sent (read index sent pending)))
      (E.to_bytes sent));
    match read index sent pending with
    | [] -> ()
    | _::_ -> false_elim () in
  FStar.Classical.forall_intro (fun index -> FStar.Classical.forall_intro (one index))

let awaiting_flight (plan:Pair.client_plan) (sent:TLS.Types.bytes) (before:Run.state)
  (fuel:nat) (client server:TLS.Secrets.secret)
  : Lemma
      (requires Read.realizes plan.more /\ before.pending == [] /\
        before.public.metadata.control == CS.ControlHandshaking CS.HsServerHelloReceived /\
        (forall i. plan.reader sent i before.received [] == []))
      (ensures (
        let result = Client.run fuel plan.hostname plan.certificate plan.signature plan.more
          (plan.reader sent) plan.decoders plan.finished plan.authenticate plan.output plan.write plan.write_index
          plan.initial before client server in
        result.output.status == DS.DriverWorkflowExhausted /\ result.output.sent == plan.initial /\
        result.receiving.final_state.received == before.received))
  =
  Empty.no_input fuel plan.more (plan.reader sent) before.read_index before.received

let after_hello (plan:Pair.client_plan) (sent:TLS.Types.bytes) (before:Run.state)
  (fuel:nat) (client server:TLS.Secrets.secret)
  : Lemma
      (requires Read.realizes plan.more /\ before.pending == [] /\
        before.public.metadata.control == CS.ControlHandshaking CS.HsServerHelloReceived /\
        (forall i. plan.reader sent i before.received [] == []))
      (ensures (
        let result = Client.from_honest_hello fuel plan.hostname plan.certificate plan.signature plan.more
          (plan.reader sent) plan.decoders plan.finished plan.authenticate plan.output plan.write plan.write_index
          plan.initial before client server in
        result.output.status == DS.DriverWorkflowExhausted /\ result.output.sent == plan.initial /\
        result.receiving.final_state.received == before.received))
  =
  if fuel < 3 then ()
  else (
    let derived = Client.derived before in
    let installed = Client.installed derived.public derived.authentication derived.received derived.pending
      derived.read_index in
    awaiting_flight plan sent installed (fuel-3) client server
  )

let received (plan:Pair.client_plan) (sent:TLS.Types.bytes)
  : Lemma
      (requires Stop.causal sent (plan.reader sent) /\ plan.packet == sent /\
        plan.before.received == plan.before.pending /\
        History.bytes_exact_prefix (E.to_bytes plan.before.received) (E.to_bytes sent) /\
        (Stop.reception plan sent).outcome == Run.Proceed)
      (ensures (Stop.reception plan sent).next.pending == [] /\
        (Stop.reception plan sent).next.received == sent /\
        (Stop.reception plan sent).next.public.metadata.control ==
          CS.ControlHandshaking CS.HsServerHelloReceived)
  =
  Stop.input_prefix plan.fuel plan.more (plan.reader sent) plan.before.read_index
    sent plan.before.received plan.before.pending;
  let input = Read.run plan.fuel plan.more (plan.reader sent) plan.before.read_index
    plan.before.received plan.before.pending in
  E.bytes_roundtrip sent;
  E.bytes_roundtrip input.pending;
  assert (input.pending == sent);
  Seq.lemma_eq_intro
    (Common.BufferedTCP.drop (E.to_bytes input.pending) (L.length plan.packet)) (E.to_bytes []);
  Seq.lemma_eq_elim
    (Common.BufferedTCP.drop (E.to_bytes input.pending) (L.length plan.packet)) (E.to_bytes []);
  E.bytes_roundtrip []

let key_independent (plan:Pair.client_plan) (sent:TLS.Types.bytes)
  (client server other_client other_server:TLS.Secrets.secret)
  : Lemma
      (requires Read.realizes plan.more /\ Stop.causal sent (plan.reader sent) /\ plan.packet == sent /\
        plan.before.received == plan.before.pending /\
        History.bytes_exact_prefix (E.to_bytes plan.before.received) (E.to_bytes sent))
      (ensures Pair.observe plan sent client server == Pair.observe plan sent other_client other_server)
  =
  if Stop.stopped plan sent then Stop.key_independent plan sent client server other_client other_server
  else (
    received plan sent;
    exhausted_source sent (plan.reader sent);
    after_hello plan sent (Stop.reception plan sent).next (plan.fuel-1) client server;
    after_hello plan sent (Stop.reception plan sent).next (plan.fuel-1) other_client other_server
  )

let unprotected (plan:Pair.client_plan) (sent:TLS.Types.bytes)
  (hello:TLS13.Wire.Generated.ServerHello.serverHello{Wire.profile hello}) (state:R.direction_state)
  (client server other_client other_server:TLS.Secrets.secret)
  : Lemma
      (requires Read.realizes plan.more /\ Stop.causal sent (plan.reader sent) /\
        plan.packet == E.from_bytes (Wire.packet hello) /\
        plan.before.received == plan.before.pending /\
        History.bytes_exact_prefix (E.to_bytes plan.before.received) (E.to_bytes sent) /\
        History.bytes_exact_prefix (E.to_bytes sent) (Wire.packet hello))
      (ensures Pair.observe plan sent client server == Pair.observe plan sent other_client other_server)
  =
  if L.length sent < B.length (Wire.packet hello) then (
    Stop.partial plan sent hello state client server;
    Stop.key_independent plan sent client server other_client other_server
  ) else (
    Seq.lemma_eq_intro (E.to_bytes sent) (Wire.packet hello);
    Seq.lemma_eq_elim (E.to_bytes sent) (Wire.packet hello);
    E.bytes_roundtrip sent;
    key_independent plan sent client server other_client other_server
  )

let stopped_stage (plan:Pair.client_plan) (sent:TLS.Types.bytes) (prefix:Prefix.result) : Pair.stage =
  Pair.Stopped (Pair.observe_prefix plan sent prefix (TLS.Secrets.zeros 256) (TLS.Secrets.zeros 256))

let stopped_stage_actual (plan:Pair.client_plan) (sent:TLS.Types.bytes) (prefix:Prefix.result)
  (hello:TLS13.Wire.Generated.ServerHello.serverHello{Wire.profile hello}) (state:R.direction_state)
  (client server:TLS.Secrets.secret)
  : Lemma
      (requires Read.realizes plan.more /\ Stop.causal sent (plan.reader sent) /\
        plan.packet == E.from_bytes (Wire.packet hello) /\
        History.bytes_exact_prefix (E.to_bytes sent) (Wire.packet hello))
      (ensures stopped_stage plan sent prefix == Pair.Stopped (Pair.observe_prefix plan sent prefix client server))
  =
  match prefix with
  | Prefix.Stopped _ _ -> ()
  | Prefix.Sent written remaining ->
    Seq.lemma_eq_intro (E.to_bytes []) (Seq.slice (E.to_bytes sent) 0 0);
    unprotected (Pair.after_client_hello plan written remaining) sent hello state
      (TLS.Secrets.zeros 256) (TLS.Secrets.zeros 256) client server
