module TLS13.Impl.Client.StartTrace

module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module HL = TLS13.Impl.Handle.Local
module LH = TLS13.Impl.ConnectionState.LocalHandshake
module CM = TLS13.Impl.ConnectionState.Model
module SP = TLS13.Impl.Client.StartPreservation
module RT = TLS13.Crypto.RandomTrace
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module ID = FStar.IndefiniteDescription

#set-options "--z3rlimit 10 --fuel 3 --ifuel 1"

let unchanged (before after:CS.connection_state) (history:RT.trace)
  : Lemma
      (requires SP.same_start before after)
      (ensures traced before after history history)
=
  LP.append_l_nil history;
  assert (source before after [])

let local (before after:CS.connection_state) (kind:CT.local_event_kind)
  (resp:CT.client_response) (history final_history:RT.trace)
  : Lemma
      (requires HL.local_event_trace history before after kind resp final_history /\
        (kind <> CT.LocalStartHandshake ==> SP.same_start before after))
      (ensures traced before after history final_history)
=
  if kind = CT.LocalStartHandshake then
    let draws = ID.indefinite_description_ghost RT.trace (fun draws ->
      final_history == L.append history draws /\ HL.startup_response before after resp draws) in
    if resp.status = CT.StepOk then (
      let start = ID.indefinite_description_ghost CS.handshake_start (fun start ->
        after == CM.started_handshake_state before start /\
        draws == LH.start_draws start /\ LH.successful_draws draws) in
      LP.append_l_nil draws;
      assert (draws == L.append [] (L.append (LH.start_draws start) []));
      assert (recorded draws start);
      assert (source before after draws))
    else (
      assert (SP.same_start before after);
      assert (source before after draws))
  else
    unchanged before after history

let preserve (before middle after:CS.connection_state) (history final_history:RT.trace)
  : Lemma
      (requires traced before middle history final_history /\ SP.same_start middle after)
      (ensures traced before after history final_history)
=
  let draws = ID.indefinite_description_ghost RT.trace
    (fun draws -> final_history == L.append history draws /\ source before middle draws) in
  assert (source before after draws)

let append_recorded_left (first rest:RT.trace) (start:CS.handshake_start)
  : Lemma
      (requires recorded first start)
      (ensures recorded (L.append first rest) start)
=
  let prefix = ID.indefinite_description_ghost RT.trace
    (fun prefix -> exists suffix.
      first == L.append prefix (L.append (LH.start_draws start) suffix)) in
  let suffix = ID.indefinite_description_ghost RT.trace
    (fun suffix -> first == L.append prefix (L.append (LH.start_draws start) suffix)) in
  LP.append_assoc prefix (L.append (LH.start_draws start) suffix) rest;
  LP.append_assoc (LH.start_draws start) suffix rest;
  assert (L.append first rest ==
    L.append prefix (L.append (LH.start_draws start) (L.append suffix rest)))

let append_recorded_right (first rest:RT.trace) (start:CS.handshake_start)
  : Lemma
      (requires recorded rest start)
      (ensures recorded (L.append first rest) start)
=
  let prefix = ID.indefinite_description_ghost RT.trace
    (fun prefix -> exists suffix.
      rest == L.append prefix (L.append (LH.start_draws start) suffix)) in
  let suffix = ID.indefinite_description_ghost RT.trace
    (fun suffix -> rest == L.append prefix (L.append (LH.start_draws start) suffix)) in
  LP.append_assoc first prefix (L.append (LH.start_draws start) suffix);
  assert (L.append first rest ==
    L.append (L.append first prefix) (L.append (LH.start_draws start) suffix))

let source_compose (before middle after:CS.connection_state) (first rest:RT.trace)
  : Lemma
      (requires source before middle first /\ source middle after rest)
      (ensures source before after (L.append first rest))
=
  if SP.same_start middle after then
    if SP.same_start before middle then ()
    else
      let start = ID.indefinite_description_ghost CS.handshake_start (fun start ->
        middle.cs_model.model_handshake.hs_start == Some start /\ recorded first start) in
      append_recorded_left first rest start
  else
    let start = ID.indefinite_description_ghost CS.handshake_start (fun start ->
      after.cs_model.model_handshake.hs_start == Some start /\ recorded rest start) in
    append_recorded_right first rest start

let compose (before middle after:CS.connection_state)
  (history middle_history final_history:RT.trace)
  : Lemma
      (requires traced before middle history middle_history /\
        traced middle after middle_history final_history)
      (ensures traced before after history final_history)
=
  let first = ID.indefinite_description_ghost RT.trace (fun draws ->
    middle_history == L.append history draws /\ source before middle draws) in
  let rest = ID.indefinite_description_ghost RT.trace (fun draws ->
    final_history == L.append middle_history draws /\ source middle after draws) in
  LP.append_assoc history first rest;
  source_compose before middle after first rest
