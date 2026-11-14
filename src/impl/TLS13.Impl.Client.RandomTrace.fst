module TLS13.Impl.Client.RandomTrace

module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module HL = TLS13.Impl.Handle.Local
module LH = TLS13.Impl.ConnectionState.LocalHandshake
module RT = TLS13.Crypto.RandomTrace
module KEX = TLS13.KEX
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module ID = FStar.IndefiniteDescription

#set-options "--z3rlimit 10 --fuel 4 --ifuel 1"

unfold let width (event:RT.event) : nat = event.RT.width

let rec mapped_widths (draws:RT.trace)
  : Lemma
      (widths_ok draws ==
        L.for_all (fun (n:nat) -> n = 32 || n = 96) (L.map width draws))
=
  match draws with
  | [] -> ()
  | _::rest -> mapped_widths rest

let width_pattern (hybrid:bool)
  : Lemma
      (L.length (L.append #nat [32;32;32] (if hybrid then [96] else [])) <= 4 /\
       L.for_all (fun (n:nat) -> n = 32 || n = 96)
         (L.append #nat [32;32;32] (if hybrid then [96] else [])))
=
  if hybrid then
    assert_norm (
      L.length (L.append #nat [32;32;32] [96]) == 4 /\
      L.for_all (fun (n:nat) -> n = 32 || n = 96) (L.append #nat [32;32;32] [96]))
  else
    assert_norm (
      L.length (L.append #nat [32;32;32] []) == 3 /\
      L.for_all (fun (n:nat) -> n = 32 || n = 96) (L.append #nat [32;32;32] []))

let startup_shape (draws:RT.trace)
  : Lemma
      (requires
        draws == [] \/
        L.map width draws == L.append [32;32;32]
          (if KEX.client_offers_hybrid then [96] else []))
      (ensures L.length draws <= 4 /\ widths_ok draws)
=
  LP.map_lemma width draws;
  mapped_widths draws;
  width_pattern KEX.client_offers_hybrid

let start_shape (start:CS.handshake_start)
  : Lemma (L.length (LH.start_draws start) <= 4 /\ widths_ok (LH.start_draws start))
=
  let first:RT.trace = [
    { RT.width = 32; RT.value = Some start.CS.start_client_random };
    { RT.width = 32; RT.value = start.CS.start_client_key_share_private };
    { RT.width = 32; RT.value = start.CS.start_client_p256_private }] in
  let last:RT.trace =
    if KEX.client_offers_hybrid then
      [{ RT.width = 96; RT.value = start.CS.start_client_hybrid_private }]
    else [] in
  LP.map_append width first last;
  assert_norm (L.map width first == [32;32;32]);
  if KEX.client_offers_hybrid then
    assert_norm (L.map width
      [{ RT.width = 96; RT.value = start.CS.start_client_hybrid_private }] == [96])
  else ();
  startup_shape (LH.start_draws start)

let rec append_facts (first rest:RT.trace)
  : Lemma
      (widths_ok (L.append first rest) == (widths_ok first && widths_ok rest) /\
       LH.successful_draws (L.append first rest) ==
         (LH.successful_draws first && LH.successful_draws rest))
=
  match first with
  | [] -> ()
  | _::tail -> append_facts tail rest

let empty (fuel:nat) (allow_failure:bool) (history:RT.trace)
  : Lemma (bounded_trace fuel allow_failure history history)
=
  LP.append_l_nil history;
  assert (bounded_draws fuel allow_failure [])

let local (history final_history:RT.trace) (before after:CS.connection_state)
  (kind:CT.local_event_kind) (resp:CT.client_response)
  : Lemma
      (requires HL.local_event_trace history before after kind resp final_history)
      (ensures bounded_trace 1 (resp.CT.status = CT.IllegalTransition) history final_history)
=
  if kind = CT.LocalStartHandshake then
    let draws = ID.indefinite_description_ghost RT.trace (fun draws ->
      final_history == L.append history draws /\
      HL.startup_response before after resp draws) in
    if resp.CT.status = CT.StepOk then
      let start = ID.indefinite_description_ghost CS.handshake_start (fun start ->
        after == TLS13.Impl.ConnectionState.Model.started_handshake_state before start /\
        draws == LH.start_draws start /\
        LH.successful_draws draws) in
      start_shape start
    else
      startup_shape draws
  else
    empty 1 (resp.CT.status = CT.IllegalTransition) history

let weaken (fuel budget:nat) (old_failure new_failure:bool)
  (history final_history:RT.trace)
  : Lemma
      (requires fuel <= budget /\ (old_failure ==> new_failure) /\
        bounded_trace fuel old_failure history final_history)
      (ensures bounded_trace budget new_failure history final_history)
=
  let draws = ID.indefinite_description_ghost RT.trace (fun draws ->
    final_history == L.append history draws /\ bounded_draws fuel old_failure draws) in
  assert (bounded_draws budget new_failure draws)

let compose (first_fuel next_fuel budget:nat) (allow_failure:bool)
  (history middle final_history:RT.trace)
  : Lemma
      (requires first_fuel + next_fuel <= budget /\
        bounded_trace first_fuel false history middle /\
        bounded_trace next_fuel allow_failure middle final_history)
      (ensures bounded_trace budget allow_failure history final_history)
=
  let first = ID.indefinite_description_ghost RT.trace (fun draws ->
    middle == L.append history draws /\ bounded_draws first_fuel false draws) in
  let rest = ID.indefinite_description_ghost RT.trace (fun draws ->
    final_history == L.append middle draws /\ bounded_draws next_fuel allow_failure draws) in
  LP.append_length first rest;
  LP.append_assoc history first rest;
  append_facts first rest;
  assert (bounded_draws budget allow_failure (L.append first rest))
