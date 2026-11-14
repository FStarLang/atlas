module TLS13.Impl.Client.RandomTrace

module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module HL = TLS13.Impl.Handle.Local
module LH = TLS13.Impl.ConnectionState.LocalHandshake
module RT = TLS13.Crypto.RandomTrace
module L = FStar.List.Tot

let widths_ok (draws:RT.trace) : bool =
  L.for_all (fun event -> event.RT.width = 32 || event.RT.width = 96) draws

let bounded_draws (fuel:nat) (allow_failure:bool) (draws:RT.trace) : prop =
  L.length draws <= 4 * fuel /\
  widths_ok draws /\
  (allow_failure \/ LH.successful_draws draws)

let bounded_trace (fuel:nat) (allow_failure:bool)
  (history final_history:RT.trace) : prop =
  exists draws.
    final_history == L.append history draws /\
    bounded_draws fuel allow_failure draws

val empty (fuel:nat) (allow_failure:bool) (history:RT.trace)
  : Lemma (bounded_trace fuel allow_failure history history)

val local (history final_history:RT.trace) (before after:CS.connection_state)
  (kind:CT.local_event_kind) (resp:CT.client_response)
  : Lemma
      (requires HL.local_event_trace history before after kind resp final_history)
      (ensures bounded_trace 1 (resp.CT.status = CT.IllegalTransition) history final_history)

val weaken (fuel budget:nat) (old_failure new_failure:bool)
  (history final_history:RT.trace)
  : Lemma
      (requires fuel <= budget /\ (old_failure ==> new_failure) /\
        bounded_trace fuel old_failure history final_history)
      (ensures bounded_trace budget new_failure history final_history)

val compose (first_fuel next_fuel budget:nat) (allow_failure:bool)
  (history middle final_history:RT.trace)
  : Lemma
      (requires first_fuel + next_fuel <= budget /\
        bounded_trace first_fuel false history middle /\
        bounded_trace next_fuel allow_failure middle final_history)
      (ensures bounded_trace budget allow_failure history final_history)
