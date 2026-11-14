module TLS13.Impl.Client.StartTrace

module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module HL = TLS13.Impl.Handle.Local
module LH = TLS13.Impl.ConnectionState.LocalHandshake
module SP = TLS13.Impl.Client.StartPreservation
module RT = TLS13.Crypto.RandomTrace
module L = FStar.List.Tot

let recorded (draws:RT.trace) (start:CS.handshake_start) : prop =
  LH.successful_draws (LH.start_draws start) /\
  exists prefix suffix.
    draws == L.append prefix (L.append (LH.start_draws start) suffix)

let source (before after:CS.connection_state) (draws:RT.trace) : prop =
  SP.same_start before after \/
  exists start.
    after.cs_model.model_handshake.hs_start == Some start /\
    recorded draws start

let traced (before after:CS.connection_state) (history final_history:RT.trace) : prop =
  exists draws. final_history == L.append history draws /\ source before after draws

val unchanged (before after:CS.connection_state) (history:RT.trace)
  : Lemma
      (requires SP.same_start before after)
      (ensures traced before after history history)

val local (before after:CS.connection_state) (kind:CT.local_event_kind)
  (resp:CT.client_response) (history final_history:RT.trace)
  : Lemma
      (requires HL.local_event_trace history before after kind resp final_history /\
        (kind <> CT.LocalStartHandshake ==> SP.same_start before after))
      (ensures traced before after history final_history)

val preserve (before middle after:CS.connection_state) (history final_history:RT.trace)
  : Lemma
      (requires traced before middle history final_history /\ SP.same_start middle after)
      (ensures traced before after history final_history)

val compose (before middle after:CS.connection_state)
  (history middle_history final_history:RT.trace)
  : Lemma
      (requires traced before middle history middle_history /\
        traced middle after middle_history final_history)
      (ensures traced before after history final_history)
