module Atlas.KeySchedule.ClientReceiveBounds

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Client.HandshakeTrace
module RT = TLS13.Crypto.RandomTrace
module Flight = Atlas.KeySchedule.ClientFlight
module Finished = Atlas.KeySchedule.ClientFinished
module Stream = Atlas.KeySchedule.ClientFlightStream
module Input = Atlas.KeySchedule.ClientInput
module Signature = Atlas.KeySchedule.ClientSignature
module Auth = Atlas.KeySchedule.ClientAuthenticationInput
module Journal = Atlas.KeySchedule.ClientReceiveJournal

let input_limit : nat = 66580
let transcript_limit : nat = 33507

val transcript (flight:Flight.server_flight) (st:CS.connection_state)
  : Lemma
      (requires Flight.transcript flight st /\ Finished.receiving_control st)
      (ensures B.length st.cs_model.model_handshake.hs_transcript <= transcript_limit)

val suffix (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret) (count:nat{count <= 4})
  : Lemma
      (ensures B.length (Stream.wire_suffix flight alg traffic count) <= (4-count)*16645)
      (decreases (4-count))

val network (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret)
  (initial:B.bytes) (step:HT.step)
  : Lemma
      (requires HT.valid step /\ HT.Network? step.action /\ Finished.receiving_control step.before /\
        Stream.receiving_state flight alg traffic initial step.before /\
        Stream.causal_step flight alg traffic initial step)
      (ensures (
        B.length step.before.cs_model.model_handshake.hs_transcript <= transcript_limit /\
        (match step.action with
        | HT.Network _ _ _ _ execution -> Input.scope step.before input_limit execution
        | _ -> False)))

let rec signatures (key_limit signature_input_limit signature_limit:nat) (steps:list HT.step) : GTot prop =
  match steps with
  | [] -> True
  | first::rest ->
    if Finished.receiving_control first.before then
      (match first.action with
       | HT.Local _ _ _ ->
         Signature.ready (Input.structural first.before)
           first.before.cs_model.model_handshake.hs_certificate_verify_verified ==>
         Auth.signature_scope key_limit signature_input_limit signature_limit (Auth.project first.before)
       | _ -> True) /\ signatures key_limit signature_input_limit signature_limit rest
    else True

val journal (flight:Flight.server_flight) (alg:C.aead_alg) (traffic:C.secret)
  (initial:B.bytes) (before after:CS.connection_state) (history final_history:RT.trace)
  (steps:list HT.step) (key_limit signature_input_limit signature_limit:nat)
  : Lemma
      (requires Stream.receiving_state flight alg traffic initial before /\
        Stream.causal_reads flight alg traffic initial steps /\
        HT.follows before after history final_history steps /\
        signatures key_limit signature_input_limit signature_limit steps)
      (ensures Journal.scope input_limit transcript_limit key_limit signature_input_limit signature_limit steps)
      (decreases steps)
