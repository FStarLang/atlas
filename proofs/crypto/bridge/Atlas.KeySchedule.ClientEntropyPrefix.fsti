module Atlas.KeySchedule.ClientEntropyPrefix

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CH = TLS13.Impl.Client.HandshakeTrace
module SP = TLS13.Impl.Client.StartPreservation
module RT = TLS13.Crypto.RandomTrace
module Public = Atlas.KeySchedule.PeerPublicClientHello
module Startup = Atlas.KeySchedule.PeerStartup
module Sample = Atlas.KeySchedule.ClientStartupSampling
module Connect = TLS13.Impl.Client.Driver.Connect
module DS = TLS13.Impl.Client.Driver.State
module L = FStar.List.Tot

let rec silent (steps:list CH.step) : Tot prop (decreases steps) =
  match steps with
  | [] -> True
  | first::rest -> first.final_history == first.history /\ silent rest

val step (s:CH.step)
  : Lemma
      (requires CH.valid s /\ Some? s.before.cs_model.model_handshake.hs_start)
      (ensures SP.same_start s.before s.after /\ s.final_history == s.history)

val started (before after:CS.connection_state) (history final_history:RT.trace) (steps:list CH.step)
  : Lemma
      (requires Some? before.cs_model.model_handshake.hs_start /\
        CH.follows before after history final_history steps)
      (ensures SP.same_start before after /\ final_history == history /\ silent steps)
      (decreases steps)

let exact_trace (history final_history:RT.trace) : prop =
  final_history == history \/
  exists (draws:Sample.samples Sample.widths). final_history == L.append history draws

val completed (config:CS.connection_config{config.config_role == CS.ClientEndpoint})
  (after:CS.connection_state) (history final_history:RT.trace) (steps:list CH.step)
  (fuel:nat) (status:DS.driver_workflow_status) (last:option DS.driver_workflow_status)
  : Lemma
      (requires CH.follows (CS.initial config) after history final_history steps /\
        Connect.completion (CS.initial config) after history final_history fuel status last steps)
      (ensures exact_trace history final_history /\
        (if Some? last && fuel > 0 then
           match steps with
           | first::rest -> first.final_history == final_history /\ silent rest
           | [] -> False
         else steps == [] /\ final_history == history))

val actual (identity secret:B.bytes) (r:Public.execution)
  : Ghost (option Sample.outcome)
      (requires Public.valid identity secret r)
      (ensures (fun result ->
        Some? result == Startup.reached r /\
        (match result with
         | None -> r.client_steps == [] /\ r.final_history == r.history
         | Some start ->
           Startup.receipt r start /\ r.final_history == L.append r.history start.draws /\
           (match r.client_steps with
            | first::rest -> first.final_history == r.final_history /\ silent rest
            | [] -> False))))
