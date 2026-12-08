module Atlas.KeySchedule.PeerStartup

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CH = TLS13.Impl.Client.HandshakeTrace
module CT = TLS13.Impl.Client.Types
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module RT = TLS13.Crypto.RandomTrace
module KEX = TLS13.KEX
module Public = Atlas.KeySchedule.PeerPublicClientHello
module Initial = Atlas.KeySchedule.ClientInitialPrefix
module Hello = Atlas.KeySchedule.ClientHelloPrefix
module Startup = Atlas.KeySchedule.ClientStartup
module Sample = Atlas.KeySchedule.ClientStartupSampling
module Client = Atlas.KeySchedule.ClientHelloSampling
module Transport = Atlas.KeySchedule.ClientHelloTransport
module Serialize = Atlas.KeySchedule.HelloSerializer
module X = Atlas.KeySchedule.X25519
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let reached (r:Public.execution) : bool =
  Some? r.client_last && r.client_fuel > 0

let receipt (r:Public.execution) (startup:Sample.outcome) : prop =
  reached r /\
  (match r.client_steps with
   | first::_ ->
     first.before == CS.initial r.client_config /\ first.history == r.history /\
     first.final_history == L.append r.history startup.draws /\
     (match first.action with
      | CH.Local local _ _ ->
        (startup.successful <==> local.ready_local_resp.status == CT.StepOk) /\
        (startup.successful ==> Startup.selected first.before first.after startup.draws)
      | _ -> False)
   | [] -> False)

let actual (identity secret:B.bytes) (r:Public.execution)
  : Ghost Sample.outcome
      (requires Public.valid identity secret r /\ reached r)
      (ensures (receipt r))
  =
  Initial.public_initial r.client_config r.client_after r.history r.final_history
    r.client_steps r.client_fuel r.client_status r.client_last;
  Initial.initial r.client_config;
  match r.client_steps with
  | first::_ -> Sample.actual first
  | [] -> false_elim ()

let selected (identity secret:B.bytes) (r:Public.execution) (draws:RT.trace)
  (kind:Public.outcome{
    match kind with
    | Public.EarlyServer ds | Public.ReceiveStopped ds _ | Public.ClientHelloAccepted ds -> ds == draws
    | _ -> False})
  : Ghost Sample.outcome
      (requires Public.valid identity secret r /\ Public.receipt identity secret r kind)
      (ensures (fun startup -> receipt r startup /\ startup.draws == draws /\ startup.successful))
  =
  match r.client_steps with
  | first::drained::send::rest ->
    assert (CH.follows first.after r.client_after first.final_history r.final_history
      (drained::send::rest));
    assert (CH.follows drained.after r.client_after drained.final_history r.final_history
      (send::rest));
    let startup = actual identity secret r in
    LP.append_injective r.history r.history startup.draws draws;
    startup
  | _ -> false_elim ()

private let selected_ready
  (config:CS.connection_config{config.config_role == CS.ClientEndpoint /\ Client.metadata_ready config})
  (after:CS.connection_state) (draws:RT.trace)
  : Lemma
      (requires Startup.selected (CS.initial config) after draws)
      (ensures CLH.client_hello_ready after 20000)
  =
  Startup.selected_frame (CS.initial config) after draws;
  Client.selected_valid (CS.initial config) after draws;
  reveal_opaque (`%Startup.selected) Startup.selected

let no_hello (identity secret:B.bytes) (r:Public.execution)
  : Ghost (option Sample.outcome)
      (requires Public.valid identity secret r /\
        Public.receipt identity secret r Public.NoClientHello)
      (ensures (fun result ->
        Some? result == reached r /\
        (match result with
         | None -> r.final_history == r.history
         | Some startup ->
           receipt r startup /\ r.final_history == L.append r.history startup.draws /\
           (not startup.successful \/ not (Client.metadata_ready r.client_config) \/ r.client_fuel < 2))))
  =
  if not (reached r) then None
  else
    let startup = actual identity secret r in
    match r.client_steps with
    | first::rest ->
      (match first.action with
       | CH.Local local _ _ ->
         if startup.successful then (
           match rest with
           | drained::tail ->
             assert (Hello.receipt 20000 first.after r.client_after first.final_history r.final_history
               tail (r.client_fuel-1) (Some?.v r.client_last));
             (match tail with
              | [] -> ()
              | send::_ ->
                if Client.metadata_ready r.client_config then (
                  selected_ready r.client_config first.after startup.draws;
                  false_elim ()
                ))
           | [] -> false_elim ()
         )
       | _ -> false_elim ());
      Some startup
    | [] -> false_elim ()

let no_hello_callback (x:X.functions) (p256:Client.p256_public_function)
  (r:Public.execution{not KEX.client_offers_hybrid})
  (serialize:Serialize.client_serializer) (scheme:TLS13.Types.signature_scheme)
  (net:Transport.network) (startup:Sample.outcome)
  : Lemma
      (requires not startup.successful \/ not (Client.metadata_ready r.client_config) \/ r.client_fuel < 2)
      (ensures
        Client.receive_callback x p256 r.client_config
          (Transport.receive serialize scheme r.client_fuel r.server_fuel (Some? r.server_last) net)
          startup == None)
  = ()

let early_callback (x:X.functions) (p256:Client.p256_public_function)
  (r:Public.execution{not KEX.client_offers_hybrid})
  (serialize:Serialize.client_serializer) (scheme:TLS13.Types.signature_scheme)
  (net:Transport.network) (startup:Sample.outcome)
  : Lemma
      (requires None? r.server_last \/ r.server_fuel <= 1)
      (ensures
        Client.receive_callback x p256 r.client_config
          (Transport.receive serialize scheme r.client_fuel r.server_fuel (Some? r.server_last) net)
          startup == None)
  = ()

(* ---- Both builds: the callbacks of [Client.offer_callback]. ---- *)

let offer_no_hello_callback (x:X.functions) (p256:Client.p256_public_function)
  (r:Public.execution)
  (serialize:Serialize.client_serializer) (scheme:TLS13.Types.signature_scheme)
  (net:Transport.network) (startup:Sample.outcome)
  : Lemma
      (requires not startup.successful \/ not (Client.metadata_ready r.client_config) \/ r.client_fuel < 2)
      (ensures
        Client.offer_callback x p256 r.client_config
          (Transport.receive serialize scheme r.client_fuel r.server_fuel (Some? r.server_last) net)
          startup == None)
  = ()

let offer_early_callback (x:X.functions) (p256:Client.p256_public_function)
  (r:Public.execution)
  (serialize:Serialize.client_serializer) (scheme:TLS13.Types.signature_scheme)
  (net:Transport.network) (startup:Sample.outcome)
  : Lemma
      (requires None? r.server_last \/ r.server_fuel <= 1)
      (ensures
        Client.offer_callback x p256 r.client_config
          (Transport.receive serialize scheme r.client_fuel r.server_fuel (Some? r.server_last) net)
          startup == None)
  = ()
