module Atlas.KeySchedule.PeerRefresh

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Server.HandshakeTrace
module KEX = TLS13.KEX
module Client = Atlas.KeySchedule.ClientHelloSampling
module Startup = Atlas.KeySchedule.ClientStartupSampling
module PeerStartup = Atlas.KeySchedule.PeerStartup
module Initial = Atlas.KeySchedule.PeerClientHelloTransport
module Public = Atlas.KeySchedule.PeerPublicClientHello
module Pair = Atlas.KeySchedule.PeerClientHello
module Prefix = Atlas.KeySchedule.ServerHelloPrefix
module Refresh = Atlas.KeySchedule.ServerHelloSampling
module Transport = Atlas.KeySchedule.ClientHelloTransport
module Serialize = Atlas.KeySchedule.HelloSerializer
module X = Atlas.KeySchedule.X25519

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let decision (x:X.functions) (p256:Client.p256_public_function)
  (r:Public.execution{not KEX.client_offers_hybrid})
  (serialize:Serialize.client_serializer) (scheme:TLS13.Types.signature_scheme)
  (net:Transport.network) (startup:option Startup.outcome) : option bool =
  match startup with
  | None -> None
  | Some sampled ->
    Client.receive_callback x p256 r.client_config
      (Transport.receive serialize scheme r.client_fuel r.server_fuel (Some? r.server_last) net) sampled

let receipt (r:Public.execution) (next:option bool) (refresh:option Refresh.outcome) : GTot prop =
  Some? refresh == Some? next /\
  (match refresh with
   | None -> r.server_draws == []
   | Some sample ->
     (match next with
      | None -> False
      | Some ready -> sample == Refresh.observed ready sample.draw.value) /\
     (match r.server_steps with
      | _::_::_::first::tail ->
        (HT.Flight? first.action \/ HT.StoppedRefresh? first.action) /\
        HT.step_draws first.action == [sample.draw] /\
        sample.decision == Prefix.refresh_outcome first.action /\
        r.server_draws == sample.draw::HT.draws tail /\
        (Some? sample.decision ==> tail == [] /\ r.server_after == first.before)
      | _ -> False))

let actual (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function{Client.realizes_p256 p256})
  (identity secret:B.bytes) (r:Public.execution{not KEX.client_offers_hybrid})
  (serialize:Serialize.client_serializer{Serialize.client_agrees r.client_config serialize})
  (config:CS.server_config)
  (scheme:TLS13.Types.signature_scheme{
    scheme == C.credential_signature_scheme config.server_credential_identity})
  (net:Transport.network)
  : Ghost (Initial.initial_outcome & option Refresh.outcome)
      (requires Public.valid identity secret r /\ Public.causal r /\
        r.server_config.config_server == Some config /\ Initial.policy net r)
      (ensures (fun (initial,refresh) ->
        Public.receipt identity secret r initial.kind /\
        Some? initial.startup == PeerStartup.reached r /\
        (match initial.startup with
         | None -> initial.kind == Public.NoClientHello /\ r.final_history == r.history
         | Some startup -> PeerStartup.receipt r startup) /\
        receipt r (decision x p256 r serialize scheme net initial.startup) refresh))
  =
  let initial = Initial.actual x p256 identity secret r serialize config scheme net in
  let next = decision x p256 r serialize scheme net initial.startup in
  match initial.kind with
  | Public.NoClientHello | Public.EarlyServer _ | Public.ReceiveStopped _ _ ->
    initial,None
  | Public.ClientHelloAccepted draws ->
    assert (Some? initial.startup);
    assert (Initial.refresh_decision r initial.kind next);
    (match r.client_steps, r.server_steps with
     | _::_::send::_, _::_::receive::tail ->
       Pair.accepted r.client_config r.server_config identity secret draws send receive 20000;
       Prefix.extract identity secret receive.HT.after r.server_after tail
         (r.server_fuel-2) (Some?.v r.server_last);
       if r.server_fuel = 2 then initial,None
       else
         (match tail with
         | first::rest ->
           assert (Some? next);
           let ready = Some?.v next in
           let refresh = Refresh.actual identity secret first ready in
           assert (r.server_draws == refresh.draw::HT.draws rest);
           assert (Some? refresh.decision ==> rest == [] /\ r.server_after == first.before);
           assert (receipt r next (Some refresh))
             by (FStar.Tactics.norm [delta_only [`%receipt]; iota; zeta]; FStar.Tactics.smt ());
           initial,Some refresh
         | [] -> false_elim ())
     | _, _ -> false_elim ())

(* ---- Generic client offer (either build). ---- *)

module Offer = Atlas.KeySchedule.ServerHelloOffer

let offer_decision (x:X.functions) (p256:Client.p256_public_function)
  (r:Public.execution)
  (serialize:Serialize.client_serializer) (scheme:TLS13.Types.signature_scheme)
  (net:Transport.network) (startup:option Startup.outcome) : option bool =
  match startup with
  | None -> None
  | Some sampled ->
    Client.offer_callback x p256 r.client_config
      (Transport.receive serialize scheme r.client_fuel r.server_fuel (Some? r.server_last) net) sampled

let offer_decision_classical (x:X.functions) (p256:Client.p256_public_function)
  (r:Public.execution{not KEX.client_offers_hybrid})
  (serialize:Serialize.client_serializer) (scheme:TLS13.Types.signature_scheme)
  (net:Transport.network) (startup:option Startup.outcome)
  : Lemma (offer_decision x p256 r serialize scheme net startup == decision x p256 r serialize scheme net startup)
  =
  match startup with
  | None -> ()
  | Some sampled ->
    Client.offer_callback_classical x p256 r.client_config
      (Transport.receive serialize scheme r.client_fuel r.server_fuel (Some? r.server_last) net) sampled

let offer_actual (x:X.functions{X.realizes x})
  (p256:Client.p256_public_function{Client.realizes_p256 p256})
  (identity secret:B.bytes) (r:Public.execution)
  (serialize:Serialize.client_serializer{Serialize.client_offer_agrees r.client_config serialize})
  (config:CS.server_config)
  (scheme:TLS13.Types.signature_scheme{
    scheme == C.credential_signature_scheme config.server_credential_identity})
  (net:Transport.network)
  : Ghost (Initial.initial_outcome & option Refresh.outcome)
      (requires Public.valid identity secret r /\ Public.causal r /\
        r.server_config.config_server == Some config /\ Initial.policy net r)
      (ensures (fun (initial,refresh) ->
        Public.receipt identity secret r initial.kind /\
        Some? initial.startup == PeerStartup.reached r /\
        (match initial.startup with
         | None -> initial.kind == Public.NoClientHello /\ r.final_history == r.history
         | Some startup -> PeerStartup.receipt r startup) /\
        receipt r (offer_decision x p256 r serialize scheme net initial.startup) refresh))
  =
  let initial = Initial.offer_actual x p256 identity secret r serialize config scheme net in
  let next = offer_decision x p256 r serialize scheme net initial.startup in
  match initial.kind with
  | Public.NoClientHello | Public.EarlyServer _ | Public.ReceiveStopped _ _ ->
    initial,None
  | Public.ClientHelloAccepted draws ->
    assert (Some? initial.startup);
    assert (Initial.refresh_decision r initial.kind next);
    (match r.client_steps, r.server_steps with
     | _::_::send::_, _::_::receive::tail ->
       Pair.accepted r.client_config r.server_config identity secret draws send receive 20000;
       Pair.offer_accepted r.client_config r.server_config identity secret draws send receive 20000;
       Offer.offer_extract identity secret receive.HT.after r.server_after tail
         (r.server_fuel-2) (Some?.v r.server_last);
       if r.server_fuel = 2 then initial,None
       else
         (match tail with
         | first::rest ->
           assert (Some? next);
           let ready = Some?.v next in
           let refresh = Refresh.actual identity secret first ready in
           assert (r.server_draws == refresh.draw::HT.draws rest);
           assert (Some? refresh.decision ==> rest == [] /\ r.server_after == first.before);
           assert (receipt r next (Some refresh))
             by (FStar.Tactics.norm [delta_only [`%receipt]; iota; zeta]; FStar.Tactics.smt ());
           initial,Some refresh
         | [] -> false_elim ())
     | _, _ -> false_elim ())
