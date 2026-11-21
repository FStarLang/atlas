module Atlas.KeySchedule.ActiveClientStart

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module Q = TLS13.Impl.ConnectionState.Queries
module HL = TLS13.Impl.Handle.Local
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module K = Atlas.KeySchedule.ActiveClientClock
module N = Atlas.KeySchedule.ActiveHandshake
module S = Atlas.KeySchedule.ClientStartupSampling
module RT = TLS13.Crypto.RandomTrace
module Seq = FStar.Seq
module X = Atlas.KeySchedule.X25519
module Hello = Atlas.KeySchedule.ClientHelloSampling
module D = SSProve.Distribution
module Rng = Atlas.KeySchedule.RandomTrace
module L = FStar.List.Tot
open FStar.Real

unfold type draw = option (B.bytes_of_len 32)

let start (x:X.functions) (p256:Hello.p256_public_function) (cfg:CS.connection_config)
  (random own aux:B.bytes_of_len 32) : CS.handshake_start =
  { CS.start_server_name=cfg.config_server_name; start_cipher_suites=cfg.config_cipher_suites;
    start_signature_schemes=cfg.config_signature_schemes; start_client_random=random;
    start_client_key_share_private=Some own; start_client_key_share_public=x.public own;
    start_client_p256_private=Some aux; start_client_p256_public=p256 aux;
    start_client_hybrid_private=None; start_client_hybrid_public=CS.start_hybrid_absent }

let result (x:X.functions) (p256:Hello.p256_public_function) (before:CS.connection_state)
  (random own aux:draw) : CS.connection_state & CT.client_response =
  match random,own,aux with
  | Some r,Some sk,Some p -> CM.started_handshake_state before (start x p256 before.cs_model.model_config r sk p),
      {CT.network_out_len=0sz;app_out_len=0sz;status=CT.StepOk}
  | _ -> CM.local_fail_state before CM.tls_unexpected_message_error,
      {CT.network_out_len=0sz;app_out_len=0sz;status=CT.IllegalTransition}

let issue (x:X.functions) (p256:Hello.p256_public_function) (before:CS.connection_state) (fuel:pos) (available cap:nat)
  (random own:draw) (aux:draw{not TLS13.KEX.client_offers_hybrid})
  : K.cursor & N.quantum CS.connection_state N.Client available cap =
  let after,resp = result x p256 before random own aux in
  let pc = if resp.status = CT.StepOk then K.Drain fuel else K.Stop DS.DriverWorkflowStepFailed in
  pc,{N.local'=after;consumed=0;emitted=B.empty;attempts=[];milestones=[];
      draws=RT.public_history (S.classical_samples random own aux);outcome=K.public_status pc}

let response (x:X.functions{X.realizes x}) (p256:Hello.p256_public_function{Hello.realizes_p256 p256})
  (before:CS.connection_state{Q.client_start_ready before})
  (random own:draw) (aux:draw{not TLS13.KEX.client_offers_hybrid})
  : Lemma (let after,resp = result x p256 before random own aux in
    HL.startup_response before after resp (S.classical_samples random own aux)) =
  let ds = S.classical_samples random own aux in
  match random,own,aux with
  | Some r,Some sk,Some p ->
    let st = start x p256 before.cs_model.model_config r sk p in
    Seq.lemma_eq_intro (x.public sk) (C.x25519_public_from_private sk);
    Seq.lemma_eq_intro (p256 p) (C.p256_public_from_private p);
    assert (CM.can_start_handshake before st);
    assert (CLH.start_draws st == ds);
    assert (CLH.successful_draws ds)
  | _,_,_ -> assert (not (CLH.successful_draws ds))

let unique (x:X.functions{X.realizes x}) (p256:Hello.p256_public_function{Hello.realizes_p256 p256})
  (before after:CS.connection_state) (resp:CT.client_response)
  (r sk:draw) (aux:draw{not TLS13.KEX.client_offers_hybrid})
  : Lemma (requires HL.startup_response before after resp (S.classical_samples r sk aux))
    (ensures result x p256 before r sk aux == (after,resp)) =
  let ds = S.classical_samples r sk aux in
  if resp.status = CT.StepOk then (
    let st = FStar.IndefiniteDescription.indefinite_description_ghost CS.handshake_start (fun st ->
      after == CM.started_handshake_state before st /\ CM.can_start_handshake before st /\
      st.CS.start_client_hybrid_private == None /\ st.start_client_hybrid_public == CS.start_hybrid_absent /\
      ds == CLH.start_draws st) in
    assert (CLH.start_draws st == [{RT.width=32;value=Some st.start_client_random};
      {RT.width=32;value=st.start_client_key_share_private};{RT.width=32;value=st.start_client_p256_private}])
      by (FStar.Tactics.norm [delta_only [`%CLH.start_draws; `%CLH.startup_draws; `%L.append]; iota; zeta]; FStar.Tactics.smt ());
    match r,sk,aux with
    | Some random,Some own,Some p ->
      Seq.lemma_eq_elim st.start_server_name before.cs_model.model_config.config_server_name;
      Seq.lemma_eq_elim st.start_client_key_share_public (C.x25519_public_from_private own);
      Seq.lemma_eq_elim st.start_client_p256_public (C.p256_public_from_private p);
      assert (st == start x p256 before.cs_model.model_config random own p)
    | _,_,_ -> false_elim ())
  else match r,sk,aux with | Some _,Some _,Some _ -> false_elim () | _,_,_ -> ()

let unpack (o:S.outcome{not TLS13.KEX.client_offers_hybrid}) : v:(draw & draw & draw){
  let r,sk,p = v in o.draws == S.classical_samples r sk p} =
  assert (S.widths == [32;32;32])
    by (FStar.Tactics.norm [delta_only [`%S.widths; `%L.append]; iota; zeta]; FStar.Tactics.smt ());
  match o.draws with
  | [r;x;p] -> r.value,x.value,p.value

private let rec representative (h:N.rng_history) : Tot (t:RT.trace{RT.public_history t == h}) (decreases h) =
  match h with
  | [] -> []
  | (width,ok)::tl -> {RT.width=width;value=if ok then Some (B.zeros width) else None}::representative tl

let sample (policy:Rng.failure_policy) (h:N.rng_history) : N.law S.outcome =
  let t = representative h in let rng = Rng.ideal_source policy in
  S.run_normalized rng policy t;
  S.run rng t

let sampling (rng:Rng.source) (policy:Rng.failure_policy) (h:RT.trace)
  : Lemma (requires Rng.per_call rng policy)
    (ensures D.equivalent (S.run rng h) (sample policy (RT.public_history h))) =
  S.run_refines rng policy h;
  S.run_public policy h (representative (RT.public_history h))

private let map (#a #b:Type0) (f:a -> b) (d:N.law a) : e:N.law b{e == D.map f d} =
  D.expect_map_as d f (fun (_:b) -> 1.0R) (fun (_:a) -> 1.0R);
  D.map f d

let emit (x:X.functions) (p256:Hello.p256_public_function)
  (before:CS.connection_state{not TLS13.KEX.client_offers_hybrid}) (fuel:pos) (available cap:nat) (o:S.outcome) =
  let r,sk,p = unpack o in issue x p256 before fuel available cap r sk p

let run (policy:Rng.failure_policy) (history:N.rng_history) (x:X.functions) (p256:Hello.p256_public_function)
  (before:CS.connection_state{Q.client_start_ready before /\ not TLS13.KEX.client_offers_hybrid})
  (fuel:pos) (available cap:nat) : d:N.law (K.cursor & N.quantum CS.connection_state N.Client available cap){
    d == D.map (emit x p256 before fuel available cap) (sample policy history)} =
  map (emit x p256 before fuel available cap) (sample policy history)
