module Atlas.KeySchedule.ActiveClientStartOffer

(* [ActiveClientStart] for both builds: the startup outcome unpacks to the
   random, the X25519 and P-256 exponents and, when the client offers
   X25519MLKEM768, the 96-byte hybrid initiator seed.  In the classical build
   ([not KEX.client_offers_hybrid]) every definition here coincides with its
   [ActiveClientStart] counterpart ([result_classical], [issue_classical]). *)

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module KX = TLS13.Crypto.Kex.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module Q = TLS13.Impl.ConnectionState.Queries
module HL = TLS13.Impl.Handle.Local
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module KEX = TLS13.KEX
module K = Atlas.KeySchedule.ActiveClientClock
module N = Atlas.KeySchedule.ActiveHandshake
module S = Atlas.KeySchedule.ClientStartupSampling
module A = Atlas.KeySchedule.ActiveClientStart
module RT = TLS13.Crypto.RandomTrace
module Seq = FStar.Seq
module X = Atlas.KeySchedule.X25519
module HK = Atlas.KeySchedule.HybridKEX
module Hello = Atlas.KeySchedule.ClientHelloSampling
module D = SSProve.Distribution
module Rng = Atlas.KeySchedule.RandomTrace
module L = FStar.List.Tot
open FStar.Real

unfold type draw = A.draw
unfold type hybrid_draw = option (B.bytes_of_len 96)

let samples (r o a:draw) (hy:hybrid_draw) : S.samples S.widths =
  if KEX.client_offers_hybrid then S.hybrid_samples r o a hy else S.classical_samples r o a

(* The hybrid half of a start: present exactly in the hybrid build. *)
let hybrid_private (hy:B.bytes_of_len 96) : option (B.bytes_of_len 96) =
  if KEX.client_offers_hybrid then Some hy else None

let hybrid_public (x:X.functions) (hy:B.bytes_of_len 96) : B.bytes_of_len 1216 =
  if KEX.client_offers_hybrid then x.X.kem.HK.client_public hy else CS.start_hybrid_absent

let start (x:X.functions) (p256:Hello.p256_public_function) (cfg:CS.connection_config)
  (random own aux:B.bytes_of_len 32) (hy:B.bytes_of_len 96) : CS.handshake_start =
  { A.start x p256 cfg random own aux with
    CS.start_client_hybrid_private=hybrid_private hy;
    start_client_hybrid_public=hybrid_public x hy }

(* In the classical build the hybrid draw is absent; any filler works. *)
let filler (hy:hybrid_draw) : option (B.bytes_of_len 96) =
  if KEX.client_offers_hybrid then hy else Some (B.zeros 96)

let result (x:X.functions) (p256:Hello.p256_public_function) (before:CS.connection_state)
  (random own aux:draw) (hy:hybrid_draw) : CS.connection_state & CT.client_response =
  match random,own,aux,filler hy with
  | Some r,Some sk,Some p,Some h -> CM.started_handshake_state before (start x p256 before.cs_model.model_config r sk p h),
      {CT.network_out_len=0sz;app_out_len=0sz;status=CT.StepOk}
  | _ -> CM.local_fail_state before CM.tls_unexpected_message_error,
      {CT.network_out_len=0sz;app_out_len=0sz;status=CT.IllegalTransition}

let issue (x:X.functions) (p256:Hello.p256_public_function) (before:CS.connection_state) (fuel:pos) (available cap:nat)
  (random own aux:draw) (hy:hybrid_draw)
  : K.cursor & N.quantum CS.connection_state N.Client available cap =
  let after,resp = result x p256 before random own aux hy in
  let pc = if resp.status = CT.StepOk then K.Drain fuel else K.Stop DS.DriverWorkflowStepFailed in
  pc,{N.local'=after;consumed=0;emitted=B.empty;attempts=[];milestones=[];
      draws=RT.public_history (samples random own aux hy);outcome=K.public_status pc}

let start_classical (x:X.functions) (p256:Hello.p256_public_function) (cfg:CS.connection_config)
  (random own aux:B.bytes_of_len 32) (hy:B.bytes_of_len 96)
  : Lemma (requires not KEX.client_offers_hybrid)
    (ensures start x p256 cfg random own aux hy == A.start x p256 cfg random own aux) = ()

let result_classical (x:X.functions) (p256:Hello.p256_public_function) (before:CS.connection_state)
  (random own aux:draw) (hy:hybrid_draw)
  : Lemma (requires not KEX.client_offers_hybrid)
    (ensures result x p256 before random own aux hy == A.result x p256 before random own aux) =
  match random,own,aux with
  | Some r,Some sk,Some p -> start_classical x p256 before.cs_model.model_config r sk p (B.zeros 96)
  | _ -> ()

let issue_classical (x:X.functions) (p256:Hello.p256_public_function) (before:CS.connection_state)
  (fuel:pos) (available cap:nat) (random own:draw) (aux:draw{not KEX.client_offers_hybrid}) (hy:hybrid_draw)
  : Lemma (issue x p256 before fuel available cap random own aux hy ==
      A.issue x p256 before fuel available cap random own aux) =
  result_classical x p256 before random own aux hy

let start_draws (x:X.functions) (p256:Hello.p256_public_function) (cfg:CS.connection_config)
  (random own aux:B.bytes_of_len 32) (hy:B.bytes_of_len 96)
  : Lemma (CLH.start_draws (start x p256 cfg random own aux hy) ==
      samples (Some random) (Some own) (Some aux) (Some hy))
  = assert (CLH.start_draws (start x p256 cfg random own aux hy) ==
      L.append [{RT.width=32;RT.value=Some random}; {RT.width=32;RT.value=Some own};
        {RT.width=32;RT.value=Some aux}]
        (if KEX.client_offers_hybrid then [{RT.width=96;RT.value=hybrid_private hy}] else []))
      by (FStar.Tactics.norm [delta_only [`%CLH.start_draws; `%CLH.startup_draws; `%start; `%A.start]; iota; zeta];
          FStar.Tactics.smt ())

let response (x:X.functions{X.realizes x}) (p256:Hello.p256_public_function{Hello.realizes_p256 p256})
  (before:CS.connection_state{Q.client_start_ready before})
  (random own aux:draw) (hy:hybrid_draw)
  : Lemma (let after,resp = result x p256 before random own aux hy in
    HL.startup_response before after resp (samples random own aux hy)) =
  let ds = samples random own aux hy in
  match random,own,aux,filler hy with
  | Some r,Some sk,Some p,Some h ->
    let st = start x p256 before.cs_model.model_config r sk p h in
    Seq.lemma_eq_intro (x.public sk) (C.x25519_public_from_private sk);
    Seq.lemma_eq_intro (p256 p) (C.p256_public_from_private p);
    (if KEX.client_offers_hybrid then
      Seq.lemma_eq_intro (x.X.kem.HK.client_public h) (KX.kex_client_public C.KexX25519MLKEM768 h));
    assert (CM.can_start_handshake before st);
    start_draws x p256 before.cs_model.model_config r sk p h;
    assert (CLH.start_draws st == ds);
    assert (CLH.successful_draws ds)
  | _,_,_,_ -> assert (not (CLH.successful_draws ds))

let unique (x:X.functions{X.realizes x}) (p256:Hello.p256_public_function{Hello.realizes_p256 p256})
  (before after:CS.connection_state) (resp:CT.client_response)
  (r sk aux:draw) (hy:hybrid_draw)
  : Lemma (requires HL.startup_response before after resp (samples r sk aux hy))
    (ensures result x p256 before r sk aux hy == (after,resp)) =
  let ds = samples r sk aux hy in
  if resp.status = CT.StepOk then (
    let st = FStar.IndefiniteDescription.indefinite_description_ghost CS.handshake_start (fun st ->
      after == CM.started_handshake_state before st /\ CM.can_start_handshake before st /\
      Some? st.CS.start_client_hybrid_private == KEX.client_offers_hybrid /\
      (not KEX.client_offers_hybrid ==> st.start_client_hybrid_public == CS.start_hybrid_absent) /\
      ds == CLH.start_draws st /\ CLH.successful_draws ds) in
    assert (CLH.start_draws st == L.append [{RT.width=32;value=Some st.start_client_random};
      {RT.width=32;value=st.start_client_key_share_private};{RT.width=32;value=st.start_client_p256_private}]
      (if KEX.client_offers_hybrid then [{RT.width=96;RT.value=st.start_client_hybrid_private}] else []))
      by (FStar.Tactics.norm [delta_only [`%CLH.start_draws; `%CLH.startup_draws]; iota; zeta]; FStar.Tactics.smt ());
    match r,sk,aux,filler hy with
    | Some random,Some own,Some p,Some h ->
      Seq.lemma_eq_elim st.start_server_name before.cs_model.model_config.config_server_name;
      Seq.lemma_eq_elim st.start_client_key_share_public (C.x25519_public_from_private own);
      Seq.lemma_eq_elim st.start_client_p256_public (C.p256_public_from_private p);
      (if KEX.client_offers_hybrid then begin
        assert (st.start_client_hybrid_private == Some h);
        Seq.lemma_eq_elim st.start_client_hybrid_public (KX.kex_client_public C.KexX25519MLKEM768 h);
        assert (st.start_client_hybrid_public == hybrid_public x h)
      end else assert (st.start_client_hybrid_private == None));
      assert (st == start x p256 before.cs_model.model_config random own p h)
    | _,_,_,_ -> false_elim ())
  else match r,sk,aux,filler hy with | Some _,Some _,Some _,Some _ -> false_elim () | _,_,_,_ -> ()

let unpack (o:S.outcome) : v:(draw & draw & draw & hybrid_draw){
  let r,sk,p,hy = v in o.draws == samples r sk p hy} =
  if KEX.client_offers_hybrid then begin
    assert (S.widths == [32;32;32;96])
      by (FStar.Tactics.norm [delta_only [`%S.widths; `%L.append]; iota; zeta]; FStar.Tactics.smt ());
    match o.draws with
    | [r;x;p;h] -> r.value,x.value,p.value,h.value
  end else begin
    assert (S.widths == [32;32;32])
      by (FStar.Tactics.norm [delta_only [`%S.widths; `%L.append]; iota; zeta]; FStar.Tactics.smt ());
    match o.draws with
    | [r;x;p] -> r.value,x.value,p.value,None
  end

let unpack_classical (o:S.outcome{not KEX.client_offers_hybrid})
  : Lemma (let r,sk,p,_ = unpack o in (r,sk,p) == A.unpack o) = ()

let emit (x:X.functions) (p256:Hello.p256_public_function)
  (before:CS.connection_state) (fuel:pos) (available cap:nat) (o:S.outcome) =
  let r,sk,p,hy = unpack o in issue x p256 before fuel available cap r sk p hy

let emit_classical (x:X.functions) (p256:Hello.p256_public_function)
  (before:CS.connection_state{not KEX.client_offers_hybrid}) (fuel:pos) (available cap:nat) (o:S.outcome)
  : Lemma (emit x p256 before fuel available cap o == A.emit x p256 before fuel available cap o) =
  unpack_classical o;
  let r,sk,p,hy = unpack o in
  issue_classical x p256 before fuel available cap r sk p hy

private let map (#a #b:Type0) (f:a -> b) (d:N.law a) : e:N.law b{e == D.map f d} =
  D.expect_map_as d f (fun (_:b) -> 1.0R) (fun (_:a) -> 1.0R);
  D.map f d

let run (policy:Rng.failure_policy) (history:N.rng_history) (x:X.functions) (p256:Hello.p256_public_function)
  (before:CS.connection_state{Q.client_start_ready before})
  (fuel:pos) (available cap:nat) : d:N.law (K.cursor & N.quantum CS.connection_state N.Client available cap){
    d == D.map (emit x p256 before fuel available cap) (A.sample policy history)} =
  map (emit x p256 before fuel available cap) (A.sample policy history)

let run_classical (policy:Rng.failure_policy) (history:N.rng_history) (x:X.functions) (p256:Hello.p256_public_function)
  (before:CS.connection_state{Q.client_start_ready before /\ not KEX.client_offers_hybrid})
  (fuel:pos) (available cap:nat)
  : Lemma (run policy history x p256 before fuel available cap == A.run policy history x p256 before fuel available cap)
  = FStar.Classical.forall_intro (emit_classical x p256 before fuel available cap);
    D.bind_ext (A.sample policy history)
      (fun v -> D.Return (emit x p256 before fuel available cap v))
      (fun v -> D.Return (A.emit x p256 before fuel available cap v))
