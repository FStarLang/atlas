module Atlas.KeySchedule.ActivePairStartupGame

open FStar.Real
module F = Atlas.KeySchedule.ActiveFocusedStartup
module A = Atlas.KeySchedule.ActiveFocusedDH
module Start = Atlas.KeySchedule.ActiveClientStart
module S = Atlas.KeySchedule.ClientStartupSampling
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module CK = Atlas.KeySchedule.ActiveClientClock
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module P = Atlas.KeySchedule.ClientHelloSampling
module N = Atlas.KeySchedule.ActiveHandshake
module RT = TLS13.Crypto.RandomTrace
module R = Atlas.KeySchedule.RandomTrace
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module O = SSProve.Oracle
module D = SSProve.Distribution
module St = SSProve.Stopped
module B = TLS13.Bytes

// The reduction retains the separate P-256 draw, not the selected X25519
// exponent. The offer is private state: startup itself emits no bytes.
type receipt = {reply:N.reply; draws:N.rng_history; offer:option CS.handshake_start}
let erase (v:CS.handshake_start) = {v with start_client_key_share_private=None}
let public_hello (v:CS.handshake_start) : Lemma (CM.client_hello_of_start (erase v) == CM.client_hello_of_start v) =
  assert (CM.client_hello_of_start (erase v) == CM.client_hello_of_start v) by (FStar.Tactics.trefl ())

let project (#av #cap:nat) (q:N.quantum E.local N.Client av cap) : receipt =
  {reply=N.Output q.emitted q.outcome;draws=q.draws;
   offer=(match q.outcome,q.local'.conn.cs_model.model_handshake.hs_start with
    | N.Running,Some v -> Some (erase v) | _ -> None)}

let issued (p:P.p256_public_function) (cfg:CS.connection_config) (r:F.draw) (pk:option nat) (aux:F.draw) : receipt =
  let draws = [(32,Some? r);(32,Some? pk);(32,Some? aux)] in
  match r,pk,aux with
  | Some random,Some y,Some v ->
    let offer:CS.handshake_start =
      {start_server_name=cfg.config_server_name;start_cipher_suites=cfg.config_cipher_suites;
       start_signature_schemes=cfg.config_signature_schemes;start_client_random=random;
       start_client_key_share_private=None;start_client_key_share_public=DH.decode y;
       start_client_p256_private=Some v;start_client_p256_public=p v;
       start_client_hybrid_private=None;start_client_hybrid_public=CS.start_hybrid_absent} in
    {reply=N.Output B.empty N.Running;draws;offer=Some offer}
  | _,_,_ -> {reply=N.Output B.empty N.Failure;draws;offer=None}

let send (p:P.p256_public_function) (cfg:CS.connection_config) (r:F.draw) (pk:option nat) (aux:F.draw) : A.code receipt =
  O.Ret (issued p cfg r pk aux)

type endpoint (fuel:pos) = ep:E.local{ep.pc == E.Client (CK.Tick fuel) /\ E.synchronized ep /\
  TLS13.Spec.StateMachine.Reachability.connection_state_consistent ep.conn /\
  TLS13.Impl.ConnectionState.Queries.client_start_ready ep.conn /\ not TLS13.KEX.client_offers_hybrid}

let agrees (fuel:pos) (ep:endpoint fuel) (f:X.functions) (p:P.p256_public_function) (av cap:nat) (r x aux:F.draw) :
  Lemma (let out = Start.issue f p ep.conn fuel av cap r x aux in
    project (E.retain ep out) == issued p ep.conn.cs_model.model_config r (F.pk f x) aux) =
  match r,x,aux with | Some _,Some sk,Some _ -> DH.roundtrip (f.public sk) | _,_,_ -> ()

let observe (test:receipt -> Tot real) (z:St.result (receipt & TLS.Components.state)) =
  match z with | St.Normal rs -> test (fst rs) | St.Win -> 0.0R

let score_at (#av #cap:nat) (test:receipt -> Tot real) (q:N.quantum E.local N.Client av cap) = test (project q)

let exact (fuel:pos) (ep:endpoint fuel) (f:X.functions) (p:P.p256_public_function) (av cap:nat)
  (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (s:TLS.Components.state)
  (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (hist:RT.trace) (test:receipt -> Tot real) :
  Lemma (let h = RT.public_history hist in
    D.expect (E.client_start ep policy h f p av cap) (score_at #av #cap test) ==
    D.expect (St.run (F.startup policy h (send p ep.conn.cs_model.model_config)) (A.step pr f parse) s) (observe test)) =
  let h = RT.public_history hist in let k = send p ep.conn.cs_model.model_config in
  let E.Client (CK.Tick actual) = ep.pc in
  assert (actual == fuel);
  let pack : (CK.cursor & N.quantum CS.connection_state N.Client av cap) -> N.quantum E.local N.Client av cap =
    E.retain ep #av #cap in
  let emit : S.outcome -> (CK.cursor & N.quantum CS.connection_state N.Client av cap) =
    Start.emit f p ep.conn fuel av cap in
  let score (o:S.outcome) = test (project (pack (emit o))) in
  let each (r x aux:F.draw) : Lemma (score (S.observed (S.classical_samples r x aux)) ==
    D.expect (St.run (k r (F.pk f x) aux) (A.step pr f parse) (F.state f s x)) (observe test)) =
    agrees fuel ep f p av cap r x aux in
  FStar.Classical.forall_intro_3 each;
  F.exact pr f parse s rng policy hist k (observe test) score;
  Start.sampling rng policy hist;
  let d = Start.run policy h f p ep.conn fuel av cap in
  let native = E.client_start ep policy h f p av cap in
  assert (d == D.map (Start.emit f p ep.conn fuel av cap) (Start.sample policy h));
  assert (native == D.map #(CK.cursor & N.quantum CS.connection_state N.Client av cap)
    #(N.quantum E.local N.Client av cap) (E.retain ep #av #cap) d);
  let base (v:CK.cursor & N.quantum CS.connection_state N.Client av cap) = test (project (pack v)) in
  D.expect_map_as (Start.sample policy h) (Start.emit f p ep.conn fuel av cap) base score;
  D.expect_map_as d (E.retain ep #av #cap) (score_at #av #cap test) base
