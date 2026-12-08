module Atlas.KeySchedule.ActivePairHybridStartupGame

(* The hybrid twin of [ActivePairStartupGame]: the client startup of the
   shipped build ([KEX.client_offers_hybrid]) as a Core program.

   The startup draws the random, the X25519 and P-256 exponents, and the
   96-byte X25519MLKEM768 initiator seed.  The X25519 exponent is Core
   Generate 29 and the hybrid seed is Core Generate 28
   ([ActiveFocusedHybridStartup]); the receipt erases both private
   exponents, so it is computed from the Core public values only
   ([hissued]).  [exact]: the native startup law
   ([ActiveBufferedEndpoint.offer_client_start]) scores exactly as the Core
   program. *)

open FStar.Real
module F = Atlas.KeySchedule.ActiveFocusedStartup
module HF = Atlas.KeySchedule.ActiveFocusedHybridStartup
module A = Atlas.KeySchedule.ActiveFocusedHybridDH
module G0 = Atlas.KeySchedule.ActivePairStartupGame
module Start = Atlas.KeySchedule.ActiveClientStart
module StartOffer = Atlas.KeySchedule.ActiveClientStartOffer
module S = Atlas.KeySchedule.ClientStartupSampling
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module CK = Atlas.KeySchedule.ActiveClientClock
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module DH = Atlas.KeySchedule.DH
module MDH = Atlas.KeySchedule.MultiDH
module HDX = Atlas.KeySchedule.HybridDHExecution
module P = Atlas.KeySchedule.ClientHelloSampling
module N = Atlas.KeySchedule.ActiveHandshake
module RT = TLS13.Crypto.RandomTrace
module R = Atlas.KeySchedule.RandomTrace
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module KEX = TLS13.KEX
module O = SSProve.Oracle
module D = SSProve.Distribution
module St = SSProve.Stopped
module B = TLS13.Bytes

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

type receipt = G0.receipt

(* Both private exponents are erased (the hybrid one to a fixed placeholder,
   since its presence selects the hybrid key share); the ClientHello is
   unchanged. *)
let placeholder (o:option (B.bytes_of_len 96)) : option (B.bytes_of_len 96) =
  match o with None -> None | Some _ -> Some (B.zeros 96)
let herase (v:CS.handshake_start) =
  {v with CS.start_client_key_share_private=None; start_client_hybrid_private=placeholder v.CS.start_client_hybrid_private}
let public_hello (v:CS.handshake_start) : Lemma (CM.client_hello_of_start (herase v) == CM.client_hello_of_start v) =
  assert (Some? (herase v).CS.start_client_hybrid_private == Some? v.CS.start_client_hybrid_private);
  assert (CM.client_hello_of_start (herase v) == CM.client_hello_of_start v)
    by (FStar.Tactics.norm [delta_only [`%CM.client_hello_of_start]; zeta]; FStar.Tactics.smt ())

let hproject (#av #cap:nat) (q:N.quantum E.local N.Client av cap) : receipt =
  {G0.reply=N.Output q.emitted q.outcome;draws=q.draws;
   offer=(match q.outcome,q.local'.conn.cs_model.model_handshake.hs_start with
    | N.Running,Some v -> Some (herase v) | _ -> None)}

let hissued (p:P.p256_public_function) (cfg:CS.connection_config) (r:F.draw) (pk:option nat) (aux:F.draw)
  (c:option nat) : receipt =
  let draws = [(32,Some? r);(32,Some? pk);(32,Some? aux);(96,Some? c)] in
  match r,pk,aux,c with
  | Some random,Some y,Some v,Some hc ->
    let offer:CS.handshake_start =
      {start_server_name=cfg.config_server_name;start_cipher_suites=cfg.config_cipher_suites;
       start_signature_schemes=cfg.config_signature_schemes;start_client_random=random;
       start_client_key_share_private=None;start_client_key_share_public=DH.decode y;
       start_client_p256_private=Some v;start_client_p256_public=p v;
       start_client_hybrid_private=Some (B.zeros 96);start_client_hybrid_public=DH.decode_n 1216 hc} in
    {G0.reply=N.Output B.empty N.Running;draws;offer=Some offer}
  | _,_,_,_ -> {G0.reply=N.Output B.empty N.Failure;draws;offer=None}

let hsend (p:P.p256_public_function) (cfg:CS.connection_config) (r:F.draw) (pk:option nat) (aux:F.draw)
  (c:option nat) : A.code receipt =
  O.Ret (hissued p cfg r pk aux c)

type hendpoint (fuel:pos) = ep:E.local{ep.pc == E.Client (CK.Tick fuel) /\ E.synchronized ep /\
  TLS13.Spec.StateMachine.Reachability.connection_state_consistent ep.conn /\
  TLS13.Impl.ConnectionState.Queries.client_start_ready ep.conn /\ KEX.client_offers_hybrid}

#push-options "--fuel 6 --ifuel 2"
let hagrees (fuel:pos) (ep:hendpoint fuel) (f:X.functions) (p:P.p256_public_function) (av cap:nat)
  (r x aux:F.draw) (c:HF.hdraw) :
  Lemma (let out = StartOffer.issue f p ep.conn fuel av cap r x aux c in
    hproject (E.retain ep out) == hissued p ep.conn.cs_model.model_config r (F.pk f x) aux (HF.hpk f c)) =
  match r,x,aux,c with
  | Some _,Some sk,Some _,Some hy ->
    DH.roundtrip (f.X.public sk);
    MDH.encode_roundtrip (f.X.kem.K.client_public hy)
  | _,_,_,_ -> ()
#pop-options

let score_at (#av #cap:nat) (test:receipt -> Tot real) (q:N.quantum E.local N.Client av cap) = test (hproject q)

let exact (fuel:pos) (ep:hendpoint fuel) (f:X.functions{X.realizes f}) (p:P.p256_public_function) (av cap:nat)
  (pr:TLS.Crypto.primitives) (pq:bool) (parse:TLS.Check.transcript) (s:TLS.Components.state)
  (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (hist:RT.trace) (test:receipt -> Tot real) :
  Lemma (let h = RT.public_history hist in
    D.expect (E.offer_client_start ep policy h f p av cap) (score_at #av #cap test) ==
    D.expect (St.run (HF.startup policy h (hsend p ep.conn.cs_model.model_config)) (A.step pr f pq parse) s)
      (G0.observe test)) =
  let h = RT.public_history hist in let k = hsend p ep.conn.cs_model.model_config in
  let E.Client (CK.Tick actual) = ep.pc in
  assert (actual == fuel);
  let pack : (CK.cursor & N.quantum CS.connection_state N.Client av cap) -> N.quantum E.local N.Client av cap =
    E.retain ep #av #cap in
  let emit : S.outcome -> (CK.cursor & N.quantum CS.connection_state N.Client av cap) =
    StartOffer.emit f p ep.conn fuel av cap in
  let score (o:S.outcome) = test (hproject (pack (emit o))) in
  let each (r x aux:F.draw) (c:HF.hdraw) : Lemma (score (S.observed (S.hybrid_samples r x aux c)) ==
    HF.leaf4 pr f pq parse s k (G0.observe test) r x aux c) =
    hagrees fuel ep f p av cap r x aux c in
  FStar.Classical.forall_intro_4 each;
  HF.exact pr f pq parse s rng policy hist k (G0.observe test) score;
  Start.sampling rng policy hist;
  let d = StartOffer.run policy h f p ep.conn fuel av cap in
  let native = E.offer_client_start ep policy h f p av cap in
  assert (d == D.map (StartOffer.emit f p ep.conn fuel av cap) (Start.sample policy h));
  assert (native == D.map #(CK.cursor & N.quantum CS.connection_state N.Client av cap)
    #(N.quantum E.local N.Client av cap) (E.retain ep #av #cap) d);
  let base (v:CK.cursor & N.quantum CS.connection_state N.Client av cap) = test (hproject (pack v)) in
  D.expect_map_as (Start.sample policy h) (StartOffer.emit f p ep.conn fuel av cap) base score;
  D.expect_map_as d (E.retain ep #av #cap) (score_at #av #cap test) base
