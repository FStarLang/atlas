module Atlas.KeySchedule.ActivePairHelloGame

open FStar.Real
module A = Atlas.KeySchedule.ActiveFocusedDH
module F = Atlas.KeySchedule.ActiveFocusedRefresh
module Hello = Atlas.KeySchedule.ActivePairHello
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module M = Atlas.KeySchedule.ActiveMixedRefresh
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Stop = Atlas.KeySchedule.ActiveServerRefreshStop
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module R = Atlas.KeySchedule.ActiveRefreshProgram
module RR = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module P = Atlas.KeySchedule.ActiveTraceProjection
module N = Atlas.KeySchedule.ActiveHandshake
module C = TLS13.Crypto.Spec
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module O = SSProve.Oracle
module D = SSProve.Distribution
module S = SSProve.Stopped
module B = TLS13.Bytes
module Seq = FStar.Seq
module K = Atlas.KeySchedule.ActiveServerClock
module Sentinel = TLS13.Wire.Generated.ServerHello_body
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module Address = Atlas.KeySchedule.ActiveReportHandle
module Install = Atlas.KeySchedule.ActiveFinishedInstall
module Enc = Atlas.KeySchedule.Encoding
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module InstallKeys = Atlas.KeySchedule.ServerKeyInstallation
module CS = TLS13.Spec.StateMachine
module Keys = TLS13.Keys

// The transcript and server public share are private continuation data.
// Only the capped bytes and status form the scheduler's network reply.
type receipt = {reply:N.reply; issued:option (nat & B.bytes)}
let failed : receipt = {reply=N.Output B.empty N.Failure;issued=None}
type builder = C.secret -> C.secret -> Tot Hello.result

let finish (build:builder) (ready room:bool) (cap:nat) (fuel:pos) (random:C.secret) (pk:nat) : receipt =
  if not ready || not room || random = Sentinel.serverHello_body_cst then failed else
  let out = build random (DH.decode pk) in
  {reply=N.Output (Hello.bytes out cap) (Hello.status out cap fuel);issued=Some (pk,out.transcript)}

let sent (build:builder) (ready room:bool) (cap:nat) (fuel:pos) (r:F.nonce) (pk:nat) (_:F.aux) : A.code receipt =
  O.Ret (finish build ready room cap fuel r pk)
let turn (w:D.weight) (build:builder) (ready room:bool) (cap:nat) (fuel:pos) : A.code receipt =
  F.refresh w (O.Ret failed) (sent build ready room cap fuel)

let observed (observe:receipt -> Tot real) (z:S.result (receipt & TLS.Components.state)) =
  match z with | S.Normal rs -> observe (fst rs) | S.Win -> 0.0R

let native (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel) (av cap:nat) (d:R.draw) : GTot receipt =
  let q = M.issue src fuel ep av cap d in let hs = q.local'.conn.cs_model.model_handshake in
  let key = match hs.hs_server_hello with | None -> None | Some sh ->
    match TLS13.Spec.StateMachine.server_hello_kex sh with
    | Some (|C.KexX25519,pk|) -> if B.length pk = 32 then Some (DH.encode pk,hs.hs_transcript) else None
    | _ -> None in
  {reply=N.Output q.emitted q.outcome;issued=key}

let exponent (v:B.bytes_of_len 128) : C.x25519_private = Seq.slice v 32 64

let peer_receipt (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel) (av cap:nat)
  (f:X.functions{X.realizes f}) (peer:C.x25519_public{Hello.peer_selected ep.conn peer})
  (build:builder) (d:R.draw) :
  Lemma (requires not (BH.uses_hybrid_flight ep.conn) /\ (forall r pk. build r pk == Hello.produce (Hello.header_of ep.conn) r pk))
    (ensures native src fuel ep av cap d == (match d with | None -> failed | Some v ->
      if None? (f.shared (exponent v) peer) then failed else
      finish build (SH.ready ep.conn) (SH.send_room ep.conn) cap fuel (Seq.slice v 0 32) (DH.encode (f.public (exponent v))))) =
  let st = ep.conn in let q = M.issue src fuel ep av cap d in
  TLS13.ConnectionState.ServerHelloSelectionLink.lemma_consistent_server_hello_none_pre_send st;
  match Stop.reason st d with
  | Some why -> (match why with | TLS13.Impl.Server.HandshakeTrace.RefreshRandomFailed
    | TLS13.Impl.Server.HandshakeTrace.RefreshSelectionNotReady | TLS13.Impl.Server.HandshakeTrace.RefreshSentinelCollision ->
    (match d with | None | Some _ -> assert (q.outcome == N.Failure)))
  | None ->
    let Some v = d in let r = Seq.slice v 0 32 in let seed = exponent v in let pk = f.public seed in
    match q.local'.pc with | E.Client _ -> false_elim () | E.Server _ ->
    if None? (f.shared seed peer) then (
      Hello.rejected_peer st peer f v cap av fuel;
      let Some sel = SH.selection st v in
      let selected = TLS13.Impl.ConnectionState.Model.selected_server_parameters_state st sel in
      assert (q.local'.conn == TLS13.Impl.ConnectionState.Model.local_fail_state selected TLS13.Impl.ConnectionState.Model.tls_unexpected_message_error))
    else (
      Hello.accepted_peer st peer f v cap av fuel;
      let Some (pc,base) = SH.quantum st v fuel av cap in let Some (sent,raw) = SH.produce st v in
      let derived = Some?.v (SH.derive st v) in
      assert (derived.cs_model.model_handshake.hs_server_hello == None);
      if SH.send_room st then (
        assert (P.quantum E.project q == base);
        let hdr = Hello.header_of st in
        let sh = TLS13.Impl.Server.Send.mk_server_hello_witness
          (TLS13.Impl.ConnectionState.Model.named_group_of_kex_group C.KexX25519) r pk hdr.session_id hdr.suite in
        assert (sent.cs_model.model_handshake.hs_server_hello == Some sh);
        Atlas.KeySchedule.ServerHello.constructed r pk hdr.session_id hdr.suite;
        DH.roundtrip pk))

// A fixed public probe never reads the exponent sampled by Core. Only a
// disagreement of the two validity bits, not an invalid peer, is charged.
let probe (f:X.functions) (peer:C.x25519_public) = Some? (f.shared (B.zeros 32) peer)
let probe_mismatch (f:X.functions) (peer:C.x25519_public) (d:R.draw) = match d with
  | None -> false | Some v -> probe f peer <> Some? (f.shared (exponent v) peer)
let peer_turn (w:D.weight) (f:X.functions) (peer:C.x25519_public) (build:builder) (ready room:bool) (cap:nat) (fuel:pos) =
  turn w build (ready && probe f peer) room cap fuel

let probe_reply (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel) (av cap:nat)
  (f:X.functions{X.realizes f}) (peer:C.x25519_public{Hello.peer_selected ep.conn peer})
  (build:builder) (d:R.draw) :
  Lemma (requires not (BH.uses_hybrid_flight ep.conn) /\ (forall r pk. build r pk == Hello.produce (Hello.header_of ep.conn) r pk))
    (ensures not (probe_mismatch f peer d) ==> native src fuel ep av cap d == (match d with | None -> failed | Some v ->
      finish build (SH.ready ep.conn && probe f peer) (SH.send_room ep.conn) cap fuel (Seq.slice v 0 32) (DH.encode (f.public (exponent v))))) =
  peer_receipt src fuel ep av cap f peer build d;
  match d with | None -> () | Some v -> if probe f peer then () else ()

let honest_probe (f:X.functions{X.realizes f}) (client:C.x25519_private) (d:R.draw) :
  Lemma (not (probe_mismatch f (f.public client) d)) =
  X.accepts f (B.zeros 32) client;
  match d with | None -> () | Some v -> X.accepts f (exponent v) client

private let expected (hs:CS.handshake_state) (base:C.secret) (raw:B.bytes) :
  Lemma (requires hs.hs_keys.ks_handshake_secret == Some base /\ hs.hs_transcript == raw)
    (ensures CS.expected_traffic_secret_for_role CS.ServerEndpoint hs CS.TrafficHandshake CS.TrafficWrite ==
       Some (Keys.server_handshake_traffic_secret base (C.sha256 raw)) /\
     CS.expected_traffic_secret_for_role CS.ServerEndpoint hs CS.TrafficHandshake CS.TrafficRead ==
       Some (Keys.client_handshake_traffic_secret base (C.sha256 raw))) = ()

let agrees (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel) (av cap:nat)
  (f:X.functions{X.realizes f}) (client:C.x25519_private) (build:builder) (d:R.draw) :
  Lemma (requires Hello.classical ep.conn client /\ not (BH.uses_hybrid_flight ep.conn) /\
      (forall r pk. build r pk == Hello.produce (Hello.header_of ep.conn) r pk))
    (ensures native src fuel ep av cap d == (match d with | None -> failed | Some v ->
      finish build (SH.ready ep.conn) (SH.send_room ep.conn) cap fuel (Seq.slice v 0 32)
        (DH.encode (f.public (Seq.slice v 32 64)))) /\
      (let q = M.issue src fuel ep av cap d in
       match (native src fuel ep av cap d).issued with
       | None -> Address.address q.local'.conn.cs_model.model_handshake == None
       | Some (pk,raw) -> Address.address q.local'.conn.cs_model.model_handshake ==
         Some (Install.address (DH.encode (f.public client)) pk (Enc.from_bytes raw)) /\
         Corr.transcript_checkpoint_bytes Id.TH_SH q.local'.conn.cs_model.model_handshake == Some raw /\
         q.local'.conn.cs_model.model_handshake.hs_transcript == raw /\
         CS.negotiated_aead_alg q.local'.conn.cs_model.model_handshake == CS.aead_alg_of_cipher_suite (Hello.header_of ep.conn).suite /\
         InstallKeys.pending q.local'.conn /\ Some? d /\
         (q.outcome == N.Running ==> fuel > 1 /\ q.local'.pc == E.Server (K.Tick (fuel-1))) /\
         (let hs = q.local'.conn.cs_model.model_handshake in let y = exponent (Some?.v d) in
          Some? (f.shared client (f.public y)) /\
          (let base = Keys.handshake_secret (Keys.early_secret B.empty) (Some?.v (f.shared client (f.public y))) in
           CS.expected_traffic_secret_for_role CS.ServerEndpoint hs CS.TrafficHandshake CS.TrafficWrite ==
             Some (Keys.server_handshake_traffic_secret base (C.sha256 raw)) /\
           CS.expected_traffic_secret_for_role CS.ServerEndpoint hs CS.TrafficHandshake CS.TrafficRead ==
             Some (Keys.client_handshake_traffic_secret base (C.sha256 raw)))))) =
  let st = ep.conn in let q = M.issue src fuel ep av cap d in
  TLS13.ConnectionState.ServerHelloSelectionLink.lemma_consistent_server_hello_none_pre_send st;
  match Stop.reason st d with
  | Some why -> (match why with | TLS13.Impl.Server.HandshakeTrace.RefreshRandomFailed
    | TLS13.Impl.Server.HandshakeTrace.RefreshSelectionNotReady | TLS13.Impl.Server.HandshakeTrace.RefreshSentinelCollision ->
    (match d with | None | Some _ -> assert (q.outcome == N.Failure)))
  | None ->
    let Some v = d in let r = Seq.slice v 0 32 in let seed = Seq.slice v 32 64 in let pk = f.public seed in
    DH.roundtrip pk; Hello.native st client f v cap av fuel;
    let Some (pc,base) = SH.quantum st v fuel av cap in let Some (sent,raw) = SH.produce st v in
    let derived = Some?.v (SH.derive st v) in
    assert (derived.cs_model.model_handshake.hs_server_hello == None);
    let hdr = Hello.header_of st in
    let sh = TLS13.Impl.Server.Send.mk_server_hello_witness
      (TLS13.Impl.ConnectionState.Model.named_group_of_kex_group C.KexX25519) r pk hdr.session_id hdr.suite in
    assert (sent.cs_model.model_handshake.hs_server_hello == Some sh);
    Atlas.KeySchedule.ServerHello.constructed r pk hdr.session_id hdr.suite;
    assert (TLS13.Spec.StateMachine.server_hello_kex sh == Some (|C.KexX25519,pk|));
    match q.local'.pc with | E.Client _ -> false_elim () | E.Server _ ->
    if SH.send_room st then (
      assert (P.quantum E.project q == base);
      Atlas.KeySchedule.ActivePairCheckpoint.before st;
      InstallKeys.uninstalled_at_client_hello st;
      DH.honest_shared f client seed;
      C.lemma_x25519_shared_agreement client seed (f.public client) pk;
      let shared = Some?.v (f.shared client pk) in
      let sel = Some?.v (SH.selection st v) in
      let selected = TLS13.Impl.ConnectionState.Model.selected_server_parameters_state st sel in
      assert (InstallKeys.uninstalled selected);
      assert (derived == TLS13.Impl.ConnectionState.Model.derived_shared_secret_state selected shared);
      assert (InstallKeys.uninstalled derived);
      assert (InstallKeys.uninstalled sent);
      assert (derived.cs_model.model_handshake.hs_keys.ks_shared_secret == Some (shared <: C.kex_shared_secret_any));
      Atlas.KeySchedule.Reachable.base_secrets sent shared;
      assert (InstallKeys.pending sent);
      assert (q.local'.conn == sent /\ q.local'.pc == E.Server pc);
      Hello.live_cursor st v fuel av cap;
      expected sent.cs_model.model_handshake (Keys.handshake_secret (Keys.early_secret B.empty) shared)
        (Hello.produce hdr r pk).transcript;
      assert (sent.cs_model.model_handshake.hs_client_hello == st.cs_model.model_handshake.hs_client_hello);
      assert (Corr.transcript_checkpoint_bytes Id.TH_SH sent.cs_model.model_handshake == Some (Hello.produce hdr r pk).transcript);
      assert (build r pk == Hello.produce hdr r pk))
    else assert (q.local'.conn == derived /\ q.outcome == N.Failure /\ q.emitted == B.empty)

let sizes (v:B.bytes_of_len 128) : Lemma
  (B.length (Seq.slice v 0 32) == 32 /\ B.length (Seq.slice v 32 64) == 32 /\ B.length (Seq.slice v 64 128) == 64) = ()

let exact (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel) (av cap:nat) (client:C.x25519_private)
  (p:TLS.Crypto.primitives) (f:X.functions{X.realizes f}) (parse:TLS.Check.transcript) (s:TLS.Components.state)
  (rng:RR.source) (policy:RR.failure_policy{RR.per_call rng policy}) (hist:RT.trace)
  (build:builder) (observe:receipt -> Tot real) (score:R.draw -> Tot real) :
  Lemma (requires Hello.classical ep.conn client /\ not (BH.uses_hybrid_flight ep.conn) /\
    (forall r pk. build r pk == Hello.produce (Hello.header_of ep.conn) r pk) /\
    (forall d. score d == observe (native src fuel ep av cap d)))
    (ensures (let prog = turn (policy (RT.public_history hist) 128) build (SH.ready ep.conn) (SH.send_room ep.conn) cap fuel in
      D.expect (S.run prog (A.step p f parse) s)
        (observed observe) == D.expect (rng hist 128) score)) =
  let ready = SH.ready ep.conn in let room = SH.send_room ep.conn in
  let test = observed observe in
  let k = sent build ready room cap fuel in
  F.exact p f parse s rng policy hist (O.Ret failed) k test;
  let eval (d:option (B.bytes_of_len 128)) = match d with | None -> D.expect (S.run (O.Ret failed) (A.step p f parse) s) test | Some v ->
    sizes v; F.success p f parse s k test (Seq.slice v 0 32) (Seq.slice v 32 64) (Seq.slice v 64 128) in
  let one (d:R.draw) : Lemma (eval d == score d) =
    agrees src fuel ep av cap f client build d; match d with | None | Some _ -> () in
  FStar.Classical.forall_intro one;
  D.expect_ext (rng hist 128) eval score
