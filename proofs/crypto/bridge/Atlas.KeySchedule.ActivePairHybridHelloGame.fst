module Atlas.KeySchedule.ActivePairHybridHelloGame

(* The hybrid twin of [ActivePairHelloGame]: the server's flight turn on the
   X25519MLKEM768 path, answering an honest client hybrid share.

   [hnative] is the receipt the buffered driver produces for a 128-byte
   draw ([ActiveMixedRefresh.issue] on the hybrid path): the capped bytes,
   the status, and, once a hybrid ServerHello is stored, the Core address
   [DH.response_encode client server] of the responder share together with
   the transcript.  [hturn] is the Core program: it samples the ServerHello
   random and the auxiliary bytes, then lets Core's responder
   Generate(30 + client) draw the 64-byte server key
   ([ActiveFocusedHybridRefresh]).  [hagrees] shows the receipt depends
   only on the random and the Core share, and [hexact] that running
   [hturn] in the Core game equals the expectation over the real draw. *)

open FStar.Real
module A = Atlas.KeySchedule.ActiveFocusedHybridDH
module F = Atlas.KeySchedule.ActiveFocusedHybridRefresh
module G = Atlas.KeySchedule.ActivePairHelloGame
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
module KX = TLS13.Crypto.Kex.Spec
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module DH = Atlas.KeySchedule.DH
module Share = Atlas.KeySchedule.HybridServerShare
module HSF = Atlas.KeySchedule.HybridServerFlight
module Flight = Atlas.KeySchedule.ActiveHybridFlight
module O = SSProve.Oracle
module D = SSProve.Distribution
module S = SSProve.Stopped
module B = TLS13.Bytes
module Seq = FStar.Seq
module CL = TLS13.ConnectionLog
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module Sentinel = TLS13.Wire.Generated.ServerHello_body
module GNG = TLS13.Wire.Generated.NamedGroup
module SerH = TLS13.Impl.Serializer.Handshake
module Send = TLS13.Impl.Server.Send
module Msg = TLS13.Messages
module Wire = TLS13.Wire.Spec
module Clock = Atlas.KeySchedule.ActiveServerClock
module Bounds = TLS13.Impl.ConnectionState.Bounds

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

(* The hybrid ServerHello and its transcript (junk outside the driver's
   domain: a sentinel random or an over-long session id). *)
let hvalid (v:Hello.header) (random:C.secret) : bool =
  random <> Sentinel.serverHello_body_cst && B.length v.Hello.session_id <= 32

let hmessage (v:Hello.header) (random:C.secret{hvalid v random}) (share:K.server_share) =
  SerH.poc_canonical_sh random share v.Hello.session_id GNG.X25519mlkem768 v.Hello.suite

let hproduce (v:Hello.header) (random:C.secret) (share:K.server_share) : GTot Hello.result =
  if hvalid v random then
    let msg = Msg.ServerHello (hmessage v random share) in
    {Hello.transcript=B.append v.Hello.prior (Wire.serialize_handshake msg);
     Hello.wire=CS.serialized_cleartext_tls_message (Msg.TlsHandshake msg)}
  else {Hello.transcript=B.empty; Hello.wire=B.empty}

type hbuilder = C.secret -> K.server_share -> Tot Hello.result

(* Room for the 1210-byte hybrid ServerHello. *)
let hroom (st:CS.connection_state) : bool =
  None? st.cs_model.model_handshake.hs_server_hello &&
  B.length st.cs_model.model_handshake.hs_transcript + 1210 <= Bounds.max_transcript_len

(* The receipt for the random and the Core responder address [pk]. *)
let hfinish (build:hbuilder) (ready room:bool) (cap:nat) (fuel:pos) (random:C.secret) (pk:nat) : G.receipt =
  if not ready || not room || random = Sentinel.serverHello_body_cst then G.failed else
  let out = build random (DH.responder_part pk) in
  {G.reply=N.Output (Hello.bytes out cap) (Hello.status out cap fuel); G.issued=Some (pk,out.Hello.transcript)}

let hsent (build:hbuilder) (ready room:bool) (cap:nat) (fuel:pos) : F.next G.receipt =
  fun r pk _ -> O.Ret (hfinish build ready room cap fuel r pk)

let hturn (w:D.weight) (build:hbuilder) (client:K.client_share) (ready room:bool) (cap:nat) (fuel:pos)
  : A.code G.receipt =
  F.refresh w (O.Ret G.failed) client (hsent build ready room cap fuel)

(* The driver's receipt: the stored hybrid ServerHello names the Core
   responder address of its share for the stored client share. *)
let hkey (hs:CS.handshake_state) : option (nat & B.bytes) =
  match hs.CS.hs_server_hello, hs.CS.hs_client_hello with
  | Some sh, Some ch ->
    (match CS.server_hello_hybrid_share sh, CS.client_hello_hybrid_key_share ch with
     | Some share, Some cs -> Some (DH.response_encode cs share, hs.CS.hs_transcript)
     | _ -> None)
  | _ -> None

let hnative (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel) (av cap:nat) (d:R.draw) : GTot G.receipt =
  let q = M.issue src fuel ep av cap d in
  {G.reply=N.Output q.N.emitted q.N.outcome; G.issued=hkey q.N.local'.E.conn.cs_model.model_handshake}

(* The value the Core program assigns to a draw. *)
let hexpected (f:X.functions) (build:hbuilder) (ready room:bool) (cap:nat) (fuel:pos)
  (client:K.client_share) (d:R.draw) : G.receipt =
  match d with
  | None -> G.failed
  | Some v ->
    match f.X.kem.K.respond (Share.seed v) client with
    | Some server -> hfinish build ready room cap fuel (Seq.slice v 0 32) (DH.response_encode client server)
    | None -> G.failed

private let header_derived (st after:CS.connection_state) : Lemma
  (requires after.cs_model.model_handshake.hs_client_hello == st.cs_model.model_handshake.hs_client_hello)
  (ensures CM.stored_client_hello_session_id after == CM.stored_client_hello_session_id st /\
    CM.server_selected_suite after == CM.server_selected_suite st) = ()

private let status_ok (out:Hello.result) (cap:nat) (fuel:pos) (t:CS.connection_state) (pc:Clock.cursor) : Lemma
  (requires t.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloSent /\
    (pc == (if cap < B.length out.Hello.wire then Clock.Stop TLS13.Impl.Server.Driver.BufferedWorkflow.HandshakeTransportFailed
            else Clock.boundary (fuel-1) t)))
  (ensures Clock.public_status pc == Hello.status out cap fuel /\
    (Clock.public_status pc == N.Running ==> fuel > 1 /\ pc == Clock.Tick (fuel-1))) = ()

#push-options "--z3rlimit 40"
let hagrees (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel) (av cap:nat)
  (f:X.functions{X.realizes f}) (csk:K.client_private) (build:hbuilder) (d:R.draw) :
  Lemma (requires BH.uses_hybrid_flight ep.E.conn /\ HSF.honest_hello f ep.E.conn csk /\
      (forall r sh. build r sh == hproduce (Hello.header_of ep.E.conn) r sh))
    (ensures hnative src fuel ep av cap d ==
      hexpected f build (SH.ready ep.E.conn) (hroom ep.E.conn) cap fuel (f.X.kem.K.client_public csk) d) =
  let st = ep.E.conn in let q = M.issue src fuel ep av cap d in
  let client = f.X.kem.K.client_public csk in
  TLS13.ConnectionState.ServerHelloSelectionLink.lemma_consistent_server_hello_none_pre_send st;
  match Stop.reason st d with
  | Some why -> (match why with | TLS13.Impl.Server.HandshakeTrace.RefreshRandomFailed
    | TLS13.Impl.Server.HandshakeTrace.RefreshSelectionNotReady | TLS13.Impl.Server.HandshakeTrace.RefreshSentinelCollision ->
    (match d with | None -> assert (q.N.outcome == N.Failure) | Some v ->
      assert (q.N.outcome == N.Failure);
      HSF.honest_accepted f csk (Share.seed v)))
  | None ->
    let Some v = d in
    let rnd = CL.raw_slice v 0 32 in let ssk = Share.seed v in
    assert (ssk == CL.raw_slice v 64 128);
    assert (rnd == Seq.slice v 0 32);
    HSF.honest_accepted f csk ssk;
    Share.kex_share f.X.kem ssk client;
    Share.kex_shared f.X.kem ssk client;
    let Some server = f.X.kem.K.respond ssk client in
    let Some ss = KX.kex_server_shared C.KexX25519MLKEM768 ssk client in
    let pk = DH.response_encode client server in
    Atlas.KeySchedule.MultiDH.response_roundtrip client server;
    assert (DH.responder_part pk == server);
    let pc,base = Flight.quantum st v fuel av cap in
    assert (P.quantum E.project q == base);
    let result,t,raw = Flight.flight st v cap in
    let sel = BH.hybrid_selection_of st rnd ssk server in
    let dd = CM.derived_shared_secret_state (CM.selected_server_parameters_state st sel) ss in
    assert (dd.cs_model.model_handshake.hs_client_hello == st.cs_model.model_handshake.hs_client_hello);
    assert (dd.cs_model.model_handshake.hs_server_hello == None);
    assert (dd.cs_model.model_handshake.hs_transcript == st.cs_model.model_handshake.hs_transcript);
    if hroom st then (
      header_derived st dd;
      let hdr = Hello.header_of st in
      let sh = Send.hybrid_server_hello_witness dd rnd server in
      assert (sh == hmessage hdr rnd server);
      SerH.lemma_poc_canonical_sh_hybrid rnd server hdr.Hello.session_id hdr.Hello.suite;
      assert (CS.server_hello_hybrid_share sh == Some server);
      let out = hproduce hdr rnd server in
      assert (raw == out.Hello.wire);
      assert (t == CM.sent_server_hello_state dd sh raw);
      assert (t.cs_model.model_handshake.hs_server_hello == Some sh);
      assert (t.cs_model.model_handshake.hs_client_hello == st.cs_model.model_handshake.hs_client_hello);
      assert (t.cs_model.model_handshake.hs_transcript == out.Hello.transcript);
      assert (t.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloSent);
      status_ok out cap fuel t pc;
      assert (q.N.emitted == Hello.bytes out cap);
      assert (build rnd server == out))
    else (
      assert (result == BH.ServerFlightSendNotReady);
      assert (t == dd);
      assert (q.N.emitted == B.empty))
#pop-options

let hsizes (v:B.bytes_of_len 128) : Lemma
  (B.length (Seq.slice v 0 32) == 32 /\ B.length (Seq.slice v 32 64) == 32 /\ B.length (Seq.slice v 64 128) == 64) = ()

let hexact (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel) (av cap:nat) (csk:K.client_private)
  (p:TLS.Crypto.primitives) (f:X.functions{X.realizes f}) (pq:bool) (parse:TLS.Check.transcript)
  (s:TLS.Components.state) (rng:RR.source) (policy:RR.failure_policy{RR.per_call rng policy}) (hist:RT.trace)
  (build:hbuilder) (observe:G.receipt -> Tot real) (score:R.draw -> Tot real) :
  Lemma (requires BH.uses_hybrid_flight ep.E.conn /\ HSF.honest_hello f ep.E.conn csk /\
    (forall r sh. build r sh == hproduce (Hello.header_of ep.E.conn) r sh) /\
    (forall d. score d == observe (hnative src fuel ep av cap d)))
    (ensures (let client = f.X.kem.K.client_public csk in
      let prog = hturn (policy (RT.public_history hist) 128) build client
        (SH.ready ep.E.conn) (hroom ep.E.conn) cap fuel in
      D.expect (S.run prog (A.step p f pq parse) s) (G.observed observe) == D.expect (rng hist 128) score)) =
  let client = f.X.kem.K.client_public csk in
  let ready = SH.ready ep.E.conn in let room = hroom ep.E.conn in
  let test = G.observed observe in
  let k = hsent build ready room cap fuel in
  Share.honest_initiator f csk;
  F.exact p f pq parse s rng policy hist (O.Ret G.failed) client k test;
  let one (d:R.draw) : Lemma (F.draw_value p f pq parse s (O.Ret G.failed) client k test d == score d) =
    hagrees src fuel ep av cap f csk build d;
    match d with
    | None -> ()
    | Some v ->
      hsizes v;
      let ssk : K.server_private = Seq.slice v 64 128 in
      HSF.honest_accepted f csk ssk;
      Share.kex_share f.X.kem ssk client in
  FStar.Classical.forall_intro one;
  D.expect_ext (rng hist 128) (F.draw_value p f pq parse s (O.Ret G.failed) client k test) score

(* ---------------------------------------------------------------------- *)
(* The installed server state after a hybrid flight.                        *)

module Install = Atlas.KeySchedule.ActiveFinishedInstall
module InstallKeys = Atlas.KeySchedule.ServerKeyInstallation
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Keys = TLS13.Keys
module Enc = Atlas.KeySchedule.Encoding

(* The Core address of the hybrid ServerHello: the hybrid twin of
   [ActiveReportHandle.address]. *)
let haddress (hs:CS.handshake_state) : GTot (option Install.handle) =
  match hs.CS.hs_client_hello, hs.CS.hs_server_hello, Corr.transcript_checkpoint_bytes Id.TH_SH hs with
  | Some ch, Some sh, Some bytes ->
    (match CS.client_hello_hybrid_key_share ch, CS.server_hello_hybrid_share sh with
     | Some x, Some y -> Some (Install.address (DH.encode_bytes x) (DH.response_encode x y) (Enc.from_bytes bytes))
     | _ -> None)
  | _ -> None

private let expected (hs:CS.handshake_state) (base:C.secret) (raw:B.bytes) :
  Lemma (requires hs.CS.hs_keys.CS.ks_handshake_secret == Some base /\ hs.CS.hs_transcript == raw)
    (ensures CS.expected_traffic_secret_for_role CS.ServerEndpoint hs CS.TrafficHandshake CS.TrafficWrite ==
       Some (Keys.server_handshake_traffic_secret base (C.sha256 raw)) /\
     CS.expected_traffic_secret_for_role CS.ServerEndpoint hs CS.TrafficHandshake CS.TrafficRead ==
       Some (Keys.client_handshake_traffic_secret base (C.sha256 raw))) = ()

#push-options "--z3rlimit 40"
let hinstalled (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel) (av cap:nat)
  (f:X.functions{X.realizes f}) (csk:K.client_private) (d:R.draw) :
  Lemma (requires BH.uses_hybrid_flight ep.E.conn /\ HSF.honest_hello f ep.E.conn csk)
    (ensures (let q = M.issue src fuel ep av cap d in
       let client = f.X.kem.K.client_public csk in
       let hs = q.N.local'.E.conn.cs_model.model_handshake in
       match hkey hs with
       | None -> haddress hs == None
       | Some (pk,raw) ->
         Some? d /\
         (let ssk = Share.seed (Some?.v d) in
          match f.X.kem.K.respond ssk client, KX.kex_server_shared C.KexX25519MLKEM768 ssk client with
          | Some server, Some ss ->
            pk == DH.response_encode client server /\
            haddress hs == Some (Install.address (DH.encode_bytes client) pk (Enc.from_bytes raw)) /\
            Corr.transcript_checkpoint_bytes Id.TH_SH hs == Some raw /\
            hs.CS.hs_transcript == raw /\
            CS.negotiated_aead_alg hs == CS.aead_alg_of_cipher_suite (Hello.header_of ep.E.conn).Hello.suite /\
            InstallKeys.pending q.N.local'.E.conn /\
            (q.N.outcome == N.Running ==> fuel > 1 /\ q.N.local'.E.pc == E.Server (Clock.Tick (fuel-1))) /\
            (let base = Keys.handshake_secret (Keys.early_secret B.empty) ss in
             CS.expected_traffic_secret_for_role CS.ServerEndpoint hs CS.TrafficHandshake CS.TrafficWrite ==
               Some (Keys.server_handshake_traffic_secret base (C.sha256 raw)) /\
             CS.expected_traffic_secret_for_role CS.ServerEndpoint hs CS.TrafficHandshake CS.TrafficRead ==
               Some (Keys.client_handshake_traffic_secret base (C.sha256 raw)))
          | _ -> False))) =
  let st = ep.E.conn in let q = M.issue src fuel ep av cap d in
  let client = f.X.kem.K.client_public csk in
  TLS13.ConnectionState.ServerHelloSelectionLink.lemma_consistent_server_hello_none_pre_send st;
  match Stop.reason st d with
  | Some _ -> assert (q.N.local'.E.conn == st)
  | None ->
    let Some v = d in
    let rnd = CL.raw_slice v 0 32 in let ssk = Share.seed v in
    assert (ssk == CL.raw_slice v 64 128);
    HSF.honest_accepted f csk ssk;
    Share.kex_share f.X.kem ssk client;
    Share.kex_shared f.X.kem ssk client;
    let Some server = f.X.kem.K.respond ssk client in
    let Some ss = KX.kex_server_shared C.KexX25519MLKEM768 ssk client in
    let pc,base = Flight.quantum st v fuel av cap in
    assert (P.quantum E.project q == base);
    let result,t,raw = Flight.flight st v cap in
    let sel = BH.hybrid_selection_of st rnd ssk server in
    let selected = CM.selected_server_parameters_state st sel in
    let dd = CM.derived_shared_secret_state selected ss in
    assert (dd.cs_model.model_handshake.hs_server_hello == None);
    if hroom st then (
      header_derived st dd;
      let hdr = Hello.header_of st in
      let sh = Send.hybrid_server_hello_witness dd rnd server in
      SerH.lemma_poc_canonical_sh_hybrid rnd server hdr.Hello.session_id hdr.Hello.suite;
      assert (CS.server_hello_hybrid_share sh == Some server);
      assert (t == CM.sent_server_hello_state dd sh raw);
      assert (t.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloSent);
      Atlas.KeySchedule.ActivePairCheckpoint.before st;
      InstallKeys.uninstalled_at_client_hello st;
      assert (InstallKeys.uninstalled selected);
      assert (InstallKeys.uninstalled dd);
      assert (InstallKeys.uninstalled t);
      assert (dd.cs_model.model_handshake.hs_keys.CS.ks_shared_secret == Some (ss <: C.kex_shared_secret_any));
      Atlas.KeySchedule.Reachable.base_secrets t ss;
      assert (InstallKeys.pending t);
      assert (q.N.local'.E.conn == t);
      let out = hproduce hdr rnd server in
      assert (t.cs_model.model_handshake.hs_transcript == out.Hello.transcript);
      expected t.cs_model.model_handshake (Keys.handshake_secret (Keys.early_secret B.empty) ss) out.Hello.transcript;
      assert (Corr.transcript_checkpoint_bytes Id.TH_SH t.cs_model.model_handshake == Some out.Hello.transcript);
      assert (raw == out.Hello.wire);
      status_ok out cap fuel t pc)
    else (
      assert (result == BH.ServerFlightSendNotReady);
      assert (q.N.local'.E.conn == dd);
      assert (q.N.outcome == N.Failure))
#pop-options
