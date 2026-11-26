module Atlas.KeySchedule.ActiveServerRefreshRefusal

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveServerClock
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module Stop = Atlas.KeySchedule.ActiveServerRefreshStop
module HS = TLS13.Impl.Server.HandshakeTrace
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module Sem = TLS13.Wire.Semantics
module Ty = TLS13.Types
module Cr = TLS13.Crypto.Spec
module B = TLS13.Bytes
module L = FStar.List.Tot
module D = SSProve.Distribution
module RNG = Atlas.KeySchedule.RandomTrace
module U = Atlas.KeySchedule.Entropy

let rec registered (d:N.directory) (id:B.bytes) :
  Tot (ok:bool{ok ==> Cr.credential_signature_scheme id == Ty.Ecdsa_secp256r1_sha256}) (decreases d) =
  match d with | [] -> false | (_,cred)::rest ->
    if cred.identity = id then (Cr.lemma_credential_signature_scheme_def cred.identity; true)
    else registered rest id

type registry = id:B.bytes -> Tot (ok:bool{ok ==> Cr.credential_signature_scheme id == Ty.Ecdsa_secp256r1_sha256})

let incompatible_for (known:registry) (ch:TLS13.Wire.Generated.ClientHello.clientHello) (id:B.bytes) =
  let suites = Sem.clientHello_cipher_suites ch in
  (not (CM.cipher_suite_offered_b suites Ty.TLS_CHACHA20_POLY1305_SHA256 ||
    CM.cipher_suite_offered_b suites Ty.TLS_AES_128_GCM_SHA256)) ||
  (known id && (match Sem.clientHello_sig_algs ch with
    | None -> true | Some xs -> not (L.mem Ty.Ecdsa_secp256r1_sha256 xs)))

let incompatible (d:N.directory) = incompatible_for (registered d)

let declined_for (known:registry) (st:CS.connection_state) =
  match st.cs_model.model_handshake.hs_client_hello,st.cs_model.model_config.config_server with
  | Some ch,Some cfg -> incompatible_for known ch cfg.CS.server_credential_identity
  | _ -> true

let declined (d:N.directory) = declined_for (registered d)

let rec sigs (xs:list Ty.signature_scheme) (x:Ty.signature_scheme) :
  Lemma (L.mem x xs <==> CS.signature_scheme_offered xs x) (decreases xs) =
  match xs with | [] -> () | _::tl -> sigs tl x

let not_ready (d:N.directory) (st:CS.connection_state{declined d st}) :
  Lemma (not (SH.ready st)) =
  match st.cs_model.model_handshake.hs_client_hello,st.cs_model.model_config.config_server with
  | Some ch,Some cfg ->
    let suites = Sem.clientHello_cipher_suites ch in
    CM.lemma_cipher_suite_offered_b suites Ty.TLS_CHACHA20_POLY1305_SHA256;
    CM.lemma_cipher_suite_offered_b suites Ty.TLS_AES_128_GCM_SHA256;
    (match Sem.clientHello_sig_algs ch with | None -> () | Some xs -> sigs xs Ty.Ecdsa_secp256r1_sha256)
  | _ -> ()

let selected_for (known:registry) (x:E.local) =
  match x.pc with | E.Server (K.Tick n) ->
    n > 0 && x.conn.cs_model.model_control = CS.ControlHandshaking CS.HsClientHelloReceived &&
    x.physical = B.append x.conn.cs_wire_log.raw_received x.ahead && declined_for known x.conn
  | _ -> false

let selected (d:N.directory) = selected_for (registered d)

let issue (x:E.local{E.Server? x.pc}) (av cap:nat) (v:Stop.draw) :
  q:N.quantum E.local N.Server av cap{q.attempts == [] /\ q.milestones == [] /\ q.draws == [(128,Some? v)] /\
    q.local'.conn == x.conn /\ q.local'.ahead == x.ahead /\ q.local'.physical == x.physical /\
    q.consumed == 0 /\ q.emitted == B.empty /\ q.outcome == N.Failure} =
  let reason = if Some? v then HS.RefreshSelectionNotReady else HS.RefreshRandomFailed in
  let raw:N.quantum CS.connection_state N.Server av cap =
    {local'=x.conn;consumed=0;emitted=B.empty;attempts=[];milestones=[];draws=[128,Some? v];outcome=N.Failure} in
  E.retain_server x (SH.stopped reason,raw)

let native (d:N.directory) (x:E.local{selected d x}) (av cap:nat) (v:Stop.draw) :
  Lemma (Some? (Stop.reason x.conn v) /\ issue x av cap v == E.server_refresh_stop x v av cap) =
  not_ready d x.conn;
  match v with | Some _ | None -> ()

let emit (x:E.local{E.Server? x.pc}) (av cap:nat) (v:Stop.draw) : N.quantum E.local N.Server av cap =
  issue x av cap v

let mapped (x:E.local{E.Server? x.pc}) (av cap:nat) (w:D.weight) : D.dist (N.quantum E.local N.Server av cap) =
  D.map (emit x av cap) (U.attempt 128 w)

let law (policy:RNG.failure_policy) (hist:N.rng_history) (x:E.local{E.Server? x.pc}) (av cap work:nat) :
  Tot (d:N.law (N.quantum E.local N.Server av cap){D.supported d (fun q -> L.length q.attempts <= work) /\
    d == mapped x av cap (policy hist 128)}) =
  let base = U.attempt 128 (policy hist 128) in
  let ok (q:N.quantum E.local N.Server av cap) : prop = L.length q.attempts <= work in
  U.attempt_normalized 128 (policy hist 128);
  D.expect_map_as base (emit x av cap) (fun _ -> 1.0R) (fun _ -> 1.0R);
  D.supported_all base (fun v -> ok (emit x av cap v)); D.supported_map base (emit x av cap) ok;
  mapped x av cap (policy hist 128)

module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Signing = Atlas.KeySchedule.ActiveSigningSource

let receipt (spec:N.kernel CS.connection_state) (x:E.local) (hist:N.rng_history) (input:B.bytes)
  (cap work:nat) (q:N.quantum E.local N.Server (B.length input) cap) =
  Signing.contract spec N.Server (E.project x) hist input cap work (Proj.quantum E.project q)

let mapped_support (x:E.local{E.Server? x.pc}) (av cap:nat) (w:D.weight)
  (post:N.quantum E.local N.Server av cap -> prop) (one:(v:Stop.draw -> Lemma (post (issue x av cap v)))) :
  Lemma (D.supported (mapped x av cap w) post) =
  FStar.Classical.forall_intro one;
  D.supported_all (U.attempt 128 w) (fun v -> post (emit x av cap v));
  D.supported_map (U.attempt 128 w) (emit x av cap) post

let unchanged (policy:RNG.failure_policy) (hist:N.rng_history) (x:E.local{E.Server? x.pc}) (av cap work:nat) :
  Lemma (D.supported (law policy hist x av cap work) (fun q -> q.local'.conn == x.conn)) =
  let post (q:N.quantum E.local N.Server av cap) = q.local'.conn == x.conn in
  mapped_support x av cap (policy hist 128) post (fun v -> let _ = issue x av cap v in ());
  let _ = law policy hist x av cap work in ()

let stopped (policy:RNG.failure_policy) (hist:N.rng_history) (x:E.local{E.Server? x.pc}) (av cap work:nat) :
  Lemma (D.supported (law policy hist x av cap work) (fun q -> q.outcome == N.Failure)) =
  let post (q:N.quantum E.local N.Server av cap) = q.outcome == N.Failure in
  mapped_support x av cap (policy hist 128) post (fun v -> let _ = issue x av cap v in ());
  let _ = law policy hist x av cap work in ()

let signing (d:N.directory) (policy:RNG.failure_policy) (hist:N.rng_history)
  (x:E.local{selected d x}) (input:B.bytes) (cap work:nat) (spec:N.kernel CS.connection_state) :
  Lemma (D.supported (law policy hist x (B.length input) cap work)
    (receipt spec x hist input cap work)) =
  let av = B.length input in
  let post = receipt spec x hist input cap work in
  let each (v:Stop.draw) : Lemma (post (issue x av cap v)) =
    native d x av cap v;
    let checked = E.server_refresh_stop x v av cap in
    assert (issue x av cap v == checked) in
  mapped_support x (B.length input) cap (policy hist 128) (receipt spec x hist input cap work) each;
  let actual = law policy hist x (B.length input) cap work in ()

module In = Atlas.KeySchedule.ActiveServerHelloIngress
module Tr = Atlas.KeySchedule.ActiveServerHelloTransition
module Hello = Atlas.KeySchedule.ActiveServerHelloRead
module Read = Atlas.KeySchedule.ActiveReadSchedule
module Msg = TLS13.Messages
module Enc = Atlas.KeySchedule.Encoding
module ST = TLS13.Impl.Server.Types
module SZ = FStar.SizeT

private let tick (n:pos) (st:CS.connection_state{st.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived}) :
  Lemma (K.boundary n st == K.Tick n) = ()

let ingress (d:N.directory) (p:In.reader) (x:E.local{In.selected x /\ ST.server_end_to_end_invariant x.conn})
  (input:B.bytes) (cap count:nat) (ch:TLS13.Wire.Generated.ClientHello.clientHello) :
  Lemma (requires (let r = Read.receive input x.physical x.ahead Hello.capacity (SZ.v p.fuel) p.width in
      r.left > 0 /\ count <= B.length r.buffered /\
      Hello.dispatch p.decode (Hello.ready x.conn) (Enc.from_bytes r.buffered) == (ST.StepOk,count,Some (Msg.TlsHandshake (Msg.ClientHello ch)))) /\
    (match x.conn.cs_model.model_config.config_server with | None -> True | Some cfg -> incompatible d ch cfg.CS.server_credential_identity))
    (ensures (let q = In.issue p x input cap in match x.pc with | E.Server (K.Read n) ->
      (if n = 1 then q.outcome == N.Failure else selected d q.local') | _ -> False)) =
  let E.Server (K.Read n) = x.pc in
  let r = Read.receive input x.physical x.ahead Hello.capacity (SZ.v p.fuel) p.width in
  let after = Tr.received x.conn ch (FStar.Seq.slice r.buffered 0 count) (p.encode (Enc.from_bytes r.buffered)) in
  assert (Tr.step p.decode p.encode x.conn r.buffered == (ST.StepOk,count,after));
  let q = In.issue p x input cap in
  assert (q.local'.conn == after /\ q.local'.pc == E.Server (K.boundary (n-1) after));
  In.native p x input cap [] B.empty B.empty;
  assert (E.synchronized q.local');
  assert (after.cs_model.model_handshake.hs_client_hello == Some ch /\
    after.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\
    after.cs_model.model_config == x.conn.cs_model.model_config);
  assert (declined d after);
  if n = 1 then (assert (K.public_status (K.boundary 0 after) == N.Failure);
    assert (q.outcome == E.status q.local'.pc))
  else (tick (n-1) after; assert (q.local'.pc == E.Server (K.Tick (n-1))); assert (selected d q.local'))
