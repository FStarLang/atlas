module Atlas.KeySchedule.ActiveEndpointClassicalFlight

module F = Atlas.KeySchedule.ActiveClassicalFlight
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module In = Atlas.KeySchedule.ActiveServerHelloIngress
module Entry = Atlas.KeySchedule.ActiveEndpointHelloIngress
module Startup = Atlas.KeySchedule.ActiveServerStartupInstance
module Refusal = Atlas.KeySchedule.ActiveServerRefreshRefusal
module X = Atlas.KeySchedule.X25519
module H = Atlas.KeySchedule.ClientHelloSampling
module RNG = Atlas.KeySchedule.RandomTrace
module B = TLS13.Bytes
module D = SSProve.Distribution
module L = FStar.List.Tot
module SZ = FStar.SizeT
module Clock = Atlas.KeySchedule.ActiveServerClock

let dispatch (d:N.directory) (f:F.functions) (x:X.functions) (p:H.p256_public_function)
  (policy:RNG.failure_policy) (tail:N.kernel E.local) : N.kernel E.local =
  let drive (r:N.role) (ep:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (law:N.law (N.quantum E.local r (B.length input) cap){D.supported law (fun q -> L.length q.attempts <= work)}) =
    match r as role returns (law:N.law (N.quantum E.local role (B.length input) cap){
      D.supported law (fun q -> L.length q.attempts <= work)}) with
    | N.Server -> if work > 0 && F.selected d ep then F.law d f x p policy hist ep (B.length input) cap work
      else tail.drive N.Server ep hist input cap work
    | N.Client -> tail.drive N.Client ep hist input cap work in
  {tail with N.drive=drive}

let kernel (reader:In.reader) (pub:N.public_setup) (d:N.directory) (fuel time:SZ.t) (tail:N.kernel E.local)
  (policy:RNG.failure_policy) (x:X.functions) (p:H.p256_public_function) (f:F.functions)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) =
  Entry.kernel reader pub d fuel time (dispatch d f x p policy tail) policy x p ()

let scheduled (reader:In.reader) (pub:N.public_setup) (d:N.directory) (fuel time:SZ.t) (tail:N.kernel E.local)
  (policy:RNG.failure_policy) (x:X.functions) (p:H.p256_public_function) (f:F.functions)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits) (w:N.world E.local) (i:N.sid)
  (cell:N.cell E.local{w.at i == Some cell /\ cell.side == N.Server /\ cell.live /\ F.selected d cell.local})
  (offered cap:nat{cap <= w.output_left /\ w.work_left > 0}) :
  Lemma (let k = kernel reader pub d fuel time tail policy x p f () in
    let n = min offered (B.length cell.pending) in let work = min b.per_drive w.work_left in
    let a = N.Drive i offered cap in N.step b k w a ==
      D.bind (F.law d f x p policy w.rng cell.local n cap work) (N.drive_answer w i cell n cap work a)) =
  let k = kernel reader pub d fuel time tail policy x p f () in
  let n = min offered (B.length cell.pending) in let input = B.take n cell.pending in let work = min b.per_drive w.work_left in
  let E.Server (Clock.Tick _) = cell.local.pc in
  assert (not (Startup.select cell.local) /\ not (Startup.awaits_hello cell.local) /\ not (In.selected cell.local));
  if Refusal.selected d cell.local then Refusal.not_ready d cell.local.conn;
  assert (k.drive N.Server cell.local w.rng input cap work == F.law d f x p policy w.rng cell.local n cap work);
  N.scheduled_drive b k w i cell offered cap

module CS = TLS13.Spec.StateMachine
module ST = TLS13.Impl.Server.Types
module R = TLS13.Impl.ConnectionState.Repr
module Read = Atlas.KeySchedule.ActiveReadSchedule
module Hello = Atlas.KeySchedule.ActiveServerHelloRead
module Tr = Atlas.KeySchedule.ActiveServerHelloTransition
module Enc = Atlas.KeySchedule.Encoding
module Sel = Atlas.KeySchedule.ActiveServerSelection
module Msg = TLS13.Messages
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module CP = TLS13.Impl.Server.CanonicalProtocol
module Ty = TLS13.Types

let profile (id:B.bytes{TLS13.Crypto.Spec.credential_signature_scheme id == Ty.Ecdsa_secp256r1_sha256})
  (st:CS.connection_state{st.cs_model.model_config == R.server_connection_config id id /\
    st.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\ None? st.cs_model.model_handshake.hs_server_selection}) :
  Lemma (CP.server_supported_profile_selection st id) =
  let Some cfg = st.cs_model.model_config.config_server in
  assert_norm (CS.named_group_offered [Ty.X25519;Ty.Secp256r1;Ty.X25519mlkem768] Ty.X25519mlkem768);
  assert (CS.signature_scheme_offered st.cs_model.model_config.config_signature_schemes Ty.Ecdsa_secp256r1_sha256);
  assert (CS.named_group_offered cfg.CS.server_supported_groups Ty.Secp256r1);
  assert (CS.cipher_suite_offered cfg.server_supported_cipher_suites Ty.TLS_AES_128_GCM_SHA256);
  assert (CP.server_selection_present_when_required st);
  match st.cs_model.model_handshake.hs_client_hello with | None | Some _ -> ()

private let active (d:N.directory) (ep:E.local{E.synchronized ep /\ F.ready d ep.conn /\ not (BH.uses_hybrid_flight ep.conn)})
  (n:pos{ep.pc == E.Server (Clock.Tick n)}) : Lemma (F.selected d ep) = ()

private let boundary (n:pos) (st:CS.connection_state{st.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived}) :
  Lemma (if n = 1 then E.status (E.Server (Clock.boundary (n-1) st)) == N.Failure
    else Clock.boundary (n-1) st == Clock.Tick (n-1)) = ()

module Hybrid = Atlas.KeySchedule.ActiveHybridServerFlight

let classify (d:N.directory) (reader:In.reader) (ep:E.local{In.selected ep /\ ST.server_end_to_end_invariant ep.conn})
  (id:B.bytes{Refusal.registered d id /\ ep.conn.cs_model.model_config == R.server_connection_config id id})
  (input:B.bytes) (cap count:nat) (ch:TLS13.Wire.Generated.ClientHello.clientHello) :
  Lemma (requires (let r = Read.receive input ep.physical ep.ahead Hello.capacity (SZ.v reader.fuel) reader.width in
      r.left > 0 /\ count <= B.length r.buffered /\
      Hello.dispatch reader.decode (Hello.ready ep.conn) (Enc.from_bytes r.buffered) ==
        (ST.StepOk,count,Some (Msg.TlsHandshake (Msg.ClientHello ch)))) /\
    None? ep.conn.cs_model.model_handshake.hs_server_selection /\ None? ep.conn.cs_model.model_handshake.hs_keys.ks_shared_secret /\
    not (Refusal.incompatible d ch id))
    (ensures (let q = In.issue reader ep input cap in
      q.outcome == N.Failure \/ (E.synchronized q.local' /\ ST.server_end_to_end_invariant q.local'.conn /\
        q.local'.conn.cs_model.model_config == ep.conn.cs_model.model_config /\
        q.local'.conn.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\
        CP.server_supported_profile_selection q.local'.conn id /\
        (if BH.uses_hybrid_flight q.local'.conn then Hybrid.selected d q.local' /\ R.client_hello_offers_hybrid (Some ch)
         else F.selected d q.local' /\ Sel.entry q.local'.conn id)))) =
  let E.Server (Clock.Read n) = ep.pc in
  let r = Read.receive input ep.physical ep.ahead Hello.capacity (SZ.v reader.fuel) reader.width in
  let after = Tr.received ep.conn ch (FStar.Seq.slice r.buffered 0 count) (reader.encode (Enc.from_bytes r.buffered)) in
  assert (Tr.step reader.decode reader.encode ep.conn r.buffered == (ST.StepOk,count,after));
  let q = In.issue reader ep input cap in
  assert (q.local'.conn == after /\ q.local'.pc == E.Server (Clock.boundary (n-1) after));
  In.native reader ep input cap [] B.empty B.empty;
  assert (E.synchronized q.local' /\ ST.server_end_to_end_invariant after);
  assert (after.cs_model.model_handshake.hs_client_hello == Some ch /\ after.cs_model.model_config == R.server_connection_config id id);
  assert (F.ready d after);
  boundary n after;
  if n = 1 then assert (q.outcome == N.Failure) else (
    assert (q.local'.pc == E.Server (Clock.Tick (n-1)));
    profile id after;
    if BH.uses_hybrid_flight after then assert (Hybrid.selected d q.local')
    else (active d q.local' (n-1); assert (Sel.entry q.local'.conn id)))

let ingress (d:N.directory) (reader:In.reader) (ep:E.local{In.selected ep /\ ST.server_end_to_end_invariant ep.conn})
  (id:B.bytes{Refusal.registered d id /\ ep.conn.cs_model.model_config == R.server_connection_config id id})
  (input:B.bytes) (cap count:nat) (ch:TLS13.Wire.Generated.ClientHello.clientHello) :
  Lemma (requires (let r = Read.receive input ep.physical ep.ahead Hello.capacity (SZ.v reader.fuel) reader.width in
      r.left > 0 /\ count <= B.length r.buffered /\ Hello.dispatch reader.decode (Hello.ready ep.conn) (Enc.from_bytes r.buffered) ==
        (ST.StepOk,count,Some (Msg.TlsHandshake (Msg.ClientHello ch)))) /\
    None? ep.conn.cs_model.model_handshake.hs_server_selection /\ None? ep.conn.cs_model.model_handshake.hs_keys.ks_shared_secret /\
    not (Refusal.incompatible d ch id) /\ not (R.client_hello_offers_hybrid (Some ch)))
    (ensures (let q = In.issue reader ep input cap in q.outcome == N.Failure \/ (F.selected d q.local' /\ Sel.entry q.local'.conn id))) =
  classify d reader ep id input cap count ch
