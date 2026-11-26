module Atlas.KeySchedule.ActiveClassicalFlight

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CL = TLS13.ConnectionLog
module K = TLS13.Keys
module X = Atlas.KeySchedule.X25519
module H = Atlas.KeySchedule.ClientHelloSampling
module F = Atlas.KeySchedule.Finite
module Enc = Atlas.KeySchedule.Encoding
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module Send = TLS13.Impl.Server.Send
module Msg = TLS13.Messages
module Wire = TLS13.Wire.Spec
module Ty = TLS13.Types
module GSH = TLS13.Wire.Generated.ServerHello

type secrets = C.secret & C.secret & C.secret
let private_keys (shared:B.bytes) : GTot secrets =
  let early = K.early_secret B.empty in let hs = K.handshake_secret early shared in early,hs,K.master_secret hs

type encoding = GSH.serverHello & B.bytes & B.bytes
let encoded (g:C.dh_group) (suite:Ty.cipher_suite) (rand share sid:B.bytes) : GTot encoding =
  let msg = Send.mk_server_hello_witness (CM.named_group_of_kex_group g) rand share sid suite in
  let h = Msg.ServerHello msg in msg,Wire.serialize_handshake h,CS.serialized_cleartext_tls_message (Msg.TlsHandshake h)

type codec = rand:B.bytes_of_len 32 -> share:B.bytes{B.length share <= 65} -> sid:B.bytes{B.length sid <= 32} -> Tot encoding
let realizes (g:C.dh_group) (suite:Ty.cipher_suite) (c:codec) = forall r k sid. c r k sid == encoded g suite r k sid

let codec_for (g:C.dh_group) (suite:Ty.cipher_suite) : GTot (c:codec{realizes g suite c}) =
  let table = F.tabulate3 32 65 32 (fun r k sid -> encoded g suite (Enc.to_bytes r) (Enc.to_bytes k) (Enc.to_bytes sid))
    (encoded g suite B.empty B.empty B.empty) in
  let run (r:B.bytes_of_len 32) (k:B.bytes{B.length k <= 65}) (sid:B.bytes{B.length sid <= 32}) =
    table (Enc.from_bytes r) (Enc.from_bytes k) (Enc.from_bytes sid) in
  introduce forall r k sid. run r k sid == encoded g suite r k sid with
    (Enc.bytes_inverse r; Enc.bytes_inverse k; Enc.bytes_inverse sid);
  run

type suite = s:Ty.cipher_suite{s == Ty.TLS_CHACHA20_POLY1305_SHA256 \/ s == Ty.TLS_AES_128_GCM_SHA256}
noeq type functions = {
  p256:(sk:C.p256_private -> pk:C.p256_public -> Tot (v:option C.kex_shared_secret{v == C.p256_shared sk pk}));
  keys:(sk:C.kex_shared_secret -> Tot (v:secrets{v == private_keys sk}));
  hello:(g:C.dh_group -> s:suite -> Tot (c:codec{realizes g s c}))
}

let concrete () : GTot functions =
  let p = F.tabulate2 32 65 (fun sk pk -> C.p256_shared (Enc.to_bytes sk) (Enc.to_bytes pk)) None in
  let get (sk:C.p256_private) (pk:C.p256_public) : v:option C.kex_shared_secret{v == C.p256_shared sk pk} =
    Enc.bytes_inverse sk; Enc.bytes_inverse pk; p (Enc.from_bytes sk) (Enc.from_bytes pk) in
  let tab = F.tabulate 32 (fun x -> private_keys (Enc.to_bytes x)) (private_keys B.empty) in
  let keys (sk:C.kex_shared_secret) : v:secrets{v == private_keys sk} = Enc.bytes_inverse sk; tab (Enc.from_bytes sk) in
  let xc = codec_for C.KexX25519 Ty.TLS_CHACHA20_POLY1305_SHA256 in
  let xa = codec_for C.KexX25519 Ty.TLS_AES_128_GCM_SHA256 in
  let pc = codec_for C.KexP256 Ty.TLS_CHACHA20_POLY1305_SHA256 in
  let pa = codec_for C.KexP256 Ty.TLS_AES_128_GCM_SHA256 in
  let hello (g:C.dh_group) (s:suite) : c:codec{realizes g s c} = match g with
    | C.KexX25519 -> if s = Ty.TLS_AES_128_GCM_SHA256 then xa else xc
    | C.KexP256 -> if s = Ty.TLS_AES_128_GCM_SHA256 then pa else pc in
  {p256=get;keys;hello}

let derived (f:functions) (st:CS.connection_state) (shared:C.kex_shared_secret) :
  s:CS.connection_state{s == CM.derived_shared_secret_state st shared} =
  let early,hs,master = f.keys shared in let h = st.cs_model.model_handshake in
  let keys = {h.hs_keys with CS.ks_shared_secret=Some shared;ks_early_secret=Some early;
    ks_handshake_secret=Some hs;ks_master_secret=Some master} in
  {CS.cs_model=CS.with_handshake_state st.cs_model {h with CS.hs_keys=keys};
   cs_wire_log={CL.raw_sent=B.append st.cs_wire_log.raw_sent B.empty;raw_received=B.append st.cs_wire_log.raw_received B.empty};
   cs_event_log=st.cs_event_log @ [CS.ConnLocalEvent (CS.LocalDeriveSharedSecret shared)]}

let sent (st:CS.connection_state) (msg:GSH.serverHello) (body:B.bytes{body == Wire.serialize_handshake (Msg.ServerHello msg)}) (wire:B.bytes) :
  s:CS.connection_state{s == CM.sent_server_hello_state st msg wire} =
  let h = st.cs_model.model_handshake in
  let hs = {h with CS.hs_server_hello=Some msg;hs_buffers={h.hs_buffers with CS.hb_server_hello_bytes=body};
    hs_transcript=B.append h.hs_transcript body} in
  {CS.cs_model=CS.with_handshake_stage st.cs_model hs CS.HsServerHelloSent;
   cs_wire_log={CL.raw_sent=B.append st.cs_wire_log.raw_sent wire;raw_received=B.append st.cs_wire_log.raw_received B.empty};
   cs_event_log=st.cs_event_log @ [CS.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=Msg.TlsHandshake (Msg.ServerHello msg)}]}

module N = Atlas.KeySchedule.ActiveHandshake
module R = Atlas.KeySchedule.ActiveServerRefreshRefusal
module Sem = TLS13.Wire.Semantics
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module In = Atlas.KeySchedule.ActiveBufferedEndpoint
module Clock = Atlas.KeySchedule.ActiveServerClock
module Sample = Atlas.KeySchedule.ServerHelloSampling
module Stop = TLS13.Impl.Server.Driver.BufferedWorkflow
module Tr = TLS13.Impl.Server.HandshakeTrace

let ready_for (known:R.registry) (st:CS.connection_state) : b:bool{b ==> SH.ready st} =
  let m = st.cs_model in let hs = m.model_handshake in
  m.model_config.config_role = CS.ServerEndpoint && m.model_control = CS.ControlHandshaking CS.HsClientHelloReceived &&
  None? hs.hs_server_selection && None? hs.hs_keys.ks_shared_secret &&
  (match hs.hs_client_hello,m.model_config.config_server with | Some ch,Some cfg ->
    let id = cfg.CS.server_credential_identity in
    CM.lemma_cipher_suite_offered_b (Sem.clientHello_cipher_suites ch) Ty.TLS_CHACHA20_POLY1305_SHA256;
    CM.lemma_cipher_suite_offered_b (Sem.clientHello_cipher_suites ch) Ty.TLS_AES_128_GCM_SHA256;
    (match Sem.clientHello_sig_algs ch with | Some xs -> R.sigs xs Ty.Ecdsa_secp256r1_sha256 | None -> ());
    known id && not (R.incompatible_for known ch id)
  | _ -> false)

let ready (d:N.directory) = ready_for (R.registered d)

let selected (d:N.directory) (x:In.local) = match x.pc with
  | In.Server (Clock.Tick n) -> n > 0 && ready d x.conn && not (BH.uses_hybrid_flight x.conn) &&
    x.physical = B.append x.conn.cs_wire_log.raw_received x.ahead
  | _ -> false

let registered_state (st:CS.connection_state) =
  SH.ready st /\ (match st.cs_model.model_config.config_server with | None -> False | Some cfg ->
    C.credential_signature_scheme cfg.CS.server_credential_identity == Ty.Ecdsa_secp256r1_sha256)

let public_selection (x:X.functions) (p:H.p256_public_function)
  (st:CS.connection_state{registered_state st}) (payload:B.bytes_of_len 128) :
  sel:CS.server_handshake_selection{X.realizes x /\ H.realizes_p256 p ==> SH.selection st payload == Some sel} =
  let Some ch = st.cs_model.model_handshake.hs_client_hello in let Some cfg = st.cs_model.model_config.config_server in
  let seed = CL.raw_slice payload 32 64 in
  {CS.server_selected_client_hello=ch;server_selected_cipher_suite=CM.server_selected_suite st;
   server_selected_group=CM.named_group_of_kex_group (CM.client_hello_kex_group_for ch);
   server_selected_signature_scheme=Ty.Ecdsa_secp256r1_sha256;server_random=CL.raw_slice payload 0 32;
   server_key_share_private=Some seed;server_key_share_public=x.public seed;server_p256_private=Some seed;
   server_p256_public=p seed;server_hybrid_private=None;server_hybrid_share=CS.server_hybrid_absent;
   server_selected_credential=cfg.CS.server_credential_identity}

let selection (d:N.directory) (x:X.functions) (p:H.p256_public_function)
  (st:CS.connection_state{ready d st}) (payload:B.bytes_of_len 128) = public_selection x p st payload

let derive (f:functions) (x:X.functions) (st:CS.connection_state) (sel:CS.server_handshake_selection)
  (payload:B.bytes_of_len 128) :
  res:option CS.connection_state{X.realizes x /\ SH.selection st payload == Some sel ==> res == SH.derive st payload} =
  let ch = sel.server_selected_client_hello in let g = CM.client_hello_kex_group_for ch in let seed = CL.raw_slice payload 32 64 in
  match CS.client_hello_kex ch g with | None -> None | Some peer ->
    let key = match g with | C.KexX25519 -> x.shared seed peer | C.KexP256 -> f.p256 seed peer in
    match key with | None -> None | Some sk -> Some (derived f (CM.selected_server_parameters_state st sel) sk)

let produce (f:functions) (x:X.functions) (p:H.p256_public_function) (st:CS.connection_state) (payload:B.bytes_of_len 128) :
  v:(CS.connection_state & B.bytes){X.realizes x /\ H.realizes_p256 p ==>
    (forall before. SH.derive before payload == Some st ==> SH.produce before payload == Some v)} =
  let g = CM.stored_client_hello_kex_group st in let suite = CM.server_selected_suite st in
  let r = CL.raw_slice payload 0 32 in let seed = CL.raw_slice payload 32 64 in
  let pk = match g with | C.KexX25519 -> (x.public seed <: B.bytes) | C.KexP256 -> (p seed <: B.bytes) in
  let id = CM.stored_client_hello_session_id st in
  let msg,body,wire = (f.hello g suite) r pk id in
  assert ((msg,body,wire) == encoded g suite r pk id);
  sent st msg body wire,wire

type draw = option (B.bytes_of_len 128)
type raw (av cap:nat) = Clock.cursor & N.quantum CS.connection_state N.Server av cap

private let boundary_sent (fuel:pos) (after:CS.connection_state{
    after.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloSent}) :
  Lemma (Clock.boundary (fuel-1) after == (if fuel = 1 then Clock.Stop Stop.HandshakeExhausted else Clock.Tick (fuel-1))) =
  if fuel = 1 then () else ()

let public_result (f:functions) (x:X.functions) (p:H.p256_public_function)
  (st:CS.connection_state{registered_state st /\ not (BH.uses_hybrid_flight st)}) (fuel:pos) (av cap:nat) (v:draw) :
  out:raw av cap{let pc,q = out in q.attempts == [] /\ q.milestones == [] /\ q.consumed == 0 /\
    q.outcome == Clock.public_status pc /\ q.draws == [(128,Some? v)] /\
    (q.outcome == N.Running ==> (match pc with | Clock.Tick n -> n > 0 | _ -> False) /\
      q.local'.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloSent /\
      (let keys = q.local'.cs_model.model_handshake.hs_keys in Some? keys.ks_handshake_secret /\
        B.length (Some?.v keys.ks_handshake_secret) == 32 /\
        keys.ks_server_handshake_traffic == st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic /\
        keys.ks_client_handshake_traffic == st.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic)) /\
    (X.realizes x /\ H.realizes_p256 p ==> SH.refresh st v fuel av cap == Some out)} =
  let stop (pc:Clock.cursor{Clock.public_status pc == N.Failure}) (after:CS.connection_state) : raw av cap =
    pc,{N.local'=after;consumed=0;emitted=B.empty;outcome=N.Failure;draws=[128,Some? v];attempts=[];milestones=[]} in
  match Sample.decide true v with
  | Some why -> stop (SH.stopped why) st
  | None ->
    let Some material = v in let sel = public_selection x p st material in
    match derive f x st sel material with
    | None -> stop (Clock.Stop Stop.HandshakeStepFailed)
        (CM.local_fail_state (CM.selected_server_parameters_state st sel) CM.tls_unexpected_message_error)
    | Some derived -> if not (SH.send_room st) then stop (Clock.Stop Stop.HandshakeStepFailed) derived else
      let after,wire = produce f x p derived material in let n = min cap (B.length wire) in
      let pc = if n = B.length wire then Clock.boundary (fuel-1) after else Clock.Stop Stop.HandshakeTransportFailed in
      assert (after.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloSent);
      boundary_sent fuel after;
      pc,{N.local'=after;consumed=0;emitted=FStar.Seq.slice wire 0 n;outcome=Clock.public_status pc;
        draws=[128,true];attempts=[];milestones=[]}

let result (d:N.directory) (f:functions) (x:X.functions) (p:H.p256_public_function)
  (st:CS.connection_state{ready d st /\ not (BH.uses_hybrid_flight st)}) (fuel:pos) (av cap:nat) (v:draw) =
  public_result f x p st fuel av cap v

let issue (d:N.directory) (f:functions) (x:X.functions) (p:H.p256_public_function)
  (ep:In.local{selected d ep}) (av cap:nat) (v:draw) =
  let In.Server (Clock.Tick n) = ep.pc in In.retain_server ep (result d f x p ep.conn n av cap v)

module Buffered = Atlas.KeySchedule.ActiveBufferedRefresh
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module U = Atlas.KeySchedule.Entropy
module RNG = Atlas.KeySchedule.RandomTrace
module D = SSProve.Distribution
module L = FStar.List.Tot

let native (d:N.directory) (f:functions) (x:X.functions{X.realizes x}) (p:H.p256_public_function{H.realizes_p256 p})
  (src:Auth.source) (n:pos) (ep:Buffered.endpoint src n{selected d ep}) (av cap:nat) (v:draw) :
  Lemma (Buffered.witnessed src ep (issue d f x p ep av cap v)) =
  let out = result d f x p ep.conn n av cap v in
  let checked = Atlas.KeySchedule.ActiveServerSelection.issue src ep.conn v n av cap in
  assert (checked == out)

let emit (d:N.directory) (f:functions) (x:X.functions) (p:H.p256_public_function)
  (ep:In.local{selected d ep}) (av cap:nat) (v:draw) : N.quantum In.local N.Server av cap =
  issue d f x p ep av cap v

let mapped (d:N.directory) (f:functions) (x:X.functions) (p:H.p256_public_function)
  (ep:In.local{selected d ep}) (av cap:nat) (w:D.weight) :
  z:D.dist (N.quantum In.local N.Server av cap){z == D.map (emit d f x p ep av cap) (U.attempt 128 w)} =
  D.map (emit d f x p ep av cap) (U.attempt 128 w)

let law (d:N.directory) (f:functions) (x:X.functions) (p:H.p256_public_function)
  (policy:RNG.failure_policy) (hist:N.rng_history) (ep:In.local{selected d ep}) (av cap work:nat) :
  Tot (dist:N.law (N.quantum In.local N.Server av cap){D.supported dist (fun q -> L.length q.attempts <= work) /\
    dist == mapped d f x p ep av cap (policy hist 128)}) =
  let base = U.attempt 128 (policy hist 128) in let run = emit d f x p ep av cap in
  let post (q:N.quantum In.local N.Server av cap) : prop = L.length q.attempts <= work in
  let each (v:draw) : Lemma (post (run v)) =
    let In.Server (Clock.Tick n) = ep.pc in let _ = result d f x p ep.conn n av cap v in () in
  U.attempt_normalized 128 (policy hist 128);
  D.expect_map_as base run (fun _ -> 1.0R) (fun _ -> 1.0R);
  FStar.Classical.forall_intro each; D.supported_all base (fun v -> post (run v)); D.supported_map base run post;
  D.bind_ext base (fun v -> D.Return (run v)) (fun v -> D.Return (emit d f x p ep av cap v));
  mapped d f x p ep av cap (policy hist 128)

private let mapped_support (d:N.directory) (f:functions) (x:X.functions) (p:H.p256_public_function)
  (ep:In.local{selected d ep}) (av cap:nat) (w:D.weight) (post:N.quantum In.local N.Server av cap -> prop)
  (each:(v:draw -> Lemma (post (issue d f x p ep av cap v)))) :
  Lemma (D.supported (mapped d f x p ep av cap w) post) =
  FStar.Classical.forall_intro each;
  D.supported_all (U.attempt 128 w) (fun v -> post (emit d f x p ep av cap v));
  D.supported_map (U.attempt 128 w) (emit d f x p ep av cap) post

let support (d:N.directory) (f:functions) (x:X.functions{X.realizes x}) (p:H.p256_public_function{H.realizes_p256 p})
  (src:Auth.source) (n:pos) (ep:Buffered.endpoint src n{selected d ep}) (av cap work:nat)
  (policy:RNG.failure_policy) (hist:N.rng_history) :
  Lemma (D.supported (law d f x p policy hist ep av cap work) (Buffered.witnessed src ep)) =
  mapped_support d f x p ep av cap (policy hist 128) (Buffered.witnessed src ep) (native d f x p src n ep av cap);
  let actual = law d f x p policy hist ep av cap work in ()
