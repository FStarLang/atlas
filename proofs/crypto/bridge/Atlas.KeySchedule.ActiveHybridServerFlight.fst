module Atlas.KeySchedule.ActiveHybridServerFlight

module F = Atlas.KeySchedule.ActiveClassicalFlight
module Hybrid = Atlas.KeySchedule.ActiveHybridFlight
module Fin = Atlas.KeySchedule.Finite
module Enc = Atlas.KeySchedule.Encoding
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module KX = TLS13.Crypto.Kex.Spec
module CL = TLS13.ConnectionLog
module Msg = TLS13.Messages
module Ty = TLS13.Types
module Clock = Atlas.KeySchedule.ActiveServerClock
module Stop = TLS13.Impl.Server.Driver.BufferedWorkflow
module Sentinel = TLS13.Wire.Generated.ServerHello_body
module Hello = Atlas.KeySchedule.ActiveServerHelloWrite
module Sample = Atlas.KeySchedule.ServerHelloSampling

let group = C.KexX25519MLKEM768
private let has_share (seed peer:B.bytes) : Lemma (Some? (KX.kex_server_shared group seed peer) ==>
  Some? (KX.kex_server_share group seed peer)) =
  if TLS13.Crypto.Hybrid.Spec.x25519mlkem768_client_share_ok peer then () else ()

type exchange = option (C.kex_shared_secret_any & B.bytes_of_len 1120)
let exchange_for (seed peer:B.bytes) : GTot exchange =
  match KX.kex_server_shared group seed peer, KX.kex_server_share group seed peer with
  | Some ss,Some share -> Some (ss,share)
  | _ -> None

let encoded (suite:Ty.cipher_suite) (rnd share sid:B.bytes) : GTot (option F.encoding) =
  if B.length rnd = 32 && rnd <> Sentinel.serverHello_body_cst &&
    B.length share = 1120 && B.length sid <= 32 then
    let msg = TLS13.Impl.Serializer.Handshake.poc_canonical_sh rnd share sid Ty.X25519mlkem768 suite in
    let h = Msg.ServerHello msg in
    Some (msg,TLS13.Wire.Spec.serialize_handshake h,CS.serialized_cleartext_tls_message (Msg.TlsHandshake h))
  else None

type codec (suite:Ty.cipher_suite) = r:B.bytes_of_len 32 -> k:B.bytes_of_len 1120 -> sid:B.bytes{B.length sid <= 32} ->
  Tot (z:option F.encoding{z == encoded suite r k sid})

noeq type functions = {
  exchange:(seed:B.bytes_of_len 64 -> peer:B.bytes_of_len 1216 -> Tot (z:exchange{z == exchange_for seed peer}));
  keys:(ss:C.kex_shared_secret_any -> Tot (z:F.secrets{z == F.private_keys ss}));
  hello:(s:F.suite -> Tot (codec s))
}

private let codec_for (s:F.suite) : GTot (codec s) =
  let tab = Fin.tabulate3 32 1120 32 (fun r k sid -> encoded s (Enc.to_bytes r) (Enc.to_bytes k) (Enc.to_bytes sid)) None in
  fun r k sid -> Enc.bytes_inverse r; Enc.bytes_inverse k; Enc.bytes_inverse sid;
    tab (Enc.from_bytes r) (Enc.from_bytes k) (Enc.from_bytes sid)

let concrete () : GTot functions =
  let tab = Fin.tabulate2 64 1216 (fun s p -> exchange_for (Enc.to_bytes s) (Enc.to_bytes p)) None in
  let keys = Fin.tabulate 64 (fun s -> F.private_keys (Enc.to_bytes s)) (F.private_keys B.empty) in
  let aes = codec_for Ty.TLS_AES_128_GCM_SHA256 in let cha = codec_for Ty.TLS_CHACHA20_POLY1305_SHA256 in
  {exchange=(fun seed peer -> Enc.bytes_inverse seed; Enc.bytes_inverse peer; tab (Enc.from_bytes seed) (Enc.from_bytes peer));
   keys=(fun ss -> Enc.bytes_inverse ss; keys (Enc.from_bytes ss));
   hello=(fun s -> if s = Ty.TLS_AES_128_GCM_SHA256 then aes else cha)}

private let derived (f:functions) (st:CS.connection_state) (ss:C.kex_shared_secret_any) :
  out:CS.connection_state{out == CM.derived_shared_secret_state st ss} =
  let early,hs,master = f.keys ss in let h = st.cs_model.model_handshake in
  let keys = {h.hs_keys with CS.ks_shared_secret=Some ss;ks_early_secret=Some early;ks_handshake_secret=Some hs;ks_master_secret=Some master} in
  {CS.cs_model=CS.with_handshake_state st.cs_model {h with CS.hs_keys=keys};
   cs_wire_log={CL.raw_sent=B.append st.cs_wire_log.raw_sent B.empty;raw_received=B.append st.cs_wire_log.raw_received B.empty};
   cs_event_log=FStar.List.Tot.append st.cs_event_log [CS.ConnLocalEvent (CS.LocalDeriveSharedSecret ss)]}

private let selection (st:CS.connection_state{Some? st.cs_model.model_config.config_server /\
  Some? st.cs_model.model_handshake.hs_client_hello}) (scheme:Ty.signature_scheme{
    scheme == C.credential_signature_scheme (Some?.v st.cs_model.model_config.config_server).server_credential_identity})
  (rnd:B.bytes_of_len 32) (seed:B.bytes_of_len 64) (share:B.bytes_of_len 1120) :
  z:CS.server_handshake_selection{z == BH.hybrid_selection_of st rnd seed share} =
  let Some ch = st.cs_model.model_handshake.hs_client_hello in let Some cfg = st.cs_model.model_config.config_server in
  {CS.server_selected_client_hello=ch;server_selected_cipher_suite=CM.server_selected_suite st;
   server_selected_group=Ty.X25519mlkem768;server_selected_signature_scheme=scheme;
   server_random=rnd;server_key_share_private=None;server_key_share_public=B.zeros 32;
   server_p256_private=None;server_p256_public=CS.server_p256_absent;server_hybrid_private=Some seed;
   server_hybrid_share=share;server_selected_credential=cfg.server_credential_identity}

let flight (f:functions) (st:CS.connection_state{Hybrid.enabled st}) (scheme:Ty.signature_scheme{
  scheme == C.credential_signature_scheme (Some?.v st.cs_model.model_config.config_server).server_credential_identity})
  (payload:Hybrid.material) (cap:nat) :
  z:(BH.server_flight_result & CS.connection_state & B.bytes){z == Hybrid.flight st payload cap} =
  let rnd = CL.raw_slice payload 0 32 in let seed = CL.raw_slice payload 64 128 in
  let Some ch = st.cs_model.model_handshake.hs_client_hello in
  let Some peer = CS.client_hello_hybrid_key_share ch in
  match f.exchange seed peer with
  | None ->
    has_share seed peer;
    BH.ServerFlightDeriveFailed,st,B.empty
  | Some (ss,share) ->
    let sel = selection st scheme rnd seed share in
    let d = derived f (CM.selected_server_parameters_state st sel) ss in
    if Some? st.cs_model.model_handshake.hs_server_hello ||
      B.length st.cs_model.model_handshake.hs_transcript + 1210 > TLS13.Impl.ConnectionState.Bounds.max_transcript_len
    then BH.ServerFlightSendNotReady,d,B.empty
    else let Some (msg,body,wire) = f.hello (CM.server_selected_suite d) rnd share (CM.stored_client_hello_session_id d) in
      (if cap < B.length wire then BH.ServerFlightTransportFailed else BH.ServerFlightOk),F.sent d msg body wire,wire

module Refusal = Atlas.KeySchedule.ActiveServerRefreshRefusal
module RNG = Atlas.KeySchedule.RandomTrace
module Entropy = Atlas.KeySchedule.Entropy
module D = SSProve.Distribution
module L = FStar.List.Tot
module M = Atlas.KeySchedule.ActiveMixedRefresh
module Auth = Atlas.KeySchedule.ActiveAuthBranches

let selected (d:N.directory) (ep:E.local) = match ep.pc with
  | E.Server (Clock.Tick n) -> n > 0 && F.ready d ep.conn && BH.uses_hybrid_flight ep.conn &&
    ep.physical = B.append ep.conn.cs_wire_log.raw_received ep.ahead
  | _ -> false

let public_issue (f:functions) (ep:E.local{F.registered_state ep.conn /\ BH.uses_hybrid_flight ep.conn /\
  (match ep.pc with | E.Server (Clock.Tick n) -> n > 0 | _ -> False)}) (av cap:nat) (v:F.draw) :
  q:N.quantum E.local N.Server av cap{q.attempts == []} =
  let E.Server (Clock.Tick n) = ep.pc in
  let pc,st,wire = match Sample.decide true v with
    | Some why -> Hello.stopped why,ep.conn,B.empty
    | None -> let Some p = v in
      let Some cfg = ep.conn.cs_model.model_config.config_server in
      let result,after,raw = flight f ep.conn Ty.Ecdsa_secp256r1_sha256 p cap in
      let pc = match result with
        | BH.ServerFlightOk -> Clock.boundary (n-1) after
        | BH.ServerFlightTransportFailed -> Clock.Stop Stop.HandshakeTransportFailed
        | BH.ServerFlightDeriveFailed | BH.ServerFlightSendNotReady -> Clock.Stop Stop.HandshakeStepFailed in
      pc,after,B.take (min cap (B.length raw)) raw in
  E.retain_server ep (pc,{N.local'=st;consumed=0;emitted=wire;outcome=Clock.public_status pc;
    draws=[128,Some? v];attempts=[];milestones=[]})

let issue (d:N.directory) (f:functions) (ep:E.local{selected d ep}) (av cap:nat) (v:F.draw) :
  q:N.quantum E.local N.Server av cap{q.attempts == []} = public_issue f ep av cap v

let native (d:N.directory) (f:functions) (src:Auth.source) (n:pos) (ep:M.endpoint src n{selected d ep}) (av cap:nat) (v:F.draw) :
  Lemma (issue d f ep av cap v == M.issue src n ep av cap v) =
  let q = M.issue src n ep av cap v in
  match v with | None -> () | Some p ->
    if CL.raw_slice p 0 32 = Sentinel.serverHello_body_cst then ()
    else (
      let r,after,raw = flight f ep.conn Ty.Ecdsa_secp256r1_sha256 p cap in
      match r with | BH.ServerFlightOk | BH.ServerFlightTransportFailed | BH.ServerFlightDeriveFailed | BH.ServerFlightSendNotReady -> ())

let emit (d:N.directory) (f:functions) (ep:E.local{selected d ep}) (av cap:nat) (v:F.draw) :
  N.quantum E.local N.Server av cap = issue d f ep av cap v

let law (d:N.directory) (f:functions) (policy:RNG.failure_policy) (h:N.rng_history)
  (ep:E.local{selected d ep}) (av cap work:nat) :
  z:N.law (N.quantum E.local N.Server av cap){D.supported z (fun q -> L.length q.attempts <= work) /\
    z == D.map (emit d f ep av cap) (Entropy.attempt 128 (policy h 128))} =
  let base = Entropy.attempt 128 (policy h 128) in let run = emit d f ep av cap in
  let post (q:N.quantum E.local N.Server av cap) : prop = L.length q.attempts <= work in
  introduce forall (v:F.draw). post (run v) with (let _ = issue d f ep av cap v in ());
  Entropy.attempt_normalized 128 (policy h 128);
  D.expect_map_as base run (fun _ -> 1.0R) (fun _ -> 1.0R);
  D.supported_all base (fun v -> post (run v)); D.supported_map base run post;
  D.bind_ext base (fun v -> D.Return (run v)) (fun v -> D.Return (emit d f ep av cap v));
  D.map run base

let kernel (d:N.directory) (f:functions) (policy:RNG.failure_policy) (tail:N.kernel E.local) =
  let drive (role:N.role) (ep:E.local) (h:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (z:N.law (N.quantum E.local role (B.length input) cap){D.supported z (fun q -> L.length q.attempts <= work)}) =
    match role as r returns (z:N.law (N.quantum E.local r (B.length input) cap){D.supported z (fun q -> L.length q.attempts <= work)}) with
    | N.Client -> tail.drive N.Client ep h input cap work
    | N.Server -> if work > 0 && selected d ep then law d f policy h ep (B.length input) cap work
      else tail.drive N.Server ep h input cap work in
  {tail with N.drive=drive}
